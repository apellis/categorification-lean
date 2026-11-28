/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StandardFiltrationRetract

/-!
# Retracts of standard-filtered modules have standard filtrations

The splitting step in Webster's proof of arXiv:1309.3796v3, Corollary 5.27, which the paper leaves
implicit, for the idempotent stratification of `IdempotentStandardStratification.lean`, in the
form needed for the condition on projectives of Losev–Webster, arXiv:1303.1336v3,
Definition 2.1.

Suppose the standard quotients `S t` of hypothesis (K) satisfy `J_{β t} S t = S t` and are
projective relative to the modules supported in `{x | ¬ β t < x}`. Let `X` be a retract, of
finite length, of a module `M` filtered by the `S t`. Then `X` has a filtration by standard
modules `Δ(μ)` whose labels `ρ(μ)` are labels `β t` of the filtration of `M`
(`exists_hasFiltration_labelStandard_of_retract`).

Proof, by induction on the length of the filtration of `M`: take a maximal label `ζ`. The `S t`
with `β t = ζ` move to the bottom (`exists_submodule_hasFiltration_filter`), and the submodule
they fill is the trace `J_ζ M`. Since `J_ζ` is compatible with retracts, `J_ζ X` is a retract of
`J_ζ M`. That makes it projective in `C_{≤ζ}`, so it is filtered by the `Δ(μ)` with `ρ(μ) = ζ`
(`hasFiltration_labelStandard_of_isProjectiveRel`). The quotient `X / J_ζ X` is a retract of
`M / J_ζ M`, which has a shorter filtration.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe u

noncomputable section

section Strata

variable {A : Type u} [Ring A] {T : Type*} [Fintype T] {e : T → A} {Ξ₀ : Type u}
  [PartialOrder Ξ₀] {β : T → Ξ₀} {S : T → ModuleCat.{u} A} (hsum : ∑ t, e t = 1)
  (hK : HasStandardQuotients e β S) (hfin : Finite (SimpleLabel A))
  (he : OrthogonalIdempotents e)
  (subProj : ∀ l, ModuleCat.{u} (StratumCorner β (greatestLabel hsum hK l).1 he))
  (subProjCover : ∀ l, subProj l ⟶ (labelStratumQuotient hsum hK hfin he _).obj
    ⟨l.simple, (simpleLabelling hsum hK hfin).le_simple l⟩)

include subProjCover in
/-- **Retracts of standard-filtered modules are filtered by standard modules** (the splitting
step of Webster, arXiv:1309.3796v3, proof of Corollary 5.27): a retract `X` of finite length of a
module `M` filtered by standard quotients `S t` with labels satisfying `P` has a filtration by
standard modules `Δ(μ)` with `P (ρ μ)`. -/
theorem exists_hasFiltration_labelStandard_of_retract
    [∀ ξ, ((simpleLabelling hsum hK hfin).le ξ).IsSerreClass]
    (isSubProjectiveCover : ∀ l, IsProjectiveCover (subProjCover l))
    (hgen : ∀ t, stratumTraceIdeal e β (β t) • (⊤ : Submodule A (S t)) = ⊤)
    (hproj : ∀ t, IsProjectiveRel (supportedIn e β {x | ¬ β t < x}) (S t))
    (P : Set.range β → Prop) (n : ℕ) :
    ∀ (m : List T), m.length = n → (∀ c ∈ m, P ⟨β c, c, rfl⟩) →
    ∀ (M : ModuleCat.{u} A), ModuleFiltration.HasFiltration S m M →
    ∀ (X : ModuleCat.{u} A) [IsArtinian A X] [IsNoetherian A X] (i : X ⟶ M) (r : M ⟶ X),
      i ≫ r = 𝟙 X →
      ∃ m' : List (SimpleLabel A), (∀ l ∈ m', P (greatestLabel hsum hK l)) ∧
        ModuleFiltration.HasFiltration (labelStandard hsum hK hfin he subProj) m' X := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hn hPm M hM X _ _ i r hir
  have hir' : ∀ x, r (i x) = x := fun x => congrArg (fun φ => φ.hom x) hir
  have hirl : r.hom ∘ₗ i.hom = LinearMap.id := LinearMap.ext hir'
  rcases m with _ | ⟨c0, m0⟩
  · cases hM with
    | zero hM0 =>
      refine ⟨[], by simp, .zero ⟨fun x y => ?_⟩⟩
      rw [← hir' x, ← hir' y, Subsingleton.elim (i x) (i y)]
  set m := c0 :: m0 with hm
  obtain ⟨c1, hc1⟩ := Finset.exists_maximalFor β m.toFinset ⟨c0, by simp [m]⟩
  have hc1m : c1 ∈ m := List.mem_toFinset.1 hc1.1
  set ζ0 := β c1
  have hmax : ∀ c ∈ m, ¬ ζ0 < β c := fun c hc hlt =>
    hlt.not_ge (hc1.2 (List.mem_toFinset.2 hc) hlt.le)
  set U : Set Ξ₀ := {x | ¬ ζ0 < x}
  have hsupp : ∀ c ∈ m, supportedIn e β U (S c) := fun c hc =>
    supportedIn_iff.2 fun t ht z => supportedIn_iff.1 (hK.supportedIn_Iic c) t
      (fun hle => hmax c hc (lt_of_lt_of_le (not_not.1 ht) hle)) z
  set Z : T → Bool := fun c => decide (β c = ζ0)
  have hproj' : ∀ c ∈ m, Z c = true → IsProjectiveRel (supportedIn e β U) (S c) :=
    fun c _ hz => by
      have := hproj c
      rwa [show β c = ζ0 from of_decide_eq_true hz] at this
  obtain ⟨N, hN, hQ⟩ := exists_submodule_hasFiltration_filter he.idem U Z hM hsupp hproj'
  set J := stratumTraceIdeal e β ζ0
  have hZeq : ∀ c ∈ m.filter Z, β c = ζ0 := fun c hc =>
    of_decide_eq_true (List.mem_filter.1 hc).2
  have hNgen : J • (⊤ : Submodule A N) = ⊤ :=
    smul_top_eq_top_of_hasFiltration J hN fun c hc => by
      have := hgen c
      rwa [hZeq c hc] at this
  have hNeq : N = J • (⊤ : Submodule A M) := by
    apply le_antisymm
    · intro y hy
      have hmem : (⟨y, hy⟩ : N) ∈ J • (⊤ : Submodule A N) := by rw [hNgen]; trivial
      exact map_smul_top_le J N.subtype (Submodule.mem_map_of_mem hmem)
    · refine Submodule.smul_le.2 fun x hx y _ => ?_
      have hk : ∀ t, β t = ζ0 → ∀ q : M ⧸ N, e t • q = 0 := fun t ht q =>
        hQ.idempotent_smul_eq_zero (e t) (he.idem t) (fun c hc z => by
          have hne : β c ≠ ζ0 := by
            have := (List.mem_filter.1 hc).2
            simpa [Z] using this
          refine supportedIn_iff.1 (hK.supportedIn_Iic c) t (fun hle => ?_) z
          rw [Set.mem_Iic, ht] at hle
          exact hmax c (List.mem_filter.1 hc).1 (lt_of_le_of_ne hle (Ne.symm hne))) q
      have h0 := stratumTraceIdeal_smul_eq_zero hk hx (Submodule.Quotient.mk y : M ⧸ N)
      rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  subst hNeq
  have hNp : IsProjectiveRel (supportedIn e β U)
      (ModuleCat.of A ↥(J • (⊤ : Submodule A M))) :=
    isProjectiveRel_of_hasFiltration he.idem hN
      (fun c hc => hsupp c (List.mem_filter.1 hc).1)
      (fun c hc => hproj' c (List.mem_filter.1 hc).1 (List.mem_filter.1 hc).2)
  have hNs : supportedIn e β (Set.Iic ζ0) (ModuleCat.of A ↥(J • (⊤ : Submodule A M))) :=
    supportedIn_of_hasFiltration he.idem hN fun c hc => by
      have := hK.supportedIn_Iic c
      rwa [hZeq c hc] at this
  have hIicU : supportedIn e β (Set.Iic ζ0) ≤ supportedIn e β U := fun Y hY =>
    supportedIn_iff.2 fun t ht y => supportedIn_iff.1 hY t
      (fun hle => not_lt_of_ge hle (not_not.1 ht)) y
  set ζ : Set.range β := ⟨ζ0, c1, rfl⟩
  let iJ := smulTopRestrict J i.hom
  let rJ := smulTopRestrict J r.hom
  have hJ := smulTopRestrict_comp J hirl
  have hJ' : ∀ x, rJ (iJ x) = x := fun x => congrArg (fun φ => φ x) hJ
  have hiJ : Function.Injective iJ := fun a b hab => by
    rw [← hJ' a, ← hJ' b, hab]
  have hrJ : Function.Surjective rJ := fun x => ⟨iJ x, hJ' x⟩
  have hXs : (simpleLabelling hsum hK hfin).le ζ (ModuleCat.of A ↥(J • (⊤ : Submodule A X))) := by
    rw [simpleLabelling_le hsum hK hfin he.idem, supportedIn_iff]
    intro t ht x
    apply hiJ
    rw [map_smul, map_zero]
    exact supportedIn_iff.1 hNs t ht _
  have hXp : IsProjectiveRel ((simpleLabelling hsum hK hfin).le ζ)
      (ModuleCat.of A ↥(J • (⊤ : Submodule A X))) := by
    rw [simpleLabelling_le hsum hK hfin he.idem]
    refine IsProjectiveRel.of_retract (ModuleCat.ofHom iJ) (ModuleCat.ofHom rJ) ?_
      (hNp.mono hIicU)
    rw [← ModuleCat.ofHom_comp, hJ, ModuleCat.ofHom_id]
  have hXg : stratumTraceIdeal e β ζ.1 • (⊤ : Submodule A ↥(J • (⊤ : Submodule A X))) = ⊤ :=
    stratumTraceIdeal_smul_top_eq_top_of_surjective rJ hrJ hNgen
  obtain ⟨m1, hm1, hf1⟩ := exists_moduleFiltration_of_hasFiltration
    (hasFiltration_labelStandard_of_isProjectiveRel hsum hK hfin he subProj subProjCover
      isSubProjectiveCover ζ (ModuleCat.of A ↥(J • (⊤ : Submodule A X))) hXs hXp hXg)
  let iQ := smulTopMapQ J i.hom
  let rQ := smulTopMapQ J r.hom
  have hQc := smulTopMapQ_comp J hirl
  have hlt : (m.filter fun c => !Z c).length < n := by
    rw [← hn, List.length_filter_lt_length_iff_exists]
    exact ⟨c1, hc1m, by simp [Z, ζ0]⟩
  obtain ⟨m2, hm2, hf2⟩ := ih _ hlt _ rfl
    (fun c hc => hPm c (List.mem_filter.1 hc).1) _ hQ
    (ModuleCat.of A (X ⧸ (J • (⊤ : Submodule A X)))) (ModuleCat.ofHom iQ) (ModuleCat.ofHom rQ)
    (by rw [← ModuleCat.ofHom_comp, hQc, ModuleCat.ofHom_id])
  refine ⟨m2 ++ m1, fun l hl => ?_, ModuleFiltration.HasFiltration.extension hf2
    (J • (⊤ : Submodule A X)).subtype (J • (⊤ : Submodule A X)).mkQ
    Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) hf1⟩
  rcases List.mem_append.1 hl with hl | hl
  · exact hm2 l hl
  · rw [hm1 l hl]
    exact hPm c1 hc1m

end Strata

end

end Categorification.TensorProductCategorification
