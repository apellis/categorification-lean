/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CornerInducedBaseChange
import Categorification.Algebra.RightOrthogonalExtension

/-!
# Right orthogonality over a quotient ring, assembled from pieces over the ring

Let `ρ : R → R̄` be a surjective ring map and `M` an `R`-module killed by the kernel of `ρ`, so
that `M` is an `R̄`-module (`moduleOfKerKilled`). Its `R̄`-submodules are its `R`-submodules and its
`R̄`-linear isomorphisms are its `R`-linear ones. So right orthogonality of `M` over `R̄`
(`IsRightOrthogonal`, the module form of `Ext^{≤ 1}_{R̄}(L, M) = 0`) can be assembled from
`R`-linear data:

* it is invariant under `R`-linear isomorphisms (`IsRightOrthogonal.kerKilled_of_linearEquiv`);
* it holds for `M` when it holds for the two summands of an `R`-linear direct sum decomposition
  (`IsRightOrthogonal.kerKilled_of_isCompl`), or for all summands of a finite one
  (`IsRightOrthogonal.kerKilled_of_iSupIndep`);
* it holds for `M` when it holds for all layers of a finite filtration by `R`-submodules
  (`IsRightOrthogonal.kerKilled_of_filtration`).

In the trace half of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the head-strand layers are `R̄ = T̃^{μ μ*}`-modules
whose decompositions (outer and inner Mackey sums, prefix shuffles) are only known over the KLR
algebra `R` of the window; these lemmas transport right orthogonality through them. The finite
direct sum case also holds over any ring (`IsRightOrthogonal.of_iSupIndep`).

## Main definitions

* `Categorification.linearEquivOfKerKilled`.

## Main results

* `Categorification.IsRightOrthogonal.of_iSupIndep`,
  `Categorification.IsRightOrthogonal.kerKilled_of_linearEquiv`,
  `Categorification.IsRightOrthogonal.kerKilled_of_isCompl`,
  `Categorification.IsRightOrthogonal.kerKilled_of_iSupIndep`,
  `Categorification.IsRightOrthogonal.kerKilled_of_filtration`.
-/

set_option linter.style.haveILetI false

universe u

noncomputable section

namespace Categorification

open Submodule

namespace IsRightOrthogonal

section Sum

variable {C : Type u} [Ring C] {L G : Type u} [AddCommGroup L] [Module C L]
  [AddCommGroup G] [Module C G]

/-- Two submodules of `A ⊔ B` that come from disjoint `A` and `B` are complements there. -/
theorem isCompl_comap_sup {A B : Submodule C G} (hAB : Disjoint A B) :
    IsCompl (A.comap (A ⊔ B).subtype) (B.comap (A ⊔ B).subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hA hB
    exact Subtype.ext ((Submodule.disjoint_def.1 hAB) x.1 hA hB)
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    exact Submodule.mem_sup.2 ⟨⟨a, Submodule.mem_sup_left ha⟩, ha,
      ⟨b, Submodule.mem_sup_right hb⟩, hb, rfl⟩

/-- `A ⊔ B` is right orthogonal when the disjoint submodules `A` and `B` are. -/
theorem sup_of_disjoint {A B : Submodule C G} (hAB : Disjoint A B)
    (hA : IsRightOrthogonal C L A) (hB : IsRightOrthogonal C L B) :
    IsRightOrthogonal C L ↥(A ⊔ B) :=
  of_isCompl (isCompl_comap_sup hAB)
    (hA.of_linearEquiv (Submodule.comapSubtypeEquivOfLe le_sup_left).symm)
    (hB.of_linearEquiv (Submodule.comapSubtypeEquivOfLe le_sup_right).symm)

/-- **Right orthogonality is closed under finite direct sums of submodules.** -/
theorem of_iSupIndep {ι : Type*} [Finite ι] {A : ι → Submodule C G} (hind : iSupIndep A)
    (htop : ⨆ i, A i = ⊤) (h : ∀ i, IsRightOrthogonal C L (A i)) :
    IsRightOrthogonal C L G := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, IsRightOrthogonal C L (⨆ i ∈ s, A i : Submodule C G) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset ι), A i) = ⊥ := by simp
      rw [hbot]
      exact of_subsingleton
    | insert a s has ih =>
      rw [Finset.iSup_insert]
      refine sup_of_disjoint ?_ (h a) ih
      exact (hind a).mono_right (iSup₂_le fun i hi =>
        le_iSup₂_of_le i (fun (h' : i = a) => has (h' ▸ hi)) le_rfl)
  have h1 := key Finset.univ
  have hu : (⨆ i ∈ (Finset.univ : Finset ι), A i) = ⊤ := by simpa using htop
  rw [hu] at h1
  exact h1.of_linearEquiv Submodule.topEquiv

end Sum

end IsRightOrthogonal

section KerKilled

variable {R Rb : Type u} [Ring R] [Ring Rb] (ρ : R →+* Rb) (hρ : Function.Surjective ρ)

/-- An additive isomorphism of `R̄`-modules commuting with the action of `ρ(R)` is `R̄`-linear. -/
def linearEquivOfKerKilled {P P' : Type u} [AddCommGroup P] [AddCommGroup P'] [Module Rb P]
    [Module Rb P'] (e : P ≃+ P') (he : ∀ (a : R) (p : P), e (ρ a • p) = ρ a • e p) :
    P ≃ₗ[Rb] P' :=
  { e with
    map_smul' := fun b p => by
      obtain ⟨a, rfl⟩ := hρ b
      exact he a p }

namespace IsRightOrthogonal

variable {ρ hρ} {L : Type u} [AddCommGroup L] [Module Rb L]
  {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0) (hM' : ∀ a, ρ a = 0 → ∀ x : M', a • x = 0)

/-- **Right orthogonality over the quotient is invariant under `R`-linear isomorphisms.** -/
theorem kerKilled_of_linearEquiv (e : M ≃ₗ[R] M')
    (h : letI := moduleOfKerKilled ρ hρ M hM; IsRightOrthogonal Rb L M) :
    letI := moduleOfKerKilled ρ hρ M' hM'; IsRightOrthogonal Rb L M' := by
  letI := moduleOfKerKilled ρ hρ M hM
  letI := moduleOfKerKilled ρ hρ M' hM'
  refine h.of_linearEquiv (linearEquivOfKerKilled ρ hρ e.toAddEquiv fun a x => ?_)
  change e (ρ a • x) = ρ a • e x
  rw [moduleOfKerKilled_smul ρ hρ M hM, moduleOfKerKilled_smul ρ hρ M' hM']
  exact e.map_smul a x

omit hM in
/-- The kernel of `ρ` kills every submodule of a module it kills. -/
theorem ker_smul_submodule (A : Submodule R M) (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0)
    (a : R) (ha : ρ a = 0) (x : A) : a • x = 0 :=
  Subtype.ext (hM a ha x.1)

/-- A submodule over `R`, viewed over `R̄`, is its own descended module. -/
def submoduleOfKerKilledEquiv (A : Submodule R M) :
    letI := moduleOfKerKilled ρ hρ M hM
    letI := moduleOfKerKilled ρ hρ A (ker_smul_submodule A hM)
    submoduleOfKerKilled ρ hρ hM A ≃ₗ[Rb] A := by
  letI := moduleOfKerKilled ρ hρ M hM
  letI := moduleOfKerKilled ρ hρ A (ker_smul_submodule A hM)
  refine linearEquivOfKerKilled ρ hρ (AddEquiv.refl _) fun a x => Subtype.ext ?_
  change ρ a • x.1 = (ρ a • (show A from x)).1
  rw [moduleOfKerKilled_smul ρ hρ M hM,
    moduleOfKerKilled_smul ρ hρ A (ker_smul_submodule A hM)]
  rfl

omit hM in
/-- The `R`-submodules of a module killed by the kernel are its `R̄`-submodules. -/
def submoduleKerKilledOrderIso (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0) :
    letI := moduleOfKerKilled ρ hρ M hM
    Submodule R M ≃o Submodule Rb M := by
  letI := moduleOfKerKilled ρ hρ M hM
  exact
    { toFun := submoduleOfKerKilled ρ hρ hM
      invFun := fun B =>
        { B.toAddSubmonoid with
          smul_mem' := fun a x hx => by
            change a • x ∈ B
            rw [← moduleOfKerKilled_smul ρ hρ M hM]
            exact B.smul_mem (ρ a) hx }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- **Right orthogonality over the quotient from an `R`-linear direct sum decomposition.** -/
theorem kerKilled_of_isCompl {A B : Submodule R M} (hAB : IsCompl A B)
    (hA : letI := moduleOfKerKilled ρ hρ A (ker_smul_submodule A hM)
      IsRightOrthogonal Rb L A)
    (hB : letI := moduleOfKerKilled ρ hρ B (ker_smul_submodule B hM)
      IsRightOrthogonal Rb L B) :
    letI := moduleOfKerKilled ρ hρ M hM; IsRightOrthogonal Rb L M := by
  letI := moduleOfKerKilled ρ hρ M hM
  letI := moduleOfKerKilled ρ hρ A (ker_smul_submodule A hM)
  letI := moduleOfKerKilled ρ hρ B (ker_smul_submodule B hM)
  exact of_isCompl ((submoduleKerKilledOrderIso (ρ := ρ) (hρ := hρ) hM).isCompl hAB)
    (hA.of_linearEquiv (submoduleOfKerKilledEquiv hM A).symm)
    (hB.of_linearEquiv (submoduleOfKerKilledEquiv hM B).symm)

/-- **Right orthogonality over the quotient from a finite `R`-linear direct sum.** -/
theorem kerKilled_of_iSupIndep {ι : Type*} [Finite ι] {A : ι → Submodule R M}
    (hind : iSupIndep A) (htop : ⨆ i, A i = ⊤)
    (h : ∀ i, letI := moduleOfKerKilled ρ hρ (A i) (ker_smul_submodule (A i) hM)
      IsRightOrthogonal Rb L (A i)) :
    letI := moduleOfKerKilled ρ hρ M hM; IsRightOrthogonal Rb L M := by
  letI := moduleOfKerKilled ρ hρ M hM
  let e := submoduleKerKilledOrderIso (ρ := ρ) (hρ := hρ) hM
  letI := fun i => moduleOfKerKilled ρ hρ (A i) (ker_smul_submodule (A i) hM)
  refine of_iSupIndep (A := fun i => e (A i)) (hind.map_orderIso e) ?_
    fun i => (h i).of_linearEquiv (submoduleOfKerKilledEquiv hM (A i)).symm
  rw [← e.map_iSup, htop]
  exact e.map_top

omit hM in
/-- **Right orthogonality over the quotient from a finite filtration by `R`-submodules.** -/
theorem kerKilled_of_filtration (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0)
    (Fl : ℕ → Submodule R M) (hanti : ∀ m, Fl (m + 1) ≤ Fl m) (n : ℕ) (h0 : Fl 0 = ⊤)
    (hn : Fl n = ⊥)
    (hlay : ∀ m, m < n →
      letI := moduleOfKerKilled ρ hρ ((Fl m).map (Fl (m + 1)).mkQ)
        (ker_smul_layer ρ (Fl m) (Fl (m + 1)) hM)
      IsRightOrthogonal Rb L ((Fl m).map (Fl (m + 1)).mkQ)) :
    letI := moduleOfKerKilled ρ hρ M hM; IsRightOrthogonal Rb L M := by
  letI := moduleOfKerKilled ρ hρ M hM
  let e := submoduleKerKilledOrderIso (ρ := ρ) (hρ := hρ) hM
  letI := fun m => moduleOfKerKilled ρ hρ ((Fl m).map (Fl (m + 1)).mkQ)
    (ker_smul_layer ρ (Fl m) (Fl (m + 1)) hM)
  refine of_filtration (fun m => e (Fl m)) (fun m => e.monotone (hanti m)) n ?_ ?_
    fun m hm => (hlay m hm).of_linearEquiv (layerOfKerKilledEquiv ρ hρ hM (Fl m) (Fl (m + 1))).symm
  · rw [h0]; exact e.map_top
  · rw [hn]; exact e.map_bot

omit hM in
/-- **Right orthogonality over the quotient of the top of a finite filtration by
`R`-submodules.** -/
theorem kerKilled_of_filtration_zero (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0)
    (Fl : ℕ → Submodule R M) (hanti : ∀ m, Fl (m + 1) ≤ Fl m) (n : ℕ) (hn : Fl n = ⊥)
    (hlay : ∀ m, m < n →
      letI := moduleOfKerKilled ρ hρ ((Fl m).map (Fl (m + 1)).mkQ)
        (ker_smul_layer ρ (Fl m) (Fl (m + 1)) hM)
      IsRightOrthogonal Rb L ((Fl m).map (Fl (m + 1)).mkQ)) :
    letI := moduleOfKerKilled ρ hρ (Fl 0) (ker_smul_submodule (Fl 0) hM)
    IsRightOrthogonal Rb L (Fl 0) := by
  letI := moduleOfKerKilled ρ hρ M hM
  let e := submoduleKerKilledOrderIso (ρ := ρ) (hρ := hρ) hM
  letI := fun m => moduleOfKerKilled ρ hρ ((Fl m).map (Fl (m + 1)).mkQ)
    (ker_smul_layer ρ (Fl m) (Fl (m + 1)) hM)
  letI := moduleOfKerKilled ρ hρ (Fl 0) (ker_smul_submodule (Fl 0) hM)
  have h := of_filtration_zero (fun m => e (Fl m)) (fun m => e.monotone (hanti m)) n
    (by rw [hn]; exact e.map_bot)
    fun m hm => (hlay m hm).of_linearEquiv (layerOfKerKilledEquiv ρ hρ hM (Fl m) (Fl (m + 1))).symm
  exact h.of_linearEquiv (submoduleOfKerKilledEquiv hM (Fl 0))

end IsRightOrthogonal

end KerKilled

end Categorification
