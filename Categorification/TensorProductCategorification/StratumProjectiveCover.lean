/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StandardizationProjectiveCover

/-!
# Projective covers and standard modules in a stratum

Inputs for the condition on projectives of Losev–Webster, arXiv:1303.1336v3, Definition 2.1,
for the idempotent stratification of `IdempotentStandardStratification.lean`.

* `IsProjectiveRel 𝒞 P`: maps from `P` lift along epimorphisms out of objects of `𝒞`.
* `IsProjectiveCover.ker_eq`, `IsProjectiveCover.of_epi_simple`: an epimorphism from the
  projective cover of a simple module onto a simple module has the same kernel, and is again a
  projective cover.
* `IsProjectiveCover.essential_of_comp`: a factor `D ⟶ L` of a projective cover through an
  epimorphism `P ⟶ D` is essential.
* `IsProjectiveCover.exists_retract`: the projective cover of a simple quotient of a projective
  module `M` is a retract of `M`.
* `isProjectiveRel_labelStandardization`, `epi_of_epi_comp_labelStandardCover`: `Δ_ξ X` is
  projective in `C_{≤ξ}` for projective `X`, and the standard cover `Δ_ξ X ⟶ L` is essential.
* `ker_eq_stratumIdeal_smul_top`: the kernel of an epimorphism from the projective cover `P` of
  a simple `L` onto a projective object `D` of `C_{≤ξ}` with an epimorphism onto `L` is
  `I_ξ P`.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe u

noncomputable section

section Generic

variable {A : Type u} [Ring A]

/-- `P` is **projective relative to** `𝒞`: maps from `P` lift along epimorphisms `Y ⟶ Z` with
`Y` in `𝒞`. -/
def IsProjectiveRel (𝒞 : ObjectProperty (ModuleCat.{u} A)) (P : ModuleCat.{u} A) : Prop :=
  ∀ ⦃Y Z : ModuleCat.{u} A⦄, 𝒞 Y → ∀ (g : Y ⟶ Z), Epi g → ∀ h : P ⟶ Z,
    ∃ h' : P ⟶ Y, h' ≫ g = h

/-- Relative projectivity passes to retracts. -/
theorem IsProjectiveRel.of_retract {𝒞 : ObjectProperty (ModuleCat.{u} A)}
    {X P : ModuleCat.{u} A} (i : X ⟶ P) (r : P ⟶ X) (hir : i ≫ r = 𝟙 X)
    (hP : IsProjectiveRel 𝒞 P) : IsProjectiveRel 𝒞 X := by
  intro Y Z hY g hg h
  obtain ⟨h', hh'⟩ := hP hY g hg (r ≫ h)
  exact ⟨i ≫ h', by rw [Category.assoc, hh', ← Category.assoc, hir, Category.id_comp]⟩

/-- An epimorphism from the projective cover of a simple module onto a simple module has the
kernel of the cover. -/
theorem IsProjectiveCover.ker_eq {P L L' : ModuleCat.{u} A} {p : P ⟶ L}
    (hp : IsProjectiveCover p) [Simple L] [Simple L'] (u : P ⟶ L') [Epi u] :
    LinearMap.ker u.hom = LinearMap.ker p.hom := by
  have : IsSimpleModule A L := (simple_iff_isSimpleModule' L).1 inferInstance
  have : IsSimpleModule A L' := (simple_iff_isSimpleModule' L').1 inferInstance
  have hu := (ModuleCat.epi_iff_surjective u).1 inferInstance
  have := hp.epi
  have hps := (ModuleCat.epi_iff_surjective p).1 inferInstance
  have hK := LinearMap.isCoatom_ker_of_surjective hu
  rcases IsSimpleOrder.eq_bot_or_eq_top ((LinearMap.ker u.hom).map p.hom) with h | h
  · have hle : LinearMap.ker u.hom ≤ LinearMap.ker p.hom := fun x hx => by
      have hx' := Submodule.mem_map_of_mem (f := p.hom) hx
      rw [h, Submodule.mem_bot] at hx'
      exact hx'
    rcases (hK.le_iff.1 hle) with h' | h'
    · exfalso
      have := IsSimpleModule.nontrivial A L
      obtain ⟨y, hy⟩ := exists_ne (0 : L)
      obtain ⟨x, rfl⟩ := hps y
      exact hy (LinearMap.mem_ker.1 (h' ▸ Submodule.mem_top))
    · exact h'.symm
  · exfalso
    let ι : ModuleCat.of A (LinearMap.ker u.hom) ⟶ P :=
      ModuleCat.ofHom (LinearMap.ker u.hom).subtype
    have hι : Epi (ι ≫ p) := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      have hy : y ∈ (LinearMap.ker u.hom).map p.hom := h ▸ Submodule.mem_top
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hιs := (ModuleCat.epi_iff_surjective ι).1 (hp.essential ι hι)
    have := IsSimpleModule.nontrivial A L'
    obtain ⟨y, hy⟩ := exists_ne (0 : L')
    obtain ⟨x, rfl⟩ := hu y
    obtain ⟨⟨x', hx'⟩, rfl⟩ := hιs x
    exact hy hx'

/-- An epimorphism from the projective cover of a simple module onto a simple module is again a
projective cover. -/
theorem IsProjectiveCover.of_epi_simple {P L L' : ModuleCat.{u} A} {p : P ⟶ L}
    (hp : IsProjectiveCover p) [Simple L] [Simple L'] (u : P ⟶ L') [Epi u] :
    IsProjectiveCover u where
  projective := hp.projective
  epi := inferInstance
  essential {Y} g hg := by
    refine hp.essential g (epi_of_nonzero_to_simple fun h0 => ?_)
    have hz : g ≫ u = 0 := by
      ext y
      have : g y ∈ LinearMap.ker p.hom := by
        rw [LinearMap.mem_ker]
        exact congrArg (fun φ => φ.hom y) h0
      rw [← hp.ker_eq u] at this
      exact this
    rw [hz] at hg
    exact Simple.not_isZero L' (IsZero.of_epi_zero Y L')

/-- **Essential factors**: if `π ≫ π' = u` for a projective cover `u` and an epimorphism `π`,
then `π'` is essential. -/
theorem IsProjectiveCover.essential_of_comp {P D L : ModuleCat.{u} A} {u : P ⟶ L}
    (hu : IsProjectiveCover u) (π : P ⟶ D) [Epi π] (π' : D ⟶ L) (h : π ≫ π' = u)
    {Y : ModuleCat.{u} A} (g : Y ⟶ D) (hg : Epi (g ≫ π')) : Epi g := by
  have hπ := (ModuleCat.epi_iff_surjective π).1 inferInstance
  have hgs := (ModuleCat.epi_iff_surjective _).1 hg
  set M := (LinearMap.range g.hom).comap π.hom
  let ι : ModuleCat.of A M ⟶ P := ModuleCat.ofHom M.subtype
  have hι : Epi (ι ≫ u) := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨z, rfl⟩ := hgs y
    obtain ⟨x, hx⟩ := hπ (g z)
    refine ⟨⟨x, ⟨z, hx.symm⟩⟩, ?_⟩
    rw [← h]
    change π' (π x) = π' (g z)
    rw [hx]
  have hιs := (ModuleCat.epi_iff_surjective ι).1 (hu.essential ι hι)
  rw [ModuleCat.epi_iff_surjective]
  intro d
  obtain ⟨x, rfl⟩ := hπ d
  obtain ⟨⟨x', hx'⟩, rfl⟩ := hιs x
  exact hx'

/-- **Projective covers of simple quotients are retracts**: if a projective module `M` maps onto
the simple module `L` with projective cover `p : P ⟶ L`, then `P` is a retract of `M`. -/
theorem IsProjectiveCover.exists_retract {P L M : ModuleCat.{u} A} {p : P ⟶ L}
    (hp : IsProjectiveCover p) [Projective M] (q : M ⟶ L) [Epi q] :
    ∃ (i : P ⟶ M) (r : M ⟶ P), i ≫ r = 𝟙 P := by
  have := hp.epi
  have := hp.projective
  have hr : Epi (Projective.factorThru q p) :=
    hp.essential _ (by rw [Projective.factorThru_comp]; infer_instance)
  exact ⟨Projective.factorThru (𝟙 P) (Projective.factorThru q p), _,
    Projective.factorThru_comp _ _⟩

end Generic

section Strata

variable {A : Type u} [Ring A] {T : Type*} [Fintype T] {e : T → A} {Ξ₀ : Type u}
  [PartialOrder Ξ₀] {β : T → Ξ₀} {S : T → ModuleCat.{u} A} (hsum : ∑ t, e t = 1)
  (hK : HasStandardQuotients e β S) (hfin : Finite (SimpleLabel A))
  (he : OrthogonalIdempotents e)

/-- `π_ξ` preserves epimorphisms. -/
theorem labelStratumQuotient_preservesEpimorphisms (ξ : Set.range β) :
    (labelStratumQuotient hsum hK hfin he ξ).PreservesEpimorphisms := by
  have : PreservesFiniteColimits (stratumQuotient β ξ.1 he) := by
    unfold stratumQuotient; infer_instance
  unfold labelStratumQuotient; infer_instance

/-- **`Δ_ξ X` is projective in `C_{≤ξ}`** for a projective `E_ξ`-module `X`. -/
theorem isProjectiveRel_labelStandardization (ξ : Set.range β)
    [((simpleLabelling hsum hK hfin).le ξ).IsSerreClass]
    (X : ModuleCat.{u} (StratumCorner β ξ.1 he)) [Projective X] :
    IsProjectiveRel ((simpleLabelling hsum hK hfin).le ξ)
      ((labelStandardization hsum hK hfin he ξ).obj X).obj := by
  have := labelStratumQuotient_preservesEpimorphisms hsum hK hfin he ξ
  have := (labelStandardizationAdjunction hsum hK hfin he ξ).map_projective X inferInstance
  intro Y Z hY g hg h
  have hZ := ((simpleLabelling hsum hK hfin).le ξ).prop_of_epi g hY
  let g' : (⟨Y, hY⟩ : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory) ⟶ ⟨Z, hZ⟩ :=
    ObjectProperty.homMk g
  have : Epi g' := epi_of_epi_hom _ g' hg
  let h' : (labelStandardization hsum hK hfin he ξ).obj X ⟶ ⟨Z, hZ⟩ := ObjectProperty.homMk h
  exact ⟨(Projective.factorThru h' g').hom,
    congrArg (fun φ => φ.hom) (Projective.factorThru_comp h' g')⟩

/-- **The standard cover is essential**: for `L ∈ C_{≤ξ}`, a projective cover
`c : X ⟶ π_ξ L` and `Y ∈ C_{≤ξ}`, a morphism `g : Y ⟶ Δ_ξ X` is an epimorphism as soon as its
composite with the standard cover `Δ_ξ X ⟶ L` is. -/
theorem epi_of_epi_comp_labelStandardCover (ξ : Set.range β)
    [((simpleLabelling hsum hK hfin).le ξ).IsSerreClass]
    (Lσ : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory)
    {X : ModuleCat.{u} (StratumCorner β ξ.1 he)}
    {c : X ⟶ (labelStratumQuotient hsum hK hfin he ξ).obj Lσ}
    (hc : IsProjectiveCover c) {Y : ModuleCat.{u} A} (hY : (simpleLabelling hsum hK hfin).le ξ Y)
    (g : Y ⟶ ((labelStandardization hsum hK hfin he ξ).obj X).obj)
    (hg : Epi (g ≫ (((labelStandardizationAdjunction hsum hK hfin he ξ).homEquiv X Lσ).symm
      c).hom)) : Epi g := by
  set adj := labelStandardizationAdjunction hsum hK hfin he ξ
  obtain ⟨h1, h2⟩ := InductionAlong.functor_full_faithful.{u, u} (stratumCornerIncl β ξ.1 he)
    (stratumCornerIncl_injective β ξ.1 he) (stratumCornerIncl_corner β ξ.1 he)
  have : (labelStandardization hsum hK hfin he ξ).Full := by
    unfold labelStandardization; infer_instance
  have : (labelStandardization hsum hK hfin he ξ).Faithful := by
    unfold labelStandardization; infer_instance
  have := labelStratumQuotient_preservesEpimorphisms hsum hK hfin he ξ
  let g' : (⟨Y, hY⟩ : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory) ⟶
      (labelStandardization hsum hK hfin he ξ).obj X := ObjectProperty.homMk g
  have : Epi g' := epi_of_epi_comp_standardCover adj hc g' (epi_of_epi_hom _ _ hg)
  have := ((simpleLabelling hsum hK hfin).le ξ).preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact ((simpleLabelling hsum hK hfin).le ξ).ι.map_epi g'

include he in
/-- **The kernel of `P ⟶ D` is `I_ξ P`**: let `p : P ⟶ L` be a projective cover of a simple
module, `D ∈ C_{≤ξ}` projective in `C_{≤ξ}` with an epimorphism `q : D ⟶ L`, and
`f : P ⟶ D` an epimorphism. Then `ker f = I_ξ P`. -/
theorem ker_eq_stratumIdeal_smul_top (ξ : Set.range β) {P L D : ModuleCat.{u} A} [Simple L]
    {p : P ⟶ L} (hp : IsProjectiveCover p) (hD : (simpleLabelling hsum hK hfin).le ξ D)
    (hDp : IsProjectiveRel ((simpleLabelling hsum hK hfin).le ξ) D) (q : D ⟶ L) [Epi q]
    (f : P ⟶ D) [Epi f] :
    LinearMap.ker f.hom = stratumIdeal e β ξ.1 • (⊤ : Submodule A P) := by
  set J := stratumIdeal e β ξ.1
  set N : Submodule A P := J • ⊤
  rw [simpleLabelling_le hsum hK hfin he.idem] at hD hDp
  have hJ := isTorsionBySet_stratumIdeal hD
  have hN : N ≤ LinearMap.ker f.hom := Submodule.smul_le.2 fun x hx m _ => by
    rw [LinearMap.mem_ker, map_smul]
    exact hJ (x := f m) (a := ⟨x, hx⟩)
  let D' : ModuleCat.{u} A := ModuleCat.of A (P ⧸ N)
  let π : P ⟶ D' := ModuleCat.ofHom N.mkQ
  have : Epi π := (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective
  let fb : D' ⟶ D := ModuleCat.ofHom (N.liftQ f.hom hN)
  have hπf : π ≫ fb = f := by ext; rfl
  have hD' : supportedIn e β (Set.Iic ξ.1) D' := by
    rw [supportedIn_iff]
    intro t ht m
    obtain ⟨m, rfl⟩ := N.mkQ_surjective m
    change Submodule.Quotient.mk (e t • m) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (idempotentsOff_subset_stratumIdeal e β ξ.1 ⟨t, ht, rfl⟩)
      Submodule.mem_top
  have : Epi fb := by
    have : Epi (π ≫ fb) := by rw [hπf]; infer_instance
    exact epi_of_epi π fb
  obtain ⟨s, hs⟩ := hDp hD' fb inferInstance (𝟙 D)
  have hu := hp.of_epi_simple (f ≫ q)
  have hsq : Epi (s ≫ fb ≫ q) := by rw [← Category.assoc, hs, Category.id_comp]; infer_instance
  have : Epi s := hu.essential_of_comp π (fb ≫ q) (by rw [← Category.assoc, hπf]) s hsq
  have : Mono s := ⟨fun a b hab => by
    rw [← Category.comp_id a, ← Category.comp_id b, ← hs, ← Category.assoc, ← Category.assoc,
      hab]⟩
  have : IsIso s := isIso_of_mono_of_epi s
  have hfb : fb = inv s := by
    rw [← Category.id_comp fb, ← IsIso.inv_hom_id s, Category.assoc, hs, Category.comp_id]
  have hinj : Function.Injective fb.hom := by
    have : Mono fb := by rw [hfb]; infer_instance
    exact (ModuleCat.mono_iff_injective fb).1 this
  rw [← hπf]
  change LinearMap.ker (fb.hom ∘ₗ N.mkQ) = N
  rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.2 hinj, Submodule.comap_bot, Submodule.ker_mkQ]

end Strata

end

end Categorification.TensorProductCategorification
