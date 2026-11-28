/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StratumQuotientSimple

/-!
# Projective modules map onto standard modules

Part of the condition on projectives of Losev–Webster, arXiv:1303.1336v3, Definition 2.1: a
projective object `P` with an epimorphism onto the simple object `L(λ)` maps epimorphically onto
the standard object `Δ(λ) = Δ_ξ P_ξ(λ)`, `ξ = ρ(λ)`.

* `epi_of_epi_comp_standardCover`: for an adjunction `Δ ⊣ π` with invertible unit and `π`
  preserving epimorphisms, and a projective cover `c : X ⟶ π L`, the adjoint map
  `q : Δ X ⟶ L` of `c` detects epimorphisms: `g ≫ q` epi implies `g` epi.
* `exists_epi_labelStandardization`: for the idempotent stratification, every projective module
  with an epimorphism onto `L(λ)` has an epimorphism onto `Δ_ξ X` whenever `X ⟶ π_ξ L(λ)` is a
  projective cover in `C_ξ`.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe u

noncomputable section

section Generic

variable {D S : Type*} [Category* D] [Category* S] [Abelian D] [Abelian S]
  {Δ : S ⥤ D} {π : D ⥤ S} (adj : Δ ⊣ π) [IsIso adj.unit] [π.PreservesEpimorphisms]

/-- **The adjoint of a projective cover detects epimorphisms.** For `Δ ⊣ π` with invertible
unit and `π` preserving epimorphisms, and a projective cover `c : X ⟶ π L`, a morphism
`g : Y ⟶ Δ X` is an epimorphism as soon as its composite with the adjoint `Δ X ⟶ L` of `c` is. -/
theorem epi_of_epi_comp_standardCover {X : S} {L : D} {c : X ⟶ π.obj L}
    (hc : IsProjectiveCover c) {Y : D} (g : Y ⟶ Δ.obj X)
    (h : Epi (g ≫ (adj.homEquiv X L).symm c)) : Epi g := by
  set q := (adj.homEquiv X L).symm c
  have := adj.isRightAdjoint
  have hq : adj.unit.app X ≫ π.map q = c :=
    (adj.homEquiv_unit X L q).symm.trans (Equiv.apply_symm_apply _ _)
  have h1 : Epi ((π.map g ≫ inv (adj.unit.app X)) ≫ c) := by
    rw [← hq, Category.assoc, IsIso.inv_hom_id_assoc, ← π.map_comp]
    infer_instance
  have h2 : Epi (π.map g ≫ inv (adj.unit.app X)) := hc.essential _ h1
  have h3 : Epi (π.map g) := by
    have : π.map g = (π.map g ≫ inv (adj.unit.app X)) ≫ adj.unit.app X := by simp
    rw [this]
    infer_instance
  apply Abelian.epi_of_cokernel_π_eq_zero
  have h4 : π.map (cokernel.π g) = 0 := by
    rw [← cancel_epi (π.map g), ← π.map_comp, cokernel.condition, π.map_zero, comp_zero]
  apply (adj.homEquiv X (cokernel g)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h4, comp_zero, π.map_zero,
    comp_zero]

end Generic

section FullSubcategory

variable {C : Type*} [Category* C] (Q : ObjectProperty C)

/-- A morphism of a full subcategory is an epimorphism when its underlying morphism is. -/
theorem epi_of_epi_hom {X Y : Q.FullSubcategory} (f : X ⟶ Y) (h : Epi f.hom) : Epi f :=
  ⟨fun u v huv => ObjectProperty.hom_ext _ ((cancel_epi f.hom).1
    (by rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
      huv]))⟩

end FullSubcategory

section Strata

variable {A : Type u} [Ring A] {T : Type*} [Fintype T] {e : T → A} {Ξ₀ : Type u}
  [PartialOrder Ξ₀] {β : T → Ξ₀} {S : T → ModuleCat.{u} A} (hsum : ∑ t, e t = 1)
  (hK : HasStandardQuotients e β S) (hfin : Finite (SimpleLabel A))
  (he : OrthogonalIdempotents e)

/-- **The standard cover `Δ_ξ X ⟶ L`**: for `L ∈ C_{≤ξ}` simple with `π_ξ L` simple and a
projective cover `c : X ⟶ π_ξ L` in `C_ξ`, the adjoint `Δ_ξ X ⟶ L` of `c` is an epimorphism. -/
theorem epi_labelStandardCover (ξ : Set.range β)
    [((simpleLabelling hsum hK hfin).le ξ).IsSerreClass]
    (Lσ : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory) [Simple Lσ.obj]
    (hS : Simple ((labelStratumQuotient hsum hK hfin he ξ).obj Lσ))
    {X : ModuleCat.{u} (StratumCorner β ξ.1 he)}
    {c : X ⟶ (labelStratumQuotient hsum hK hfin he ξ).obj Lσ}
    (hc : IsProjectiveCover c) :
    Epi (((labelStandardizationAdjunction hsum hK hfin he ξ).homEquiv X Lσ).symm c).hom := by
  set adj := labelStandardizationAdjunction hsum hK hfin he ξ
  set q := (adj.homEquiv X Lσ).symm c
  have hq : q.hom ≠ 0 := by
    intro h0
    have hq0 : q = 0 := ObjectProperty.hom_ext _ h0
    have hc0 : c = 0 := by
      have := adj.isRightAdjoint
      rw [← Equiv.apply_symm_apply (adj.homEquiv X Lσ) c, Adjunction.homEquiv_unit]
      change _ ≫ _ = _
      rw [show (adj.homEquiv X Lσ).symm c = q from rfl, hq0, Functor.map_zero, comp_zero]
    have := hc.epi
    rw [hc0] at this
    have := hS
    exact Simple.not_isZero _
      (IsZero.of_epi_zero X ((labelStratumQuotient hsum hK hfin he ξ).obj Lσ))
  exact epi_of_nonzero_to_simple hq

/-- **Projectives map onto standard modules** (part of Losev–Webster, arXiv:1303.1336v3,
Definition 2.1), for any stratum `ξ`: if `L ∈ C_{≤ξ}` is simple with `π_ξ L` simple, `P` is
projective with an epimorphism onto `L` and `X ⟶ π_ξ L` is a projective cover in `C_ξ`, then
`P` has an epimorphism onto `Δ_ξ X`. -/
theorem exists_epi_labelStandardization_of_simple (ξ : Set.range β)
    [((simpleLabelling hsum hK hfin).le ξ).IsSerreClass]
    (Lσ : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory) [Simple Lσ.obj]
    (hS : Simple ((labelStratumQuotient hsum hK hfin he ξ).obj Lσ))
    {X : ModuleCat.{u} (StratumCorner β ξ.1 he)}
    {c : X ⟶ (labelStratumQuotient hsum hK hfin he ξ).obj Lσ}
    (hc : IsProjectiveCover c) {P : ModuleCat.{u} A} [Projective P] (p : P ⟶ Lσ.obj)
    [Epi p] :
    ∃ f : P ⟶ ((labelStandardization hsum hK hfin he ξ).obj X).obj, Epi f := by
  set adj := labelStandardizationAdjunction hsum hK hfin he ξ
  obtain ⟨h1, h2⟩ := InductionAlong.functor_full_faithful.{u, u} (stratumCornerIncl β ξ.1 he)
    (stratumCornerIncl_injective β ξ.1 he) (stratumCornerIncl_corner β ξ.1 he)
  have : (labelStandardization hsum hK hfin he ξ).Full := by
    unfold labelStandardization; infer_instance
  have : (labelStandardization hsum hK hfin he ξ).Faithful := by
    unfold labelStandardization; infer_instance
  have : PreservesFiniteColimits (stratumQuotient β ξ.1 he) := by
    unfold stratumQuotient; infer_instance
  have : (labelStratumQuotient hsum hK hfin he ξ).PreservesEpimorphisms := by
    unfold labelStratumQuotient; infer_instance
  set q := (adj.homEquiv X Lσ).symm c
  have hq : q.hom ≠ 0 := by
    intro h0
    have hq0 : q = 0 := ObjectProperty.hom_ext _ h0
    have hc0 : c = 0 := by
      have := adj.isRightAdjoint
      rw [← Equiv.apply_symm_apply (adj.homEquiv X Lσ) c, Adjunction.homEquiv_unit]
      change _ ≫ _ = _
      rw [show (adj.homEquiv X Lσ).symm c = q from rfl, hq0, Functor.map_zero, comp_zero]
    have := hc.epi
    rw [hc0] at this
    have := hS
    exact Simple.not_isZero _
      (IsZero.of_epi_zero X ((labelStratumQuotient hsum hK hfin he ξ).obj Lσ))
  have : Epi q.hom := epi_labelStandardCover hsum hK hfin he ξ Lσ hS hc
  refine ⟨Projective.factorThru p q.hom, ?_⟩
  set f := Projective.factorThru p q.hom
  have hf : f ≫ q.hom = p := Projective.factorThru_comp p q.hom
  have hΔ := ((labelStandardization hsum hK hfin he ξ).obj X).property
  have hK' : (simpleLabelling hsum hK hfin).le ξ (kernel (cokernel.π f)) :=
    ((simpleLabelling hsum hK hfin).le ξ).prop_of_mono (kernel.ι (cokernel.π f)) hΔ
  have hC : (simpleLabelling hsum hK hfin).le ξ (cokernel f) :=
    ((simpleLabelling hsum hK hfin).le ξ).prop_of_epi (cokernel.π f) hΔ
  let g : (⟨_, hK'⟩ : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory) ⟶
      (labelStandardization hsum hK hfin he ξ).obj X := ObjectProperty.homMk (kernel.ι _)
  let h : (labelStandardization hsum hK hfin he ξ).obj X ⟶
      (⟨_, hC⟩ : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory) :=
    ObjectProperty.homMk (cokernel.π f)
  have hgq : Epi (g ≫ q) := by
    apply epi_of_epi_hom
    rw [ObjectProperty.FullSubcategory.comp_hom]
    change Epi (kernel.ι _ ≫ q.hom)
    have : kernel.lift _ f (cokernel.condition f) ≫ (kernel.ι _ ≫ q.hom) = p := by
      rw [kernel.lift_ι_assoc, hf]
    have : Epi (kernel.lift _ f (cokernel.condition f) ≫ (kernel.ι _ ≫ q.hom)) := by
      rw [this]; infer_instance
    exact epi_of_epi (kernel.lift _ f (cokernel.condition f)) _
  have hg : Epi g := epi_of_epi_comp_standardCover adj hc g hgq
  have hgh : g ≫ h = 0 := ObjectProperty.hom_ext _ (kernel.condition _)
  have hh : h = 0 := by rw [← cancel_epi g, hgh, comp_zero]
  exact Abelian.epi_of_cokernel_π_eq_zero _ (congrArg (fun u => u.hom) hh)

/-- **Projectives map onto standard modules** (part of Losev–Webster, arXiv:1303.1336v3,
Definition 2.1): if `P` is projective with an epimorphism onto `L(λ)` and `X ⟶ π_ξ L(λ)`,
`ξ = ρ(λ)`, is a projective cover in `C_ξ`, then `P` has an epimorphism onto
`Δ(λ) = Δ_ξ X`. -/
theorem exists_epi_labelStandardization (l : SimpleLabel A)
    [((simpleLabelling hsum hK hfin).le (greatestLabel hsum hK l)).IsSerreClass]
    {X : ModuleCat.{u} (StratumCorner β (greatestLabel hsum hK l).1 he)}
    {c : X ⟶ (labelStratumQuotient hsum hK hfin he _).obj
      ⟨l.simple, (simpleLabelling hsum hK hfin).le_simple l⟩}
    (hc : IsProjectiveCover c) {P : ModuleCat.{u} A} [Projective P] (p : P ⟶ l.simple)
    [Epi p] :
    ∃ f : P ⟶ ((labelStandardization hsum hK hfin he (greatestLabel hsum hK l)).obj X).obj,
      Epi f :=
  have : Simple (⟨l.simple, (simpleLabelling hsum hK hfin).le_simple l⟩ :
    ((simpleLabelling hsum hK hfin).le (greatestLabel hsum hK l)).FullSubcategory).obj :=
    SimpleLabel.simple_simple l
  exists_epi_labelStandardization_of_simple hsum hK hfin he _ _
    (simple_labelStratumQuotient hsum hK hfin he l) hc p

end Strata

end

end Categorification.TensorProductCategorification
