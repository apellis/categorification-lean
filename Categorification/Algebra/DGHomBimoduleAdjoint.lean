/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DGHomBimodule
import Categorification.Algebra.DGDerivedTensorCompComparison

set_option backward.isDefEq.respectTransparency false

/-!
# The Hom bimodule presents a right adjoint

Let `S`, `R` be rings concentrated in degree `0`, `P` and `X` dg `(S, R)`-bimodules with `P`
K-projective over `S`, and `H = HOM_S(P, X)` the Hom bimodule
(`Categorification.HomBimodule.instDGBimodule`). Let `T₂` be a right adjoint of a functor
`K₂ ≅ P ⊗ᴸ_R -`, compatibly with the shifts. The adjoint of the derived evaluation
`P ⊗ᴸ_R (H ⊗ᴸ_R -) ⟶ X ⊗ᴸ_R -` is a natural transformation
`θ : H ⊗ᴸ_R - ⟶ T₂ (X ⊗ᴸ_R -)` compatible with the shifts
(`Categorification.HomBimodule.homBimoduleComparison`). It is invertible at the regular module
`R` (`isIso_homBimoduleComparison_app_regular`): composing with the derived evaluation is a
bijection `Hom_{D(R)}(W, H ⊗ᴸ_R R) ≃ Hom_{D(S)}(P ⊗ᴸ_R W, X ⊗ᴸ_R R)` for every `W`
(`bijective_derivedEvaluationMap`), which on K-projective resolutions is the `HOM`–`⊗`
adjunction on homotopy classes (`homotopic_homEquiv_symm_iff`,
`bijective_homotopyEvaluationMap_regular`). Hence `θ` is invertible when `T₂ (X ⊗ᴸ_R -)`
preserves coproducts (`isIso_homBimoduleComparison`): `T₂ (X ⊗ᴸ_R -)` is the derived tensor
product with the dg bimodule `RHom_S(P, X)`.

Used for the S-move in B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, proof of Proposition 7.22 (b), where `T₂` is the quantum trace functor. The
results are generic dg algebra.
-/

open CategoryTheory Limits DG DG.DerivedCategory MulOpposite
open scoped DG.DegreeZero

universe u

noncomputable section

namespace Categorification.HomBimodule

/-! ### The adjunction preserves homotopy -/

section HomotopyAdjunction

open DG.TensorProductOver DG.DGModule DG.DGModule.HOM DG.DGModule.HOM.LeftAction

variable {A B : Type*} {M N P : Type*} [Ring A] [DGAddCommGroup A] [Ring B] [DGAddCommGroup B]
  [AddCommGroup M] [DGAddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [DGBimodule A B M]
  [AddCommGroup N] [DGAddCommGroup N] [Module B N] [DGModule B N]
  [AddCommGroup P] [DGAddCommGroup P] [Module A P] [DGModule A P]

theorem homotopic_zero_homEquiv_symm_iff (ψ : N →ᵈᵍ[B] HOM A M P) :
    Homotopic ((homEquiv A B M N P).symm ψ) 0 ↔ Homotopic ψ 0 := by
  rw [homotopic_zero_iff_exists, homotopic_zero_iff_exists]
  have e : Cochain.ofHom ((homEquiv A B M N P).symm ψ) = uncurry (Cochain.ofHom ψ) := rfl
  rw [e]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨curry h, ?_⟩
    rw [δ_curry, ← hh, curry_uncurry]
  · rintro ⟨h, hh⟩
    refine ⟨uncurry h, ?_⟩
    apply (curryAddEquiv A B M N P 0).injective
    rw [curryAddEquiv_apply, curryAddEquiv_apply, curry_uncurry, ← δ_curry, curry_uncurry, hh]

/-- **The `HOM`–`⊗` adjunction preserves and reflects homotopy.** -/
theorem homotopic_homEquiv_symm_iff (ψ ψ' : N →ᵈᵍ[B] HOM A M P) :
    Homotopic ((homEquiv A B M N P).symm ψ) ((homEquiv A B M N P).symm ψ') ↔
      Homotopic ψ ψ' := by
  rw [Homotopic.iff_sub, Homotopic.iff_sub (f := ψ), ← map_sub]
  exact homotopic_zero_homEquiv_symm_iff _

end HomotopyAdjunction

/-! ### The evaluation map on the homotopy category -/

section HomotopyEvaluation

open TensorProductOver TensorProductOver.RightAction DGModule DGModule.HOM DGModule.HOM.LeftAction

variable {S R : Type u} [Ring S] [Ring R]
  {P X : Type u} [AddCommGroup P] [DGAddCommGroup P] [Module S P] [Module Rᵐᵒᵖ P]
  [DGBimodule S R P] [AddCommGroup X] [DGAddCommGroup X] [Module S X] [Module Rᵐᵒᵖ X]
  [DGBimodule S R X]

variable (S R P X) in
/-- The evaluation `(P ⊗_R HOM_S(P, X)) ⊗_R - ⟶ X ⊗_R -` on the homotopy category. -/
def homotopyEvaluation :
    DG.HomotopyCategory.tensorFunctor (B := R) S (TensorProductOver R P (HOM S P X)) ⟶
      DG.HomotopyCategory.tensorFunctor (B := R) S X :=
  homotopyTensorCoeffNat (evaluation S R P X) (evaluation_op_smul)

variable (S R P X) in
/-- `b : N ⟶ H ⊗_R Y` gives `P ⊗_R N ⟶ P ⊗_R (H ⊗_R Y) ≅ (P ⊗_R H) ⊗_R Y ⟶ X ⊗_R Y`, for
`H = HOM_S(P, X)`, on the homotopy category. -/
def homotopyEvaluationMap {N Y : DG.HomotopyCategory.{u} R}
    (b : N ⟶ (DG.HomotopyCategory.tensorFunctor (B := R) R (HOM S P X)).obj Y) :
    (DG.HomotopyCategory.tensorFunctor (B := R) S P).obj N ⟶
      (DG.HomotopyCategory.tensorFunctor (B := R) S X).obj Y :=
  (DG.HomotopyCategory.tensorFunctor (B := R) S P).map b ≫
    (homotopyTensorFunctorCompIso (A := S) (B := R) (C := R) P (HOM S P X)).hom.app Y ≫
    (homotopyEvaluation S R P X).app Y

theorem homotopyEvaluationMap_comp {N Y Y' : DG.HomotopyCategory.{u} R}
    (b : N ⟶ (DG.HomotopyCategory.tensorFunctor (B := R) R (HOM S P X)).obj Y) (e : Y ⟶ Y') :
    homotopyEvaluationMap S R P X
        (b ≫ (DG.HomotopyCategory.tensorFunctor (B := R) R (HOM S P X)).map e) =
      homotopyEvaluationMap S R P X b ≫
        (DG.HomotopyCategory.tensorFunctor (B := R) S X).map e := by
  have h₁ :=
    (homotopyTensorFunctorCompIso (A := S) (B := R) (C := R) P (HOM S P X)).hom.naturality e
  have h₂ := (homotopyEvaluation S R P X).naturality e
  simp only [Functor.comp_map] at h₁
  simp only [homotopyEvaluationMap, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, h₂]

theorem tensorFunctorCompIso_app_regular :
    (DGModuleCat.tensorFunctorCompIso (A := R) (B := R) (C := S) (HOM S P X) P).hom.app
        (DGModuleCat.of R R) ≫
        (tensorRegularDGIso (B := R) (TensorProductOver R P (HOM S P X))).hom =
      (DGModuleCat.tensorFunctor S P).map (tensorRegularDGIso (B := R) (HOM S P X)).hom :=
  DGModuleCat.tensor_hom_ext₂ (HOM S P X) P fun _ _ _ => rfl

/-- On dg modules: `1 ⊗ f` followed by the evaluation is the adjoint `homEquiv.symm f`. -/
theorem tensorFunctor_map_comp_evaluation {N : DGModuleCat.{u} R}
    (f : N ⟶ DGModuleCat.of R (HOM S P X)) :
    (DGModuleCat.tensorFunctor S P).map (f ≫ (tensorRegularDGIso (B := R) (HOM S P X)).inv) ≫
        (DGModuleCat.tensorFunctorCompIso (A := R) (B := R) (C := S) (HOM S P X) P).hom.app
          (DGModuleCat.of R R) ≫
        (tensorCoeffNat (evaluation S R P X) evaluation_op_smul).app (DGModuleCat.of R R) ≫
        (tensorRegularDGIso X).hom =
      DGModuleCat.ofHom ((homEquiv S R P N X).symm f.hom) := by
  rw [tensorCoeffNat_app_regular, reassoc_of% tensorFunctorCompIso_app_regular,
    ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine DGModuleCat.hom_ext ?_
  apply (homEquiv S R P N X).injective
  change homEquiv S R P N X ((evaluation S R P X).comp (lTensor S P f.hom)) =
    homEquiv S R P N X ((homEquiv S R P N X).symm f.hom)
  rw [homEquiv_comp_lTensor, evaluation, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

variable (A B : Type u) [Ring A] [Ring B] in
/-- `M ⊗_B B ≅ M` in the homotopy category of `A`. -/
def homotopyTensorRegularIso (M : Type u) [AddCommGroup M] [DGAddCommGroup M] [Module A M]
    [Module Bᵐᵒᵖ M] [DGBimodule A B M] :
    (DG.HomotopyCategory.tensorFunctor (B := B) A M).obj
        ((DG.HomotopyCategory.quotient B).obj (DGModuleCat.of B B)) ≅
      (DG.HomotopyCategory.quotient A).obj (DGModuleCat.of A M) :=
  (DG.HomotopyCategory.tensorFunctorQuotientIso A M).app _ ≪≫
    (DG.HomotopyCategory.quotient A).mapIso (tensorRegularDGIso M)

/-- **The evaluation map at the regular module on dg morphisms** is the `HOM`–`⊗` adjunction. -/
theorem homotopyEvaluationMap_quotient {N : DGModuleCat.{u} R}
    (f : N ⟶ DGModuleCat.of R (HOM S P X)) :
    homotopyEvaluationMap S R P X ((DG.HomotopyCategory.quotient R).map f ≫
        (homotopyTensorRegularIso R R (HOM S P X)).inv) =
      (DG.HomotopyCategory.tensorFunctorQuotientIso S P).hom.app N ≫
        (DG.HomotopyCategory.quotient S).map
          (DGModuleCat.ofHom ((homEquiv S R P N X).symm f.hom)) ≫
        (homotopyTensorRegularIso S R X).inv := by
  rw [← tensorFunctor_map_comp_evaluation f]
  have hc := congr_app (whiskerLeft_quotient_homotopyTensorFunctorCompIso_dg (A := S) (B := R)
    (C := R) P (HOM S P X)) (DGModuleCat.of R R)
  have hP := (DG.HomotopyCategory.tensorFunctorQuotientIso S P).hom.naturality
    (f ≫ (tensorRegularDGIso (B := R) (HOM S P X)).inv)
  have hE : (homotopyEvaluation S R P X).app
      ((DG.HomotopyCategory.quotient R).obj (DGModuleCat.of R R)) =
      (DG.HomotopyCategory.tensorFunctorQuotientIso S _).hom.app _ ≫
        (DG.HomotopyCategory.quotient S).map
          ((tensorCoeffNat (evaluation S R P X) evaluation_op_smul).app _) ≫
        (DG.HomotopyCategory.tensorFunctorQuotientIso S X).inv.app _ := rfl
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp] at hc
  simp only [Functor.comp_map] at hP
  simp only [homotopyEvaluationMap, homotopyTensorRegularIso, Iso.trans_inv, Functor.mapIso_inv,
    Iso.app_inv, hc, hE, Category.assoc]
  rw [← Functor.map_comp_assoc (DG.HomotopyCategory.tensorFunctor (B := R) S P)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← Functor.map_comp (DG.HomotopyCategory.quotient R), reassoc_of% hP,
    Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]

theorem bijective_comp_iso_hom {C : Type*} [Category C] {W Y Y' : C} (e : Y ≅ Y') :
    Function.Bijective (fun b : W ⟶ Y => b ≫ e.hom) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun c => c ≫ e.inv, fun b => by simp, fun c => by simp⟩

/-- **The evaluation map is bijective at the regular module**, for every source `N`: this is
the `HOM`–`⊗` adjunction on homotopy classes. -/
theorem bijective_homotopyEvaluationMap_regular (N : DG.HomotopyCategory.{u} R) :
    Function.Bijective (homotopyEvaluationMap S R P X (N := N)
      (Y := (DG.HomotopyCategory.quotient R).obj (DGModuleCat.of R R))) := by
  obtain ⟨N, rfl⟩ := DG.HomotopyCategory.quotient_obj_surjective N
  let eH := homotopyTensorRegularIso R R (HOM S P X)
  let eX := homotopyTensorRegularIso S R X
  let eP := (DG.HomotopyCategory.tensorFunctorQuotientIso S P).app N
  have key : ∀ f : N ⟶ DGModuleCat.of R (HOM S P X),
      homotopyEvaluationMap S R P X ((DG.HomotopyCategory.quotient R).map f ≫ eH.inv) =
        eP.hom ≫ (DG.HomotopyCategory.quotient S).map
          (DGModuleCat.ofHom ((homEquiv S R P N X).symm f.hom)) ≫ eX.inv :=
    fun f => homotopyEvaluationMap_quotient f
  have lift : ∀ b : (DG.HomotopyCategory.quotient R).obj N ⟶
      (DG.HomotopyCategory.tensorFunctor (B := R) R (HOM S P X)).obj
        ((DG.HomotopyCategory.quotient R).obj (DGModuleCat.of R R)),
      ∃ f, b = (DG.HomotopyCategory.quotient R).map f ≫ eH.inv := fun b => by
    obtain ⟨f, hf⟩ := (DG.HomotopyCategory.quotient R).map_surjective (b ≫ eH.hom)
    exact ⟨f, by rw [hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  constructor
  · intro b b' h
    obtain ⟨f, rfl⟩ := lift b
    obtain ⟨f', rfl⟩ := lift b'
    rw [key, key, cancel_epi, cancel_mono, DG.HomotopyCategory.quotient_map_eq_iff] at h
    rw [(DG.HomotopyCategory.quotient_map_eq_iff f f').mpr
      ((homotopic_homEquiv_symm_iff _ _).mp h)]
  · intro c
    obtain ⟨φ, hφ⟩ := (DG.HomotopyCategory.quotient S).map_surjective (eP.inv ≫ c ≫ eX.hom)
    refine ⟨(DG.HomotopyCategory.quotient R).map
      (DGModuleCat.ofHom (homEquiv S R P N X φ.hom)) ≫ eH.inv, ?_⟩
    rw [key]
    change eP.hom ≫ (DG.HomotopyCategory.quotient S).map (DGModuleCat.ofHom
      ((homEquiv S R P N X).symm (homEquiv S R P N X φ.hom))) ≫ eX.inv = c
    rw [AddEquiv.symm_apply_apply, DGModuleCat.ofHom_hom, hφ]
    simp

/-- The evaluation map is bijective at any object isomorphic to the regular module. -/
theorem bijective_homotopyEvaluationMap_of_iso {N Y : DG.HomotopyCategory.{u} R}
    (e : Y ≅ (DG.HomotopyCategory.quotient R).obj (DGModuleCat.of R R)) :
    Function.Bijective (homotopyEvaluationMap S R P X (N := N) (Y := Y)) := by
  have h : homotopyEvaluationMap S R P X (N := N) (Y := Y) =
      (fun c => c ≫ ((DG.HomotopyCategory.tensorFunctor (B := R) S X).mapIso e).symm.hom) ∘
        homotopyEvaluationMap S R P X (N := N) ∘
        (fun b => b ≫
          ((DG.HomotopyCategory.tensorFunctor (B := R) R (HOM S P X)).mapIso e).hom) := by
    funext b
    simp only [Function.comp_apply, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv,
      homotopyEvaluationMap_comp, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h]
  exact (bijective_comp_iso_hom _).comp
    ((bijective_homotopyEvaluationMap_regular N).comp (bijective_comp_iso_hom _))

end HomotopyEvaluation

/-! ### The evaluation on derived categories -/

section DerivedEvaluation

open TensorProductOver TensorProductOver.RightAction DGModule DGModule.HOM
  DGModule.HOM.LeftAction

attribute [local instance] tensorFunctorSignCommShift homotopyTensorFunctorSignCommShift
  dgDerivedTensorSignCommShift

variable {S R : Type u} [Ring S] [Ring R] [HasDerivedCategory.{u, u} S]
  [HasDerivedCategory.{u, u} R]
  {P X : Type u} [AddCommGroup P] [DGAddCommGroup P] [Module S P] [Module Rᵐᵒᵖ P]
  [DGBimodule S R P] [AddCommGroup X] [DGAddCommGroup X] [Module S X] [Module Rᵐᵒᵖ X]
  [DGBimodule S R X]

variable (S R P X) in
/-- **The derived evaluation** `P ⊗ᴸ_R (HOM_S(P, X) ⊗ᴸ_R -) ⟶ X ⊗ᴸ_R -`: the composite comparison
followed by the evaluation `P ⊗_R HOM_S(P, X) → X`. -/
def derivedEvaluation :
    dgDerivedTensor.{u} R R (HOM S P X) ⋙ dgDerivedTensor.{u} S R P ⟶
      dgDerivedTensor.{u} S R X :=
  dgDerivedTensorCompComparison (A := S) (B := R) (C := R) P (HOM S P X) ≫
    dgDerivedTensorCoeffMap S R (evaluation S R P X) evaluation_op_smul

instance derivedEvaluation_commShift : NatTrans.CommShift (derivedEvaluation S R P X) ℤ := by
  have := dgDerivedTensorCoeffMap_commShift S R (evaluation S R P X) evaluation_op_smul
  unfold derivedEvaluation
  infer_instance

/-- The derived evaluation on morphisms is the evaluation map on K-projective resolutions. -/
theorem map_comp_derivedEvaluation_app {W Z : DerivedCategory.{u} R}
    (x : W ⟶ (dgDerivedTensor.{u} R R (HOM S P X)).obj Z) :
    (dgDerivedTensor.{u} S R P).map x ≫ (derivedEvaluation S R P X).app Z =
      Qh.map (homotopyEvaluationMap S R P X (((resolutionAdjunction.{u} R).homEquiv W
        ((DG.HomotopyCategory.tensorFunctor (B := R) R (HOM S P X)).obj
          ((DG.HomotopyCategory.subcategoryKProjective R).ι.obj
            ((kProjectiveEquivalence.{u} R).inverse.obj Z)))).symm x)) := by
  rw [Adjunction.homEquiv_counit]
  simp [derivedEvaluation, dgDerivedTensorCompComparison, homotopyDGDerivedTensorCompComparison,
    dgDerivedTensorResolutionStep, dgDerivedTensorCoeffMap, homotopyEvaluationMap,
    homotopyEvaluation, dgDerivedTensor]

/-- **The derived evaluation represents the Hom bimodule at the generator.** For `P`
K-projective over `S` and every `W`, composing with the derived evaluation is a bijection
`Hom_{D(R)}(W, H ⊗ᴸ_R R) → Hom_{D(S)}(P ⊗ᴸ_R W, X ⊗ᴸ_R R)`, `H = HOM_S(P, X)`. -/
theorem bijective_derivedEvaluationMap (hP : IsKProjective.{u} S P) (W : DerivedCategory.{u} R) :
    Function.Bijective (fun x : W ⟶ (dgDerivedTensor.{u} R R (HOM S P X)).obj
        (Q.obj (DGModuleCat.of R R)) =>
      (dgDerivedTensor.{u} S R P).map x ≫
        (derivedEvaluation S R P X).app (Q.obj (DGModuleCat.of R R))) := by
  let V : KProjective R := ⟨(DG.HomotopyCategory.quotient R).obj (DGModuleCat.of R R),
    (DG.HomotopyCategory.quotient_obj_mem_subcategoryKProjective_iff _).mpr
      (isKProjective_self.{u} (A := R))⟩
  let e : (DG.HomotopyCategory.subcategoryKProjective R).ι.obj
      ((kProjectiveEquivalence.{u} R).inverse.obj (Q.obj (DGModuleCat.of R R))) ≅
      (DG.HomotopyCategory.quotient R).obj (DGModuleCat.of R R) :=
    (DG.HomotopyCategory.subcategoryKProjective R).ι.mapIso
      ((kProjectiveEquivalence.{u} R).unitIso.app V).symm
  have hmem := tensorFunctor_obj_mem_subcategoryKProjective (B := S) (C := R) hP
    ((kProjectiveEquivalence.{u} R).inverse.obj W).property
  have h : (fun x : W ⟶ (dgDerivedTensor.{u} R R (HOM S P X)).obj
        (Q.obj (DGModuleCat.of R R)) =>
      (dgDerivedTensor.{u} S R P).map x ≫
        (derivedEvaluation S R P X).app (Q.obj (DGModuleCat.of R R))) =
      Qh.map ∘ homotopyEvaluationMap S R P X ∘ ((resolutionAdjunction.{u} R).homEquiv W
        ((DG.HomotopyCategory.tensorFunctor (B := R) R (HOM S P X)).obj
          ((DG.HomotopyCategory.subcategoryKProjective R).ι.obj
            ((kProjectiveEquivalence.{u} R).inverse.obj (Q.obj (DGModuleCat.of R R)))))).symm :=
    funext map_comp_derivedEvaluation_app
  rw [h]
  exact (ObjectProperty.leftOrthogonal.map_bijective_of_isTriangulated hmem Qh _).comp
    ((bijective_homotopyEvaluationMap_of_iso e).comp (Equiv.bijective _))

theorem bijective_iso_hom_comp {C : Type*} [Category C] {W W' Y : C} (e : W ≅ W') :
    Function.Bijective (fun b : W' ⟶ Y => e.hom ≫ b) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun c => e.inv ≫ c, fun b => by simp, fun c => by simp⟩

/-! ### The Hom bimodule and a right adjoint -/

section RightAdjoint

variable {K₂ : DerivedCategory.{u} R ⥤ DerivedCategory.{u} S}
  {T₂ : DerivedCategory.{u} S ⥤ DerivedCategory.{u} R} (adj : K₂ ⊣ T₂)
  (κ : dgDerivedTensor.{u} S R P ≅ K₂)

variable (X) in
/-- **The comparison** `HOM_S(P, X) ⊗ᴸ_R - ⟶ T₂ (X ⊗ᴸ_R -)` for a right adjoint `T₂` of
`K₂ ≅ P ⊗ᴸ_R -`: the adjoint of the derived evaluation
`K₂ (H ⊗ᴸ_R -) ≅ P ⊗ᴸ_R (H ⊗ᴸ_R -) ⟶ X ⊗ᴸ_R -`. -/
def homBimoduleComparison :
    dgDerivedTensor.{u} R R (HOM S P X) ⟶ dgDerivedTensor.{u} S R X ⋙ T₂ :=
  (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft _ adj.unit ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.whiskerLeft _ κ.inv ≫ derivedEvaluation S R P X) T₂

theorem homBimoduleComparison_app (Z : DerivedCategory.{u} R) :
    (homBimoduleComparison X adj κ).app Z =
      adj.homEquiv _ _ (κ.inv.app _ ≫ (derivedEvaluation S R P X).app Z) := by
  simp [homBimoduleComparison, Adjunction.homEquiv_unit]

instance homBimoduleComparison_commShift [K₂.CommShift ℤ] [T₂.CommShift ℤ] [adj.CommShift ℤ]
    [NatTrans.CommShift κ.hom ℤ] : NatTrans.CommShift (homBimoduleComparison X adj κ) ℤ := by
  unfold homBimoduleComparison
  infer_instance

/-- The comparison is invertible at the regular module, for `P` K-projective over `S`. -/
theorem isIso_homBimoduleComparison_app_regular (hP : IsKProjective.{u} S P) :
    IsIso ((homBimoduleComparison X adj κ).app (Q.obj (DGModuleCat.of R R))) := by
  apply isIso_of_yoneda_map_bijective
  intro W
  have h : (fun x : W ⟶ (dgDerivedTensor.{u} R R (HOM S P X)).obj
        (Q.obj (DGModuleCat.of R R)) =>
      x ≫ (homBimoduleComparison X adj κ).app (Q.obj (DGModuleCat.of R R))) =
      adj.homEquiv _ _ ∘ (fun y => κ.inv.app W ≫ y) ∘
        (fun x : W ⟶ (dgDerivedTensor.{u} R R (HOM S P X)).obj
            (Q.obj (DGModuleCat.of R R)) =>
          (dgDerivedTensor.{u} S R P).map x ≫
            (derivedEvaluation S R P X).app (Q.obj (DGModuleCat.of R R))) := by
    funext x
    simp only [Function.comp_apply, homBimoduleComparison_app]
    rw [← adj.homEquiv_naturality_left, ← Category.assoc, κ.inv.naturality, Category.assoc]
  rw [h]
  exact (Equiv.bijective _).comp ((bijective_iso_hom_comp (κ.app W).symm).comp
    (bijective_derivedEvaluationMap hP W))

/-- **The Hom bimodule presents the right adjoint**: for `P` K-projective over `S` and a right
adjoint `T₂` of `K₂ ≅ P ⊗ᴸ_R -` (compatibly with the shifts), the comparison
`HOM_S(P, X) ⊗ᴸ_R - ⟶ T₂ (X ⊗ᴸ_R -)` is invertible, provided `T₂ (X ⊗ᴸ_R -)` preserves
coproducts (`hS`). -/
theorem isIso_homBimoduleComparison [K₂.CommShift ℤ] [T₂.CommShift ℤ] [adj.CommShift ℤ]
    [NatTrans.CommShift κ.hom ℤ] [K₂.IsTriangulated] (hP : IsKProjective.{u} S P)
    (hS : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (dgDerivedTensor.{u} S R X ⋙ T₂)) :
    IsIso (homBimoduleComparison X adj κ) := by
  have : T₂.IsTriangulated := adj.isTriangulated_rightAdjoint
  have := dgDerivedTensor_isTriangulated_sign S R X
  have := dgDerivedTensor_isTriangulated_sign R R (HOM S P X)
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (dgDerivedTensor.{u} S R X ⋙ T₂) :=
    hS
  have := preservesColimitsOfShape_discrete_nat.{u} (dgDerivedTensor.{u} R R (HOM S P X))
  have := preservesColimitsOfShape_discrete_nat.{u} (dgDerivedTensor.{u} S R X ⋙ T₂)
  exact isIso_of_compactlyGenerates _ (compactlyGenerates (A := R))
    fun _ => isIso_homBimoduleComparison_app_regular adj κ hP

end RightAdjoint

end DerivedEvaluation

end Categorification.HomBimodule
