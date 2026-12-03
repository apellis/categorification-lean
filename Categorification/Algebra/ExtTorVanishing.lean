/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.ExtTorDualityConverse
import DG.Derived.ComparisonRing
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-!
# Ext and Tor vanishing for ordinary modules

The comparison between dg modules over a ring and cochain complexes of ordinary modules identifies
degree-`n` derived maps to the field dual with Mathlib's `Ext` group. Thus this Ext group
vanishes if and only if the degree-`-n` homology of the derived tensor vanishes. This is the
comparison used for Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19 (trace half).
-/

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Limits DG DG.DegreeZero DG.DerivedCategory

universe w

variable {R : Type} [Ring R]

private def complexDegreeZeroIso (X : ModuleCat.{0} R) :
    (complexFunctor R).obj ((degreeZeroModuleFunctor R).obj X) ≅
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj X := by
  let K := (complexFunctor R).obj ((degreeZeroModuleFunctor R).obj X)
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (K.X i) := by
    have : Subsingleton (K.X i) := ⟨fun x y => by
      let x' : gradingSubmodule R (InDegreeZero X) i := x
      let y' : gradingSubmodule R (InDegreeZero X) i := y
      have hx := ((InDegreeZero.mem_grading_iff X).mp x'.2).resolve_left hi
      have hy := ((InDegreeZero.mem_grading_iff X).mp y'.2).resolve_left hi
      exact Subtype.ext (hx.trans hy.symm)⟩
    exact ModuleCat.isZero_of_subsingleton _
  let p : K.X 0 ⟶ X := ModuleCat.ofHom (Submodule.subtype _)
  let f := HomologicalComplex.mkHomToSingle (K := K) (j := 0) p
    (fun i hi => (hz i (by simp at hi; omega)).eq_of_src _ _)
  have : ∀ i, IsIso (f.f i) := fun i => by
    by_cases hi : i = 0
    · subst i
      rw [show f.f 0 = _ from HomologicalComplex.mkHomToSingle_f _ _]
      have : IsIso p :=
        (LinearEquiv.ofBijective (Submodule.subtype _) ⟨Subtype.val_injective, fun x =>
          ⟨⟨x, (InDegreeZero.mem_grading_iff X).2 (Or.inl rfl)⟩, rfl⟩⟩).toModuleIso.isIso_hom
      exact IsIso.comp_isIso' this inferInstance
    · exact ⟨0, (hz i hi).eq_of_src _ _,
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _⟩
  have := HomologicalComplex.Hom.isIso_of_components f
  exact asIso f

variable [DG.HasDerivedCategory.{0, 0} R]

/-- The DG comparison sends an ordinary module stalk to the ordinary derived stalk. -/
def derivedComparisonDegreeZeroIso
    [_root_.HasDerivedCategory.{w} (ModuleCat.{0} R)] (X : ModuleCat.{0} R) :
    (derivedComparison R).obj (Q.obj ((degreeZeroModuleFunctor R).obj X)) ≅
      (_root_.DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj X :=
  (QCompDerivedComparisonIso R).app _ ≪≫
    _root_.DerivedCategory.Q.mapIso (complexDegreeZeroIso X) ≪≫
    (((SingleFunctors.evaluation _ _ 0).mapIso
      (_root_.DerivedCategory.singleFunctorsPostcompQIso (ModuleCat.{0} R))).app X).symm

/-- DG derived maps between ordinary module stalks compute ordinary Ext. -/
def extDegreeZeroHomEquiv (X Y : ModuleCat.{0} R) (n : ℕ) :
    ((Q.obj ((degreeZeroModuleFunctor R).obj X)) ⟶
      (Q.obj ((degreeZeroModuleFunctor R).obj Y))⟦(n : ℤ)⟧) ≃ Abelian.Ext.{0} X Y n := by
  let := _root_.HasDerivedCategory.standard (ModuleCat.{0} R)
  let Z := Q.obj ((degreeZeroModuleFunctor R).obj Y)
  let eY := ((derivedComparison R).commShiftIso (n : ℤ)).app Z ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso (derivedComparisonDegreeZeroIso Y)
  exact ((derivedComparisonEquivalence R).fullyFaithfulFunctor.homEquiv.trans
    ((derivedComparisonDegreeZeroIso X).homCongr eY)).trans Abelian.Ext.homEquiv.symm

/-- Given ordinary stalk identifications for the nonnegative trace truncation and
the singleton coefficient, positive Ext vanishing gives the positive-shift
orthogonality used in Webster v3, Lemma 7.19. -/
theorem subsingleton_hom_traceNonnegative_shift_of_ext
    {H Z : DG.DerivedCategory.{0, 0} R} (X Y : ModuleCat.{0} R)
    (eH : H ≅ Q.obj ((degreeZeroModuleFunctor R).obj X))
    (eZ : Z ≅ Q.obj ((degreeZeroModuleFunctor R).obj Y))
    (h : ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext.{0} X Y n))
    (i : ℤ) (hi : 0 < i) : Subsingleton (H ⟶ Z⟦i⟧) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
  exact ((eH.homCongr ((shiftFunctor _ (n : ℤ)).mapIso eZ)).trans
    (extDegreeZeroHomEquiv X Y n)).subsingleton_congr.2 (h n (by exact_mod_cast hi))

variable [DG.HasDerivedCategory.{0, 0} ℤ]

variable {k : Type} [Field k] (L : Type) [AddCommGroup L] [Module k L]
  [Module Rᵐᵒᵖ L] [SMulCommClass k Rᵐᵒᵖ L]

/-- **Ext–Tor vanishing for ordinary modules** (Webster v3, §7.3, Lemma 7.19):
`Torₙ(L, X)` vanishes exactly when `Ext^n_R(X, Hom_k(L, k))` vanishes. -/
theorem isZero_derivedTensorHomology_iff_subsingleton_ext_rightDual
    (X : ModuleCat.{0} R) (n : ℕ) :
    IsZero ((homologyFunctor ℤ (-(n : ℤ))).obj ((derivedTensor.{0} ℤ R
      (ModuleCat.of Rᵐᵒᵖ L)).obj (Q.obj ((degreeZeroModuleFunctor R).obj X)))) ↔
      Subsingleton (Abelian.Ext.{0} X (ModuleCat.of R (RightDual k L)) n) := by
  rw [← (extDegreeZeroHomEquiv X (ModuleCat.of R (RightDual k L)) n).subsingleton_congr]
  exact ⟨fun h => ⟨fun f g => (hom_rightDual_shift_eq_zero_of_isZero L X n h f).trans
    (hom_rightDual_shift_eq_zero_of_isZero L X n h g).symm⟩,
    isZero_derivedTensorHomology_of_subsingleton_hom_rightDual_shift L X n⟩

end Categorification
