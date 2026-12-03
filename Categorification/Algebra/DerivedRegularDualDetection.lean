/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedTensorTwist
import Categorification.Algebra.ExtTorDualityConverse

/-!
# Detecting derived vanishing with the dual regular module

Maps into all shifts of the field dual of the right regular module detect a zero object of
the derived category. After a derived adjunction, the same test against the image of that
dual detects vanishing of the left-adjoint image. This is the stratum test for the singleton
spectators in Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19.
-/

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Limits DG DG.DerivedCategory
open scoped DG.DegreeZero DG.DGModule.HOM.LeftAction

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  [DG.HasDerivedCategory.{0, 0} R]

/-- The field dual of the right regular module, in degree zero in the derived category. -/
abbrev regularDualStalk : DG.DerivedCategory.{0, 0} R :=
  Q.obj ((degreeZeroModuleFunctor R).obj (ModuleCat.of R (RightDual k R)))

/-- The dual regular module detects vanishing by maps into every shift. -/
theorem isZero_of_subsingleton_hom_regularDualStalk_shift
    (X : DG.DerivedCategory.{0, 0} R)
    (h : ∀ n : ℤ, Subsingleton (X ⟶ (regularDualStalk (k := k) (R := R))⟦n⟧)) :
    IsZero X := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_isKProjective_iso X
  let Y := dualModule (k := k) (R := R) R
  let eY : regularDualStalk (k := k) (R := R) ≅ Q.obj Y :=
    Q.mapIso (DGModuleCat.isoOfDGModuleEquiv (rightDualDGEquiv (R := R) R))
  refine ((isZero_Q_obj_iff P).2 ?_).of_iso e
  intro j
  let n := -j
  have hHom := (e.homCongr ((shiftFunctor _ n).mapIso eY)).subsingleton_congr.1 (h n)
  have hCoh := (homShiftAddEquivOfIsKProjective hP Y n).subsingleton_congr.1 hHom
  let eCurry := (TensorProductOver.curryEquiv k R (InDegreeZero R) P k).cohomologyAddEquiv n
  have := eCurry.subsingleton_congr.2 hCoh
  have hTensor := subsingleton_cohomology_of_HOM_field (k := k)
    (Y := TensorProductOver R (InDegreeZero R) P) (n := n)
  let eTensor := (regularCoefficientEquiv R (LinearEquiv.refl Rᵐᵒᵖ R) P).cohomologyAddEquiv (-n)
  have hg := eTensor.subsingleton_congr.1 hTensor
  simpa only [n, neg_neg] using hg

variable {A : Type} [Ring A] [DG.HasDerivedCategory.{0, 0} A]

/-- In the singleton-spectator test of Webster v3, §7.3, Lemma 7.19, if the maps from `X`
into the shifts of the right-adjoint image of the dual regular vanish, the left-adjoint image
of `X` vanishes. -/
theorem isZero_leftAdjoint_obj_of_subsingleton_hom_regularDualStalk_shift
    {F : DG.DerivedCategory.{0, 0} A ⥤ DG.DerivedCategory.{0, 0} R}
    {G : DG.DerivedCategory.{0, 0} R ⥤ DG.DerivedCategory.{0, 0} A}
    (adj : F ⊣ G) [G.CommShift ℤ] (X : DG.DerivedCategory.{0, 0} A)
    (h : ∀ n : ℤ, Subsingleton (X ⟶ (G.obj (regularDualStalk (k := k) (R := R)))⟦n⟧)) :
    IsZero (F.obj X) := by
  apply isZero_of_subsingleton_hom_regularDualStalk_shift (k := k)
  intro n
  let Y := regularDualStalk (k := k) (R := R)
  let e := (adj.homEquiv X (Y⟦n⟧)).trans ((Iso.refl X).homCongr ((G.commShiftIso n).app Y))
  exact e.subsingleton_congr.2 (h n)

end Categorification
