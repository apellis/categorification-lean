/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedRegularDualDetection
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Vanishing on singleton tests of the negative trace truncation

In the trace proof of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the tests have
degree zero. Positive-shift vanishing for the trace and its degree-zero comparison
gives positive-shift vanishing for its negative truncation. The other shifts follow
from t-structure orthogonality. For a singleton test obtained from the dual regular
module by the right adjoint, the all-shifts test then kills the corresponding
left-adjoint image of the negative truncation.
-/

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DG

private theorem subsingleton_hom_negativeTruncation_shift
    {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : Triangulated.TStructure D) (H Z : D) [t.IsGE Z 0]
    (hH : ∀ n : ℤ, 0 < n → Subsingleton (H ⟶ Z⟦n⟧))
    (hH0 : ∀ n : ℤ, 1 < n → Subsingleton ((t.truncGE 0).obj H ⟶ Z⟦n⟧))
    (n : ℤ) : Subsingleton ((t.truncLT 0).obj H ⟶ Z⟦n⟧) := by
  refine subsingleton_of_forall_eq 0 fun f => ?_
  by_cases hn : 0 < n
  · let T := (t.triangleLTGE 0).obj H
    let e : (T.obj₃⟦(-1 : ℤ)⟧ ⟶ Z⟦n⟧) ≃ (T.obj₃ ⟶ Z⟦n + 1⟧) :=
      ((shiftEquiv D (-1 : ℤ)).toAdjunction.homEquiv T.obj₃ (Z⟦n⟧)).trans
        ((Iso.refl _).homCongr ((shiftFunctorAdd D n (1 : ℤ)).symm.app Z))
    have h₃ : Subsingleton (T.invRotate.obj₁ ⟶ Z⟦n⟧) :=
      e.subsingleton_congr.2 (hH0 (n + 1) (by omega))
    have h₂ : Subsingleton (T.invRotate.obj₃ ⟶ Z⟦n⟧) := hH n hn
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T.invRotate
      (inv_rot_of_distTriang T (t.triangleLTGE_distinguished 0 H)) f (Subsingleton.elim _ _)
    rw [hg, Subsingleton.elim g 0, comp_zero]
    rfl
  · have hW : t.IsLE ((t.truncLT 0).obj H) (-1) :=
      t.isLE_truncLT_obj H 0 (-1) (by omega)
    have hZ := t.isGE_shift Z 0 n (-n) (by omega)
    exact t.zero_of_isLE_of_isGE f (-1) (-n) (by omega) hW hZ

open scoped DG.DegreeZero

variable {k A B : Type} [Field k] [Ring A] [Ring B] [Algebra k B]
  [DG.HasDerivedCategory.{0, 0} A] [DG.HasDerivedCategory.{0, 0} B]

/-- The two positive-degree singleton tests in the proof of Webster v3, Lemma 7.19,
imply that the negative trace truncation is orthogonal to every shift of every
right-adjoint image in that singleton stratum. The field dual of the regular module
provides the criterion on that stratum. Its image is required to lie in nonnegative
degrees. -/
theorem subsingleton_hom_negativeTruncation_rightAdjoint_shift_of_singletonTests
    (t : Triangulated.TStructure (DG.DerivedCategory.{0, 0} A))
    {F : DG.DerivedCategory.{0, 0} A ⥤ DG.DerivedCategory.{0, 0} B}
    {G : DG.DerivedCategory.{0, 0} B ⥤ DG.DerivedCategory.{0, 0} A}
    (adj : F ⊣ G) [G.CommShift ℤ] (H : DG.DerivedCategory.{0, 0} A)
    [t.IsGE (G.obj (regularDualStalk (k := k) (R := B))) 0]
    (hH : ∀ n : ℤ, 0 < n → Subsingleton (H ⟶ (G.obj (regularDualStalk (k := k) (R := B)))⟦n⟧))
    (hH0 : ∀ n : ℤ, 1 < n → Subsingleton
      ((t.truncGE 0).obj H ⟶ (G.obj (regularDualStalk (k := k) (R := B)))⟦n⟧))
    (Z : DG.DerivedCategory.{0, 0} B) (n : ℤ) :
    Subsingleton ((t.truncLT 0).obj H ⟶ (G.obj Z)⟦n⟧) := by
  let W := (t.truncLT 0).obj H
  have hW : IsZero (F.obj W) :=
    isZero_leftAdjoint_obj_of_subsingleton_hom_regularDualStalk_shift adj W
      (subsingleton_hom_negativeTruncation_shift t H _ hH hH0)
  let e := (adj.homEquiv W (Z⟦n⟧)).trans ((Iso.refl W).homCongr ((G.commShiftIso n).app Z))
  exact e.subsingleton_congr.1 ⟨fun f g => hW.eq_of_src f g⟩

end Categorification
