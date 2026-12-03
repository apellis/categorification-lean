/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CompactModules
import Categorification.Algebra.DerivedTensorDegreeZero
import Categorification.Algebra.DerivedTensorDualAdjunction
import Categorification.Algebra.ExactDerivedTensor
import Categorification.Algebra.TensorRepresentedProjective
import Categorification.WeightedKLR.Rigidity.CupCapTraceSingletonTruncation
import DG.Derived.TStructure

/-!
# Ordinary singleton test modules in the derived trace comparison

For Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the outer standardization is
tensor represented, with a finitely generated projective right module representing it.
The derived image of a module stalk is the stalk of the ordinary outer standardization.
Consequently the singleton test is nonnegative in the standard t-structure. The
positive-shift inputs of the trace argument can be given against this ordinary test
module.
-/

noncomputable section

namespace Categorification.TensorRepresented

open CategoryTheory CategoryTheory.Limits DG DG.DegreeZero DG.DerivedCategory
open scoped DG.DegreeZero

variable {A B : Type} [Ring A] [Ring B]
  [DG.HasDerivedCategory.{0, 0} A] [DG.HasDerivedCategory.{0, 0} B]
  (F : ModuleCat.{0} B ⥤ ModuleCat.{0} A) [F.Additive]

/-- The image of an ordinary module stalk under the derived tensor of a projective
representing bimodule is the ordinary functor's stalk, as used for the outer
standardization in Webster v3, Lemma 7.19. -/
def derivedTensorStalkIso (hF : IsTensorRepresented F)
    [Module.Projective Bᵐᵒᵖ (Bimod F)] (N : ModuleCat.{0} B) :
    (derivedTensor.{0} A B (Bimod F)).obj (moduleObj N) ≅ moduleObj (F.obj N) := by
  let e : TensorProductOver B (InDegreeZero (Bimod F)) (InDegreeZero N) ≃ₗ[A]
      InDegreeZero (F.obj N) := ewEquiv F hF N
  exact (QCompDerivedTensorIso A B (Bimod F)).app ((degreeZeroModuleFunctor B).obj N) ≪≫
    Q.mapIso (DGModuleCat.isoOfDGModuleEquiv (DGModuleEquiv.ofDegreeZero e
      (fun hx hn => TensorProductOver.eq_zero_of_mem_grading_inDegreeZero
        (M := Bimod F) (N := N) hn hx)
      (TensorProductOver.d_inDegreeZero (M := Bimod F) (N := N))
      (fun _ => (InDegreeZero.mem_grading_iff _).2 (Or.inl rfl))
      (InDegreeZero.d_apply (F.obj N))))

variable {k : Type} [Field k] [Algebra k B]
  [CatModule.HasDerivedCategory.{0, 0} (SingleObj A)]
  [CatModule.HasDerivedCategory.{0, 0} (SingleObj B)]

/-- In the singleton test of Webster v3, Lemma 7.19, let the right adjoint be the
derived tensor of the outer standardization. The Eilenberg–Watts identification on
stalks supplies the nonnegative-degree condition; the two positive-shift vanishings
are needed only into the ordinary outer-standardized field dual. -/
theorem subsingleton_hom_negativeTruncation_derivedTensor_shift_of_singletonTests
    (hF : IsTensorRepresented F) (hP : IsFinProj F) (hA : IsNonposGraded A)
    (H : DG.DerivedCategory.{0, 0} A)
    (hH : ∀ n : ℤ, 0 < n →
      Subsingleton (H ⟶ (moduleObj (F.obj (ModuleCat.of B (RightDual k B))))⟦n⟧))
    (hH0 : ∀ n : ℤ, 1 < n →
      Subsingleton (((tStructure hA).truncGE 0).obj H ⟶
        (moduleObj (F.obj (ModuleCat.of B (RightDual k B))))⟦n⟧))
    (Z : DG.DerivedCategory.{0, 0} B) (n : ℤ) :
    Subsingleton (((tStructure hA).truncLT 0).obj H ⟶
      ((derivedTensor.{0} A B (Bimod F)).obj Z)⟦n⟧) := by
  let : Module.Projective Bᵐᵒᵖ (Bimod F) := hP.projective
  let : Module.Finite Bᵐᵒᵖ (Bimod F) := hP.finite
  let N := ModuleCat.of B (RightDual k B)
  let G := derivedTensor.{0} A B (Bimod F)
  let e : G.obj (regularDualStalk (k := k) (R := B)) ≅ moduleObj (F.obj N) :=
    derivedTensorStalkIso F hF N
  have : (tStructure hA).IsGE (moduleObj (F.obj N)) 0 := by
    refine ⟨(tGE_Q_obj_iff ((degreeZeroModuleFunctor A).obj (F.obj N)) 0).2 fun i hi => ?_⟩
    refine subsingleton_cohomology_iff.2 fun x hx _ => ?_
    have hz := (InDegreeZero.mem_grading_iff (F.obj N)).1 hx
    rw [hz.resolve_left hi.ne]
    exact zero_mem _
  have : (tStructure hA).IsGE (G.obj (regularDualStalk (k := k) (R := B))) 0 :=
    (tStructure hA).isGE_of_iso e.symm 0
  exact subsingleton_hom_negativeTruncation_rightAdjoint_shift_of_singletonTests
    (tStructure hA) (derivedTensorDualAdjunction A B (Bimod F)) H
    (fun i hi => ((Iso.refl _).homCongr ((shiftFunctor _ i).mapIso e)).subsingleton_congr.2 (hH i hi))
    (fun i hi => ((Iso.refl _).homCongr ((shiftFunctor _ i).mapIso e)).subsingleton_congr.2 (hH0 i hi))
    Z n

end Categorification.TensorRepresented
