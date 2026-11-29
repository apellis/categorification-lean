/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedTensorTriangulated
import Categorification.Algebra.DGDerivedTensorQuasiIso

/-!
# The two shift structures on a derived tensor product with an ordinary bimodule

For an ordinary `(A, B)`-bimodule `M`, the derived tensor product `M ⊗ᴸ_B -` carries two
shift structures: the one of `Categorification.derivedTensor_commShift` (from dg-lean's
`DG.ordinaryTensorFunctor_commShift`, for bimodules concentrated in degree `0`) and the
Koszul-sign one `Categorification.dgDerivedTensorSignCommShift` of `InDegreeZero M`, defined for
dg bimodules in arbitrary degrees. The Koszul sign of an element of degree `0` is `1`, so the two
agree (`derivedTensor_commShift_eq_sign`, `derivedRightTensor_commShift_eq_sign`). Hence results
stated with the Koszul-sign structure apply to the coevaluation functors of B. Webster, *Knot
invariants and higher representation theory*, arXiv:1309.3796v3, Definition 7.18
(`Stendhal.CupCap.coevaluationFunctor`, a `derivedRightTensor`).

## Main results

* `Categorification.commShift_ext`: two shift structures with the same isomorphisms are equal.
* `Categorification.ordinaryTensorFunctor_commShift_eq_sign`,
  `Categorification.homotopyTensorFunctor_commShift_eq_sign`: on dg modules and on homotopy
  categories, for dg bimodules concentrated in degree `0`.
* `Categorification.derivedTensor_commShift_eq_sign`,
  `Categorification.derivedRightTensor_commShift_eq_sign`: on derived categories.
-/

open CategoryTheory DG

universe u

noncomputable section

namespace Categorification

theorem commShift_ext {C D : Type*} [Category C] [Category D] {S : Type*} [AddMonoid S]
    [HasShift C S] [HasShift D S] {F : C ⥤ D} (i₁ i₂ : F.CommShift S)
    (h : ∀ a, @Functor.commShiftIso _ _ _ _ F S _ _ _ i₁ a =
      @Functor.commShiftIso _ _ _ _ F S _ _ _ i₂ a) : i₁ = i₂ := by
  cases i₁; cases i₂; congr; funext a; exact h a

section DGLevel

variable (A B M : Type u) [Ring A] [Ring B] [AddCommGroup M] [DGAddCommGroup M] [Module A M]
  [Module Bᵐᵒᵖ M]

open scoped DG.DegreeZero

variable [DGBimodule A B M] [Fact (∀ m : M, m ∈ grading 0)]

/-- **The two shift structures on `M ⊗_B -` agree for a dg bimodule concentrated in degree
`0`.** -/
theorem ordinaryTensorFunctor_commShift_eq_sign :
    DG.ordinaryTensorFunctor_commShift B M A = tensorFunctorSignCommShift B M A := by
  refine commShift_ext _ _ fun n => ?_
  ext X : 3
  exact DGModuleCat.tensor_hom_ext (A := A) (M := M)
    (N := DGModuleCat.of B (Shift n X)) fun m x =>
      (congrArg (fun m' : M =>
        (Shift.mk n (TensorProductOver.tmul B m' (Shift.unmk n (show Shift n X from x))) :
          Shift n (TensorProductOver B M X)))
        (show m = signTwist M n m by
          rw [signTwist_of_mem n (Fact.out (p := ∀ m : M, m ∈ grading 0) m), mul_zero,
            koszulSign_zero, one_smul]) : _)

/-- **The two shift structures on `M ⊗_B -` on homotopy categories agree** for a dg bimodule
concentrated in degree `0`. -/
theorem homotopyTensorFunctor_commShift_eq_sign :
    DG.homotopyTensorFunctor_commShift B M A = homotopyTensorFunctorSignCommShift B M A := by
  unfold DG.homotopyTensorFunctor_commShift homotopyTensorFunctorSignCommShift
  rw [ordinaryTensorFunctor_commShift_eq_sign]

end DGLevel

section Derived

open scoped DG.DegreeZero

variable (A B M : Type u) [Ring A] [Ring B] [AddCommGroup M] [Module A M]
  [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [HasDerivedCategory.{u, u} A] [HasDerivedCategory.{u, u} B]

local instance : Fact (∀ m : InDegreeZero M, m ∈ grading 0) :=
  ⟨fun _ => (InDegreeZero.mem_grading_iff (M := M)).mpr (Or.inl rfl)⟩

/-- **The shift structure `derivedTensor_commShift` of `M ⊗ᴸ_B -` is the Koszul-sign one**
(`dgDerivedTensorSignCommShift` of `InDegreeZero M`), for an ordinary bimodule `M`. -/
theorem derivedTensor_commShift_eq_sign :
    derivedTensor_commShift.{u} A B M = dgDerivedTensorSignCommShift A B (InDegreeZero M) := by
  unfold derivedTensor_commShift dgDerivedTensorSignCommShift
  rw [homotopyTensorFunctor_commShift_eq_sign]
  rfl

variable (C C' N : Type u) [Ring C] [Ring C'] [AddCommGroup N]
    [Module C N] [Module C'ᵐᵒᵖ N] [SMulCommClass C C'ᵐᵒᵖ N]
    [HasDerivedCategory.{u, u} Cᵐᵒᵖ] [HasDerivedCategory.{u, u} C'ᵐᵒᵖ]

/-- **The shift structure `derivedRightTensor_commShift` of `- ⊗ᴸ_C N` is the Koszul-sign one**
of `InDegreeZero (OpBimodule C N)`. -/
theorem derivedRightTensor_commShift_eq_sign :
    derivedRightTensor_commShift.{u} C C' N =
      dgDerivedTensorSignCommShift C'ᵐᵒᵖ Cᵐᵒᵖ (InDegreeZero (OpBimodule C N)) := by
  unfold derivedRightTensor_commShift
  exact derivedTensor_commShift_eq_sign C'ᵐᵒᵖ Cᵐᵒᵖ (OpBimodule C N)

end Derived

end Categorification
