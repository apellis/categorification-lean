/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.UngradedProjK0
import Categorification.TensorProductCategorification.ClassicalTensorTarget

/-!
# `ℚ ⊗_{q = 1} K₀(A) ≅ ℚ ⊗ K₀(A-proj)`

For a finite-dimensional graded algebra `A` over a field, forgetting the grading identifies the
specialization at `q = 1` of the graded projective Grothendieck group with the ungraded one:
`ℚ ⊗_{q = 1} K₀(A) ≅ ℚ ⊗_ℤ ProjK0 k A`, `a ⊗ [P] ↦ a ⊗ [P]` (`forgetGradingClassical`,
`forgetGradingClassical_tmul`). Both sides have bases indexed by the indecomposable graded
projectives up to shift, and forgetting the grading is evaluation at `q = 1` in these bases
(`projK0Basis_repr_forgetGrading`; Khovanov–Lauda I, arXiv:0803.4121v2, §2.5).

The specialization `q ↦ 1` into `ℚ` is `Stendhal.ClassicalTensor.evalOne`, the one used for the
classical modules (`classicalTensor`, `hwClassical`).
-/

universe u v

noncomputable section

namespace Categorification.TensorProductCategorification

open Categorification.Graded Module
open scoped TensorProduct

local notation "LP" => LaurentPolynomial ℤ

attribute [local instance] Stendhal.ClassicalTensor.evalOneAlgebra

/-- `q ↦ 1` into `ℚ` is the cast of `q ↦ 1` into `ℤ`. -/
theorem classicalEvalOne_eq_cast (c : LP) :
    Stendhal.ClassicalTensor.evalOne c = (TensorProductCategorification.evalOne c : ℚ) := by
  induction c using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, Int.cast_add]
  | C_mul_T n a => simp [Stendhal.ClassicalTensor.evalOne, TensorProductCategorification.evalOne]

private theorem algebraMap_classicalEvalOne (c : LP) :
    algebraMap LP ℚ c = Stendhal.ClassicalTensor.evalOne c := rfl

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
  [GradedAlgebra 𝒜] [HasGdim 𝒜] [Module.Finite k A]

/-- **Graded `K₀` at `q = 1` is ungraded projective `K₀`**, over `ℚ`: the isomorphism
`ℚ ⊗_{q = 1} K₀(A) ≅ ℚ ⊗_ℤ ProjK0 k A` matching the bases `[P_b]`. -/
def forgetGradingClassical : ℚ ⊗[LP] K0 𝒜 ≃ₗ[ℚ] ℚ ⊗[ℤ] ProjK0 k A :=
  ((K0.indecBasis 𝒜).baseChange ℚ).repr.trans ((projK0Basis k 𝒜).baseChange ℚ).repr.symm

theorem forgetGradingClassical_repr (y : ℚ ⊗[LP] K0 𝒜) :
    ((projK0Basis k 𝒜).baseChange ℚ).repr (forgetGradingClassical 𝒜 y) =
      ((K0.indecBasis 𝒜).baseChange ℚ).repr y := by
  simp [forgetGradingClassical]

/-- `forgetGradingClassical` sends `a ⊗ x` to `a ⊗ [x]` with the grading forgotten. -/
theorem forgetGradingClassical_tmul (a : ℚ) (x : K0 𝒜) :
    forgetGradingClassical (k := k) 𝒜 (a ⊗ₜ x) = a ⊗ₜ forgetGrading k x := by
  apply ((projK0Basis k 𝒜).baseChange ℚ).repr.injective
  ext b
  rw [forgetGradingClassical_repr, Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
    projK0Basis_repr_forgetGrading, Finsupp.mapRange_apply, Algebra.smul_def,
    algebraMap_classicalEvalOne, classicalEvalOne_eq_cast, zsmul_eq_mul]

end Categorification.TensorProductCategorification
