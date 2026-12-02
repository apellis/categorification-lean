/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.RightDualDoubleDual
import Categorification.Algebra.ExtTorDualityModule
import Mathlib.Algebra.Algebra.Opposite

/-!
# The field dual of a right-module dual

For a finitely generated projective right `D`-module `P` with a commuting left `C`-action,
the field dual of `Hom_{Dᵐᵒᵖ}(P, D)` is `P ⊗_D Hom_k(D, k)` as a left `C`-module.
This identifies the Ext coefficient for the trace half of Webster, arXiv:1309.3796v3,
§7.3, Lemma 7.19.
-/

noncomputable section

namespace Categorification.RightDualModule

open DG MulOpposite

variable {k D C P : Type} [Field k] [Ring D] [Algebra k D] [Ring C]
  [AddCommGroup P] [Module Dᵐᵒᵖ P]

/-- The field action on the right-module dual is restricted from its left `D`-action. -/
scoped instance moduleScalars : Module k (RightDualModule D P) :=
  Module.compHom _ (algebraMap k D)

variable [Module C P] [SMulCommClass C Dᵐᵒᵖ P]

scoped instance smulCommClassScalars : SMulCommClass k Cᵐᵒᵖ (RightDualModule D P) where
  smul_comm c a φ := smul_comm (algebraMap k D c) a φ

variable (k D P)

/-- Evaluation at `1` identifies `D`-linear maps to the dual of the right regular module
with field-linear functionals. -/
private def evalOne :
    (RightDualModule D P →ₗ[D] RightDual k D) ≃+ RightDual k (RightDualModule D P) where
  toFun f := show Module.Dual k (RightDualModule D P) from
    { toFun := fun φ => (f φ).toDual 1
      map_add' := fun φ ψ => by rw [map_add]; rfl
      map_smul' := fun c φ => by
        change (f (algebraMap k D c • φ)).toDual 1 = c • (f φ).toDual 1
        rw [map_smul, rightDual_smul_apply]
        change (f φ).toDual (1 * algebraMap k D c) = c • (f φ).toDual 1
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul] }
  invFun f :=
    { toFun := fun φ => show Module.Dual k D from
        { toFun := fun d => f.toDual (d • φ)
          map_add' := fun d e => by rw [add_smul, map_add]
          map_smul' := fun c d => by
            rw [Algebra.smul_def, mul_smul]
            exact map_smul f.toDual c (d • φ) }
      map_add' := fun φ ψ => LinearMap.ext fun d => by
        change f.toDual (d • (φ + ψ)) = f.toDual (d • φ) + f.toDual (d • ψ)
        rw [smul_add, map_add]
      map_smul' := fun b φ => LinearMap.ext fun d => by
        change f.toDual (d • b • φ) = f.toDual ((d * b) • φ)
        rw [mul_smul] }
  left_inv f := LinearMap.ext fun φ => LinearMap.ext fun d => by
    change (f (d • φ)).toDual 1 = (f φ).toDual d
    rw [map_smul, rightDual_smul_apply]
    change (f φ).toDual (1 * d) = (f φ).toDual d
    rw [one_mul]
  right_inv f := LinearMap.ext fun φ => by
    change f.toDual (1 • φ) = f.toDual φ
    rw [one_smul]
  map_add' _ _ := rfl

variable [Module.Projective Dᵐᵒᵖ P] [Module.Finite Dᵐᵒᵖ P] (C)

/-- For the Ext coefficient in Webster v3, §7.3, Lemma 7.19, the field dual of `P^∨` is obtained
by inducing the field dual of the right regular `D`-module along `P`. -/
def tensorRightDualEquiv :
    TensorProductOver D P (RightDual k D) ≃ₗ[C] RightDual k (RightDualModule D P) where
  __ := (tensorHomDualEquiv D P (RightDual k D)).trans (evalOne k D P)
  map_smul' c t := LinearMap.ext fun φ => by
    change (tensorHomDualEquiv D P (RightDual k D) (c • t) φ).toDual 1 =
      (tensorHomDualEquiv D P (RightDual k D) t (op c • φ)).toDual 1
    rw [tensorHomDualEquiv_smul]

@[simp]
theorem tensorRightDualEquiv_tmul (p : P) (f : RightDual k D) (φ : RightDualModule D P) :
    (tensorRightDualEquiv k D C P (TensorProductOver.tmul D p f)).toDual φ =
      f.toDual (unop (φ p)) := by
  change (tensorHomDualEquiv D P (RightDual k D) (TensorProductOver.tmul D p f) φ).toDual 1 = _
  rw [tensorHomDualEquiv_tmul, rightDual_smul_apply]
  change f.toDual (1 * unop (φ p)) = _
  rw [one_mul]

end Categorification.RightDualModule
