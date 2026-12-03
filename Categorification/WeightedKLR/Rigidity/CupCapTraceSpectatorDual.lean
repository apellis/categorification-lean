/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.ExtTorDualityModule
import Categorification.Algebra.ExternalTensor
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KSpectator
import Mathlib.LinearAlgebra.Contraction

/-!
# The field dual of the three-block trace input

In the trace proof of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the regular field dual of the
three-block algebra is the exterior tensor of the regular field duals of the blocks. In the
convention used for `MidSpect`, the two outer duals are tensored first, then the middle dual is
inserted. The comparison is linear over the three-block algebra.
-/

noncomputable section

namespace Categorification

open scoped TensorProduct

section Regular

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

instance rightDualRegular_isScalarTower : IsScalarTower k A (RightDual k A) :=
  ⟨fun c a f => LinearMap.ext fun x => by
    change f.toDual (x * (c • a)) = c • f.toDual (x * a)
    rw [mul_smul_comm, map_smul]⟩

end Regular

section ThreeBlocks

variable {k A B C : Type} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]

local notation "E" => A ⊗[k] (B ⊗[k] C)
local notation "Y" => ExtTensor k (RightDual k A) (RightDual k C)
local notation "M" => MidSpect (k := k) Y (RightDual k B)

private def traceTensorReorder : E ≃ₗ[k] (A ⊗[k] C) ⊗[k] B :=
  TensorProduct.congr (LinearEquiv.refl k A) (TensorProduct.comm k B C) ≪≫ₗ
    (TensorProduct.assoc k A C B).symm

private def rightDualAsFieldDual (V : Type) [AddCommGroup V] [Module k V] :
    RightDual k V ≃ₗ[k] Module.Dual k V := LinearEquiv.refl k (Module.Dual k V)

private def outerRegularFieldDual : Y ≃ₗ[k] Module.Dual k (A ⊗[k] C) :=
  ExtTensor.equivTensor ≪≫ₗ
    TensorProduct.congr (rightDualAsFieldDual A) (rightDualAsFieldDual C) ≪≫ₗ
    TensorProduct.dualDistribEquiv k A C

private def midSpectRegularDualFieldEquiv : M ≃ₗ[k] RightDual k E :=
  (LinearEquiv.refl k (Y ⊗[k] RightDual k B)) ≪≫ₗ
    TensorProduct.congr outerRegularFieldDual (rightDualAsFieldDual B) ≪≫ₗ
    TensorProduct.dualDistribEquiv k (A ⊗[k] C) B ≪≫ₗ
    (traceTensorReorder (k := k) (A := A) (B := B) (C := C)).dualMap ≪≫ₗ
    (rightDualAsFieldDual E).symm

private theorem midSpectRegularDualFieldEquiv_eval
    (f : RightDual k A) (g : RightDual k B) (h : RightDual k C) (a : A) (b : B) (c : C) :
    (midSpectRegularDualFieldEquiv (midSpectTmul (ExtTensor.tmul f h : Y) g)).toDual
      (a ⊗ₜ[k] (b ⊗ₜ[k] c) : E) = g.toDual b * (h.toDual c * f.toDual a) := by
  change g.toDual b *
      TensorProduct.dualDistribEquiv k A C (f.toDual ⊗ₜ[k] h.toDual) (a ⊗ₜ[k] c) = _
  rw [TensorProduct.dualDistribEquiv_tmul_tmul]

attribute [local ext high] TensorProduct.ext in
private theorem midSpectRegularDualFieldEquiv_smul (r : E) (z : M) :
    midSpectRegularDualFieldEquiv (r • z) = r • midSpectRegularDualFieldEquiv z := by
  let F : M ≃ₗ[k] RightDual k E := midSpectRegularDualFieldEquiv
  let Z := (RightDual k A ⊗[k] RightDual k C) ⊗[k] RightDual k B
  let toSpectator : Z →ₗ[k] M := (LinearMap.id : Z →ₗ[k] Z)
  let toFunctional : RightDual k E →ₗ[k] Module.Dual k E :=
    (rightDualAsFieldDual E).toLinearMap
  let left : E →ₗ[k] Z →ₗ[k] Module.Dual k E :=
    ((Algebra.lsmul k k M).toLinearMap.compl₂ toSpectator).compr₂
      (toFunctional.comp F.toLinearMap)
  let right : E →ₗ[k] Z →ₗ[k] Module.Dual k E :=
    ((Algebra.lsmul k k (RightDual k E)).toLinearMap.compl₂
      (F.toLinearMap.comp toSpectator)).compr₂ toFunctional
  have equal : left = right := by
    ext a b c f h g a' b' c'
    change (F ((a ⊗ₜ[k] (b ⊗ₜ[k] c) : E) • midSpectTmul (ExtTensor.tmul f h : Y) g)).toDual
      (a' ⊗ₜ[k] (b' ⊗ₜ[k] c')) =
      ((a ⊗ₜ[k] (b ⊗ₜ[k] c) : E) • F (midSpectTmul (ExtTensor.tmul f h : Y) g)).toDual
        (a' ⊗ₜ[k] (b' ⊗ₜ[k] c'))
    rw [midSpect_tmul_smul, ExtTensor.smul_tmul]
    change (midSpectRegularDualFieldEquiv
      (midSpectTmul (ExtTensor.tmul (a • f) (c • h) : Y) (b • g))).toDual
        (a' ⊗ₜ[k] (b' ⊗ₜ[k] c')) =
      ((a ⊗ₜ[k] (b ⊗ₜ[k] c) : E) • midSpectRegularDualFieldEquiv
        (midSpectTmul (ExtTensor.tmul f h : Y) g)).toDual (a' ⊗ₜ[k] (b' ⊗ₜ[k] c'))
    rw [midSpectRegularDualFieldEquiv_eval, rightDual_smul_apply]
    change _ = (midSpectRegularDualFieldEquiv
      (midSpectTmul (ExtTensor.tmul f h : Y) g)).toDual
        ((a' ⊗ₜ[k] (b' ⊗ₜ[k] c') : E) * (a ⊗ₜ[k] (b ⊗ₜ[k] c)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      midSpectRegularDualFieldEquiv_eval]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun equal r) (show Z from z)

/-- The regular field dual over the three blocks is the outer exterior product tensored
with the middle dual, with the action on `MidSpect` used in the proof of Webster v3, Lemma 7.19. -/
def midSpectRegularDualEquiv : M ≃ₗ[E] RightDual k E where
  __ := midSpectRegularDualFieldEquiv
  map_smul' := midSpectRegularDualFieldEquiv_smul

/-- The comparison sends a tensor of three functionals to their product on pure tensors. -/
@[simp] theorem midSpectRegularDualEquiv_eval
    (f : RightDual k A) (g : RightDual k B) (h : RightDual k C) (a : A) (b : B) (c : C) :
    (midSpectRegularDualEquiv (midSpectTmul (ExtTensor.tmul f h : Y) g)).toDual
      (a ⊗ₜ[k] (b ⊗ₜ[k] c) : E) = g.toDual b * (h.toDual c * f.toDual a) :=
  midSpectRegularDualFieldEquiv_eval f g h a b c

end ThreeBlocks

end Categorification
