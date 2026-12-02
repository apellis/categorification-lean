/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeyMap
import Categorification.KLR.ResProjGraded

/-!
# The two induction factors of the top Mackey bimodule

For the trace half of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the first top block
in the Mackey filtration is further restricted at the start of the window. The top
bimodule of Khovanov–Lauda I, arXiv:0803.4121v2, Proposition 2.18, is the exterior
product of the induction bimodules of its two top blocks. The formulas on pure tensors
identify both actions. They allow the first block to be restricted independently of
the second block.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open MulOpposite
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' ν'' ν''' : Multiset I}
  (q : MackeyQuad ν ν' ν'' ν''')

/-- The top Mackey bimodule is the external product of the two induction bimodules. -/
def mackeyTopTensorEquiv :
    ExtTensor k (IndBimod Q q.α q.β) (IndBimod Q q.γ q.δ) ≃ₗ[k] MackeyTop Q q := by
  obtain ⟨α, β, γ, δ, rfl, rfl, h₃, h₄⟩ := q
  refine ((Graded.extIdemEquivLeftIdeal (e := oneConcat Q α β) (e' := oneConcat Q γ δ)
    oneConcat_idem oneConcat_idem).trans (LinearEquiv.ofEq _ _ ?_)).restrictScalars k
  simp only [quadTop_one, castAlg_rfl]

theorem mackeyTopTensorEquiv_tmul (x : IndBimod Q q.α q.β) (y : IndBimod Q q.γ q.δ) :
    (mackeyTopTensorEquiv q (ExtTensor.tmul x y) : TensorKLR Q ν ν') =
      castAlg Q q.h₁ x.val ⊗ₜ castAlg Q q.h₂ y.val := by
  obtain ⟨α, β, γ, δ, rfl, rfl, h₃, h₄⟩ := q
  change Graded.extIdemIncl _ _ (ExtTensor.tmul x y) = _
  simp only [Graded.extIdemIncl_tmul, castAlg_rfl]

theorem mackeyTopTensorEquiv_smul_tmul (a : KLRAlgebra k Q (q.α + q.β))
    (b : KLRAlgebra k Q (q.γ + q.δ)) (x : IndBimod Q q.α q.β) (y : IndBimod Q q.γ q.δ) :
    mackeyTopTensorEquiv q (ExtTensor.tmul (a • x) (b • y)) =
      ((castAlg Q q.h₁ a) ⊗ₜ (castAlg Q q.h₂ b) : TensorKLR Q ν ν') •
        mackeyTopTensorEquiv q (ExtTensor.tmul x y) := by
  apply Subtype.ext
  simp only [Submodule.coe_smul, mackeyTopTensorEquiv_tmul, smul_eq_mul, map_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem mackeyTopTensorEquiv_op_smul_tmul (a : TensorKLR Q q.α q.β)
    (b : TensorKLR Q q.γ q.δ) (x : IndBimod Q q.α q.β) (y : IndBimod Q q.γ q.δ) :
    mackeyTopTensorEquiv q (ExtTensor.tmul (op a • x) (op b • y)) =
      op (a ⊗ₜ b : QuadAlg Q q) • mackeyTopTensorEquiv q (ExtTensor.tmul x y) := by
  apply Subtype.ext
  simp only [coe_op_smul_top, unop_op, mackeyTopTensorEquiv_tmul, coe_op_smul, map_mul,
    quadTop, TensorProduct.map_tmul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

end Categorification.KLR.KLRAlgebra
