/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicFlip
import Categorification.TensorProductCategorification.WebsterStratumExact
import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The block algebra is isomorphic to its opposite

Webster, arXiv:1309.3796v3, proof of Corollary 5.27; Kang–Kashiwara, arXiv:1102.4677v4, §6.
The strata of `T^λ` are modules over the corner `E_ξ`, which is the *opposite* block algebra
`Bᵐᵒᵖ` (Proposition 5.26, `stratumCornerBlockEquiv`); that is, right modules over
`B = R(b_0) ⊗ R^{λ_1}(b_1) ⊗ ⋯ ⊗ R^{λ_ℓ}(b_ℓ)`. The cyclotomic action acts on left modules.
The horizontal flips of the KLR algebra (`KLRAlgebra.flipH`) and of the cyclotomic quotients
(`CycKLR.flipEquiv`) assemble into an isomorphism `B ≃ₐ[k] Bᵐᵒᵖ` (`blockAlgebraFlip`), so
left and right `B`-modules are equivalent, and the strata are equivalent to left `B`-modules
(`stratumCornerModuleEquivalence`).

## Main definitions

* `PiTensorProduct.opAlgEquivOfAnti`: a family of isomorphisms `A_i ≃ₐ A_iᵐᵒᵖ` gives
  `⨂ A_i ≃ₐ (⨂ A_i)ᵐᵒᵖ`.
* `Stendhal.StendhalAlgebra.blockAlgebraFlip : B ≃ₐ[k] Bᵐᵒᵖ`.
* `TensorProductCategorification.stratumCornerModuleEquivalence`: `E_ξ`-modules are equivalent
  to `B`-modules.
-/

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace PiTensorProduct

variable {ι R : Type*} [CommSemiring R] {A : ι → Type*} [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)]

/-- The tensor product of anti-multiplicative linear maps. -/
def antiMap (g : ∀ i, A i →ₗ[R] A i) : (⨂[R] i, A i) →ₗ[R] ⨂[R] i, A i := map g

theorem antiMap_mul (g : ∀ i, A i →ₗ[R] A i) (hg : ∀ i (a b : A i), g i (a * b) = g i b * g i a)
    (x y : ⨂[R] i, A i) : antiMap g (x * y) = antiMap g y * antiMap g x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s f' =>
      rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm, mul_comm r s,
        tprod_mul_tprod]
      simp only [antiMap, map_tprod, tprod_mul_tprod]
      congr 2
      funext i
      exact hg i (f i) (f' i)
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', add_mul]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', mul_add]

theorem antiMap_one (g : ∀ i, A i →ₗ[R] A i) (hg : ∀ i, g i 1 = 1) :
    antiMap g (1 : ⨂[R] i, A i) = 1 := by
  rw [one_def, antiMap, map_tprod]
  congr 1
  funext i
  exact hg i

/-- The anti-multiplicative map `⨂ A_i → ⨂ A_i` of a family of isomorphisms `A_i ≃ A_iᵐᵒᵖ`,
read through `unop`. -/
abbrev antiOf (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) : (⨂[R] i, A i) →ₗ[R] ⨂[R] i, A i :=
  antiMap fun i => (opLinearEquiv R).symm.toLinearMap ∘ₗ (f i).toLinearMap

/-- The inverse family `a ↦ (f i).symm (op a)`. -/
abbrev antiOfSymm (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) : (⨂[R] i, A i) →ₗ[R] ⨂[R] i, A i :=
  antiMap fun i => (f i).symm.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap

theorem antiOf_mul (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) (x y : ⨂[R] i, A i) :
    antiOf f (x * y) = antiOf f y * antiOf f x :=
  antiMap_mul _ (fun i a b => by simp) x y

theorem antiOf_one (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) : antiOf f (1 : ⨂[R] i, A i) = 1 :=
  antiMap_one _ fun i => by simp

theorem antiOfSymm_mul (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) (x y : ⨂[R] i, A i) :
    antiOfSymm f (x * y) = antiOfSymm f y * antiOfSymm f x := by
  refine antiMap_mul _ (fun i a b => ?_) x y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, coe_opLinearEquiv,
    op_mul]
  exact map_mul (f i).symm (op b) (op a)

theorem antiOfSymm_antiOf (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) (x : ⨂[R] i, A i) :
    antiOfSymm f (antiOf f x) = x := by
  rw [← LinearMap.comp_apply, antiOfSymm, antiOf, antiMap, antiMap, ← map_comp]
  conv_rhs => rw [← LinearMap.id_apply (R := R) x, ← map_id]
  congr 3
  funext i
  ext a
  simp

theorem antiOf_antiOfSymm (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) (x : ⨂[R] i, A i) :
    antiOf f (antiOfSymm f x) = x := by
  rw [← LinearMap.comp_apply, antiOfSymm, antiOf, antiMap, antiMap, ← map_comp]
  conv_rhs => rw [← LinearMap.id_apply (R := R) x, ← map_id]
  congr 3
  funext i
  ext a
  simp

/-- **A family of anti-automorphisms of the factors is an anti-automorphism of the tensor
product**: `⨂ A_i ≃ₐ (⨂ A_i)ᵐᵒᵖ`, `⊗ a_i ↦ op (⊗ unop (f_i a_i))`. -/
def opAlgEquivOfAnti (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) : (⨂[R] i, A i) ≃ₐ[R] (⨂[R] i, A i)ᵐᵒᵖ where
  toFun x := op (antiOf f x)
  invFun z := antiOfSymm f z.unop
  left_inv x := antiOfSymm_antiOf f x
  right_inv z := unop_injective (antiOf_antiOfSymm f z.unop)
  map_mul' x y := by rw [antiOf_mul, op_mul]
  map_add' x y := by rw [map_add, op_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antiOf_one, op_smul, op_one,
      ← Algebra.algebraMap_eq_smul_one]

theorem opAlgEquivOfAnti_tprod (f : ∀ i, A i ≃ₐ[R] (A i)ᵐᵒᵖ) (a : ∀ i, A i) :
    opAlgEquivOfAnti f (tprod R a) = op (tprod R fun i => (f i (a i)).unop) := by
  simp [opAlgEquivOfAnti, antiMap]

end PiTensorProduct

namespace Categorification.Stendhal.StendhalAlgebra

open KLR

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (b : Fin (ℓ + 1) → Multiset I)

/-- **The block algebra is isomorphic to its opposite** (Kang–Kashiwara, arXiv:1102.4677v4,
§6): the horizontal flip of `R(b_0)` tensored with the horizontal flips of the cyclotomic
factors `R^{λ_r}(b_{r+1})`. -/
def blockAlgebraFlip : BlockAlgebra k Q Λ b ≃ₐ[k] (BlockAlgebra k Q Λ b)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (KLRAlgebra.flipH k Q (leftBlock b))
      (PiTensorProduct.opAlgEquivOfAnti fun r =>
        CycKLR.flipEquiv (Q := Q) (redCyc Λ r) (rightBlock b r))).trans
    (Algebra.TensorProduct.opAlgEquiv k k _ _)

end Categorification.Stendhal.StendhalAlgebra

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR CategoryTheory

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} (hQ : KLRSymm Q)
  (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
  (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))))

/-- The ring isomorphism `E_ξ ≅ B` of the corner of the stratum `ξ = blockRoot b` of `T^λ` with
the block algebra: Proposition 5.26 (`E_ξ ≅ Bᵐᵒᵖ`, `stratumCornerBlockEquiv`) followed by the
flip `Bᵐᵒᵖ ≅ B`. -/
def stratumCornerBlockFlip :
    StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he ≃+*
      BlockAlgebra k Q Λ b :=
  (stratumCornerBlockEquiv hQ b hb0 he).trans (blockAlgebraFlip Q Λ b).symm.toRingEquiv

/-- **The strata of `T^λ` are left modules over the block algebra**: modules over the corner
`E_ξ` of the stratum `ξ = blockRoot b` are equivalent to modules over
`B = R^{λ_1}(b_1) ⊗ ⋯ ⊗ R^{λ_ℓ}(b_ℓ)` (Webster, arXiv:1309.3796v3, Proposition 5.26 and the
anti-involution of Kang–Kashiwara, arXiv:1102.4677v4, §6). -/
def stratumCornerModuleEquivalence :
    ModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) ≌
      ModuleCat (BlockAlgebra k Q Λ b) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stratumCornerBlockFlip hQ b hb0 he)).symm

end Categorification.TensorProductCategorification
