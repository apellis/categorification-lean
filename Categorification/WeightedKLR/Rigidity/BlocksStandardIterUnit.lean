/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KBlocksLift
import Categorification.WeightedKLR.Rigidity.GradedBlocksStandardMap

/-!
# The unit of the partial standardization with three blocks, iterated

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
partial standardization functors after Definition 5.4), as used in Lemma 7.19 (K).

The unit `n ↦ 1 ⊗ n` of the partial standardization with three blocks is defined through the
one-step model (`blocksStandardUnit`); the iterated standardization has the iterated unit
`n ↦ 1 ⊗ (1 ⊗ n)` (`blocksIterUnit`). They agree (`blocksIterUnit_eq_blocksStandardUnit`).
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-- Casting the second weight of `1_{μ,σ}` along `σ = σ'` gives `1_{μ,σ'}`. -/
theorem castKLR_oneConcat_right {J k : Type*} [DecidableEq J] [CommRing k]
    {P : J → J → MvPolynomial (Fin 2) k} (μ : Multiset J) {σ σ' : Multiset J} (h : σ = σ') :
    castKLR P (add_eq_add_of_eq rfl h) (oneConcat P μ σ) = oneConcat P μ σ' := by
  subst h; rfl

/-- Casting `1_{μ,σ}` along `σ = σ'` in the induction bimodule gives `1_{μ,σ'}`. -/
theorem castBimod_oneConcatSubBimod {J k : Type*} [DecidableEq J] [CommRing k]
    {P : J → J → MvPolynomial (Fin 2) k} {μ σ σ' : Multiset J} (h : σ = σ') :
    castBimod P rfl h (oneConcatSubBimod : IndBimod P μ σ) = oneConcatSubBimod := by
  subst h; rfl

section Ind

variable {J : Type*} [DecidableEq J] {k : Type*} [CommRing k]
  {P : J → J → MvPolynomial (Fin 2) k} {ν ν' ν'' : Multiset J}
  (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR3 P ν ν' ν'') N]
  [IsScalarTower k (TensorKLR3 P ν ν' ν'') N]

/-- **The iterated identity-shuffle unit is the one-step unit**, in the iterated induction:
`1_{ν,ν'+ν''} ⊗ (1_{ν',ν''} ⊗ n)` is the image of `1_{ν,ν',ν''} ⊗ n`. -/
theorem tmul_oneConcat_indMidUnit (n : N) :
    (BalancedTensor.tmul (oneConcatSubBimod : IndBimod P ν (ν' + ν'')) (indMidUnit N n) :
      IndIter P ν ν' ν'' N) =
      indIterInv (Q := P) (ν := ν) (ν' := ν') (ν'' := ν'') N (ind3Unit n) := by
  rw [ind3Unit, indIterInv_tmul]
  have hu : ((1 : KLRAlgebra k P ν) ⊗ₜ concat P ν' ν'' 1 : TensorKLR P ν (ν' + ν'')) •
      indMidUnit (Q := P) (ν := ν) (ν' := ν') (ν'' := ν'') N n =
        indMidUnit (Q := P) (ν := ν) (ν' := ν') (ν'' := ν'') N n := by
    rw [indMid_tmul_smul_unit, ← Algebra.TensorProduct.one_def, one_smul]
  conv_lhs => rw [← hu, ← BalancedTensor.op_smul_tmul]
  congr 1
  apply Subtype.ext
  rw [coe_op_smul, unop_op]
  change oneConcat P ν (ν' + ν'') * _ = oneConcat3 P ν ν' ν''
  rw [oneConcat_mul_concat, concat_one]
  exact (oneConcat3_eq (Q := P) (ν := ν) (ν' := ν') (ν'' := ν'')).symm

end Ind

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {a m r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (a + (m + r)) → I →₀ ℕ) (θ β γ : Multiset I)
  (hQ : KLRSymm Q)
  {N : Type*} [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebra Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N]

set_option hygiene false in
local notation "N₃" => BlocksOneStepInput Q Λ θ β γ N
set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "Yi" => CutInput Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)

/-- The outer induction of the iterated unit, in the one-step model. -/
theorem blocksShuffleIndEquiv_unit (n : N) :
    blocksShuffleIndEquiv Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod
        (BalancedTensor.tmul oneConcatSubBimod (n : Yi))) =
      indIterEquiv N₃ (BalancedTensor.tmul
        (castBimod S rfl (blocksWeight_eq β γ) oneConcatSubBimod)
        (blocksInputEquiv Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod (n : Yi)))) :=
  rfl

omit [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N] in
/-- The inner affine induction of the unit, in the one-step model. -/
theorem blocksInputEquiv_unit (n : N) :
    blocksInputEquiv Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod (n : Yi)) =
      indMidUnit N₃ (n : N₃) := by
  change BalancedTensor.tmul _ _ = BalancedTensor.tmul _ _
  congr 1
  apply Subtype.ext
  exact stendhalRelabelAdd_oneConcat Q Λ (Fin.natAdd a) (Fin.natAdd_injective (m + r) a)

/-- **The iterated unit is the unit of the partial standardization with three blocks.** -/
theorem blocksIterUnit_eq_blocksStandardUnit (n : N) :
    blocksIterUnit Λ θ β γ hQ n = blocksStandardUnit Q Λ θ β γ N hQ n := by
  apply (blocksStandardOneStepEquiv Q Λ θ β γ N hQ).injective
  rw [blocksStandardUnit, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  have h1 : blocksIterUnit Λ θ β γ hQ n = blocksStandardOfShuffle Q Λ θ β γ N hQ
      (BalancedTensor.tmul oneConcatSubBimod
        (BalancedTensor.tmul oneConcatSubBimod (n : CutInput Q (blocksTailLabels Λ) β γ
          (BlocksInner Q Λ θ β γ N)))) := rfl
  rw [h1, blocksStandardOneStepEquiv_apply]
  congr 1
  rw [blocksShuffleIndEquiv_unit]
  rw [castBimod_oneConcatSubBimod, blocksInputEquiv_unit]
  exact (congrArg (indIterEquiv N₃) (tmul_oneConcat_indMidUnit N₃ (n : N₃))).trans
    ((indIterEquiv N₃).apply_symm_apply (ind3Unit (n : N₃)))

end Categorification.Stendhal
