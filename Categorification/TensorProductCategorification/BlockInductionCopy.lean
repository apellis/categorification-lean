/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.BlockAlgebraOpposite
import Categorification.TensorProductCategorification.PowerCornerInduction
import Categorification.WeightedKLR.RedStrands.BlockBlackRes
import Categorification.TensorProductCategorification.StratumPowerEquivalence

/-!
# Adding a black strand to a block

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 5.5 and Corollary 5.27: the map of block algebras `B' → B` adding a black strand of
colour `i` at the right of the block `b_{κ+1}` (`blockBlackRes`, along which Webster's `ₖFᵢ` and
`ₖEᵢ` are induction and restriction) is compatible

* with the anti-involutions `blockAlgebraFlip` of the block algebras (Kang–Kashiwara,
  arXiv:1102.4677v4, §6): `blockAlgebraFlip_blockBlackRes`;
* with the identification `blockAlgebraEquivCopyTensor` of the block algebra with the tensor
  product of the cyclotomic KLR algebras of the copies of `g^{⊕ℓ}`, where it becomes the
  cyclotomic induction `copyInd` in copy `κ`: `blockAlgebraEquivCopyTensor_blockBlackRes`.

These are the inputs for comparing Webster's `ₖFᵢ` with the functor `ⱼEᵢ` of the categorical
`g^{⊕ℓ}`-action on the strata (Losev–Webster, arXiv:1303.1336v3, §3.2, TPC3).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR KLRAlgebra MulOpposite
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (i : I) (κ : Fin ℓ)
  {b b' : Fin (ℓ + 1) → Multiset I} (h0 : leftBlock b' = leftBlock b)
  (hr : ∀ r, r ≠ κ → rightBlock b' r = rightBlock b r)
  (hκ : {i} + rightBlock b' κ = rightBlock b κ)

/-- The cyclotomic flip commutes with a change of weight. -/
theorem CycKLR.flip_castCyc (a : I → Polynomial k) {β δ : Multiset I} (h : β = δ)
    (z : CycKLR k Q a β) :
    CycKLR.flip a δ (CyclotomicAction.castCyc Q a h z) =
      CyclotomicAction.castCyc Q a h (CycKLR.flip a β z) := by
  subst h
  rfl

/-- The factor maps of `blockBlackRes` commute with the cyclotomic flips. -/
theorem flip_blockFactorRes (r : Fin ℓ) (z : CycKLR k Q (redCyc Λ r) (rightBlock b' r)) :
    CycKLR.flip (redCyc Λ r) (rightBlock b r) (blockFactorRes Q Λ i κ hr hκ r z) =
      blockFactorRes Q Λ i κ hr hκ r (CycKLR.flip (redCyc Λ r) (rightBlock b' r) z) := by
  unfold blockFactorRes
  split_ifs with h
  · change CycKLR.flip _ _ (CyclotomicAction.castCyc Q _ _
        (AbsentColour.cyclotomicLast Q i _ _ z)) =
      CyclotomicAction.castCyc Q _ _ (AbsentColour.cyclotomicLast Q i _ _ (CycKLR.flip _ _ z))
    rw [CycKLR.flip_castCyc, CycKLR.flip_cyclotomicLast]
  · exact CycKLR.flip_castCyc Q _ _ z

/-- The KLR flip commutes with a change of weight. -/
theorem flipH_castKLR {μ μ' : Multiset I} (h : μ = μ') (r : KLRAlgebra k Q μ) :
    KLRAlgebra.flipH k Q μ' (castKLR Q h r) =
      op (castKLR Q h (KLRAlgebra.flipH k Q μ r).unop) := by
  subst h
  rfl

/-- `blockAlgebraFlip` on pure tensors. -/
theorem blockAlgebraFlip_tmul_tprod {c : Fin (ℓ + 1) → Multiset I}
    (r : KLRAlgebra k Q (leftBlock c))
    (z : ∀ j, CycKLR k Q (redCyc Λ j) (rightBlock c j)) :
    blockAlgebraFlip Q Λ c (r ⊗ₜ PiTensorProduct.tprod k z) =
      op ((KLRAlgebra.flipH k Q (leftBlock c) r).unop ⊗ₜ
        PiTensorProduct.tprod k fun j => CycKLR.flip (redCyc Λ j) (rightBlock c j) (z j)) := by
  simp only [blockAlgebraFlip, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, PiTensorProduct.opAlgEquivOfAnti_tprod,
    Algebra.TensorProduct.opAlgEquiv_tmul]
  rfl

/-- **Adding a black strand commutes with the anti-involutions of the block algebras.** -/
theorem blockAlgebraFlip_blockBlackRes (x : BlockAlgebra k Q Λ b') :
    blockAlgebraFlip Q Λ b (blockBlackRes Q Λ i κ h0 hr hκ x) =
      op (blockBlackRes Q Λ i κ h0 hr hκ (blockAlgebraFlip Q Λ b' x).unop) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, unop_add, map_add, op_add]
  | tmul r t =>
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c z =>
      rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul, unop_smul, map_smul, op_smul,
        blockAlgebraFlip_tmul_tprod]
      congr 1
      simp only [blockBlackRes, NonUnitalAlgHom.tensorMap_tmul,
        PiTensorProduct.nonUnitalMap_tprod, blockAlgebraFlip_tmul_tprod, unop_op]
      congr 1
      congr 1
      · exact congrArg unop (flipH_castKLR Q h0 r)
      · congr 1
        funext j
        exact flip_blockFactorRes Q Λ i κ hr hκ j (z j)
    | add t t' ht ht' =>
      rw [TensorProduct.tmul_add, map_add, map_add, ht, ht', map_add, unop_add, map_add, op_add]

/-- `klrZeroEquiv` is unchanged by a change of the empty weight. -/
theorem klrZeroEquiv_castKLR (hQ : KLRSymm Q) {μ μ' : Multiset I} (h : μ = μ') (hμ : μ = 0)
    (hμ' : μ' = 0) (r : KLRAlgebra k Q μ) :
    klrZeroEquiv hQ hμ' (castKLR Q h r) = klrZeroEquiv hQ hμ r := by
  subst h
  rfl

/-- The factor maps of `blockBlackRes` are those of the cyclotomic induction `copyInd`. -/
theorem blockFactorRes_eq_copyFactor (r : Fin ℓ) :
    blockFactorRes Q Λ i κ hr hκ r =
      copyFactor (k := k) (Q := Q) (fun r i => Λ r i) (rightBlock b') (rightBlock b) κ i hκ hr
        r := by
  unfold blockFactorRes copyFactor
  split_ifs with h
  · subst h
    rfl
  · rfl

/-- **Adding a black strand to a block is cyclotomic induction in the copy of the block**:
under `blockAlgebraEquivCopyTensor`, `blockBlackRes` is `copyInd` in copy `κ`. -/
theorem blockAlgebraEquivCopyTensor_blockBlackRes (hQ : KLRSymm Q) (hb0 : b 0 = 0)
    (hb0' : b' 0 = 0) (x : BlockAlgebra k Q Λ b') :
    blockAlgebraEquivCopyTensor hQ b hb0 (blockBlackRes Q Λ i κ h0 hr hκ x) =
      copyInd (k := k) (Q := Q) (fun r i => Λ r i) (rightBlock b') (rightBlock b) κ i hκ hr
        (blockAlgebraEquivCopyTensor hQ b' hb0' x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul r t =>
    simp only [blockBlackRes, NonUnitalAlgHom.tensorMap_tmul, blockAlgebraEquivCopyTensor,
      AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lid_tmul, map_smul]
    refine congrArg₂ (· • ·) (klrZeroEquiv_castKLR Q hQ h0 hb0' hb0 r) ?_
    change PiTensorProduct.nonUnitalMap (blockFactorRes Q Λ i κ hr hκ) t =
      PiTensorProduct.nonUnitalMap (copyFactor (k := k) (Q := Q) (fun r i => Λ r i)
        (rightBlock b') (rightBlock b) κ i hκ hr) t
    rw [show blockFactorRes Q Λ i κ hr hκ = _ from
      funext (blockFactorRes_eq_copyFactor Q Λ i κ hr hκ)]

end Categorification.TensorProductCategorification
