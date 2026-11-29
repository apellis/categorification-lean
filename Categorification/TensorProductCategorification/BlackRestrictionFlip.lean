/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.BlackInductionFlip
import Categorification.TensorProductCategorification.WebsterStandardizationE
import Categorification.WeightedKLR.RedStrands.EiFiltrationStatement

/-!
# Restriction on right modules against restriction on left modules

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and
Proposition 5.5. Webster's categorical action on `T^λ`-modules restricts right modules along
`appendBlackOp` (`blackEOfEq`), and the `E`-part of Proposition 5.5 restricts left modules
along `appendBlack` (`BlackRes`, `eiTop`). The horizontal reflection `tensorFlipRingEquiv`
identifies the two:

* `blackEOfEqFlipIso`: `Eᵢ` of a left module viewed as a right module is the restriction of the
  left module along `appendBlack`, viewed as a right module;
* `blackModFBlockFlipIso`: the same blockwise, in a weight space of Webster's action;
* `eiTopFlipIso`, `eiLayerFlipIso`: `eiTop` and `eiLayer` with `C = k`, as right modules, are
  the flipped restriction along `appendBlack` and the flipped standardizations.

These are inputs for the clause TPC3 of Losev–Webster, arXiv:1303.1336v3, §3.2, for Webster's
tensor product categorification.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

universe u₁

open CategoryTheory Stendhal StendhalAlgebra KLR MulOpposite InductionAlong
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (i : I)

/-- `appendBlackOpOfEq` against `appendBlack` through the inverse of `tensorFlipRingEquiv`. -/
theorem tensorFlipRingEquiv_symm_appendBlackOpOfEq (ν : Multiset I)
    (s : (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ) :
    (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ({i} + ν)).symm
        (appendBlackOpOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = {i} + ν) s) =
      appendBlackNU (Q := Q) (Λ := Λ) i ν ((tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν).symm s) := by
  rw [RingEquiv.symm_apply_eq, ← appendBlackOpOfEq_tensorFlipRingEquiv, RingEquiv.apply_symm_apply]

/-- **`Eᵢ` of a flipped left module is the flipped restriction along `appendBlack`**: for a left
`T^λ_{i+ν}`-module `V`, `Eᵢ` (`blackEOfEq`, restriction of right modules along `appendBlackOp`)
of `V` viewed as a right module is `BlackRes V` viewed as a right module. -/
def blackEOfEqFlipIso (ν : Multiset I) (V : Type) [AddCommGroup V] [Module k V]
    [Module (TensorProductAlgebra k Q Λ ({i} + ν)) V]
    [IsScalarTower k (TensorProductAlgebra k Q Λ ({i} + ν)) V] :
    (blackEOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = {i} + ν)).obj
        (flipModule Q Λ ({i} + ν) (ModuleCat.of _ V)) ≅
      flipModule Q Λ ν (ModuleCat.of _ (BlackRes (Q := Q) (Λ := Λ) i ν V)) :=
  LinearEquiv.toModuleIso
    (X₁ := (blackEOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = {i} + ν)).obj
        (flipModule Q Λ ({i} + ν) (ModuleCat.of _ V)))
    (X₂ := flipModule Q Λ ν (ModuleCat.of _ (BlackRes (Q := Q) (Λ := Λ) i ν V)))
    { toFun := fun m => (⟨m.val, by
          have h := m.prop
          change (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ({i} + ν)).symm
            (appendBlackOpOfEq Q Λ i rfl 1) • m.val = m.val at h
          rw [tensorFlipRingEquiv_symm_appendBlackOpOfEq, map_one] at h
          exact h⟩ : BlackRes (Q := Q) (Λ := Λ) i ν V)
      invFun := fun v => Res.mk (show flipModule Q Λ ({i} + ν) (ModuleCat.of _ V) from
          (v : BlackRes (Q := Q) (Λ := Λ) i ν V).1) (by
          change (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ({i} + ν)).symm
            (appendBlackOpOfEq Q Λ i rfl 1) • (v : BlackRes (Q := Q) (Λ := Λ) i ν V).1 = _
          rw [tensorFlipRingEquiv_symm_appendBlackOpOfEq, map_one]
          exact (v : BlackRes (Q := Q) (Λ := Λ) i ν V).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun s m => Subtype.ext (by
        change (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ({i} + ν)).symm
            (appendBlackOpOfEq Q Λ i rfl s) • m.val =
          appendBlackNU (Q := Q) (Λ := Λ) i ν ((tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν).symm s) •
            m.val
        rw [tensorFlipRingEquiv_symm_appendBlackOpOfEq])
      left_inv := fun _ => Res.ext rfl
      right_inv := fun _ => rfl }

section Weight

open KLR.CyclotomicAction QuantumGroup

variable {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ₀ : X) {x : X}

/-- **`Eᵢ` at a block** (Webster, arXiv:1309.3796v3, §4.6): for an object `Z` of a weight space
whose block at the successor `blockSucc β` of a block `β` is the flip of a left module `V`, the
block of `Eᵢ Z` at `β` is the flip of `BlackRes V`. -/
def blackModFBlockFlipIso (β : WeightBlocks RD Λ₀ x)
    (Z : blackModWeightSpace Q Λ RD Λ₀ (x + RD.iX i)) (V : Type) [AddCommGroup V] [Module k V]
    [Module (TensorProductAlgebra k Q Λ (({i} : Multiset I) + β.1)) V]
    [IsScalarTower k (TensorProductAlgebra k Q Λ (({i} : Multiset I) + β.1)) V]
    (e : Z (blockSucc RD Λ₀ i (rfl : x + RD.iX i = _) β) ≅
      flipModule Q Λ (({i} : Multiset I) + β.1) (ModuleCat.of _ V)) :
    (blackModF Q Λ RD Λ₀ i (rfl : x + RD.iX i = _)).obj.obj Z β ≅
      flipModule Q Λ β.1 (ModuleCat.of _ (BlackRes (Q := Q) (Λ := Λ) i β.1 V)) :=
  (blackEOfEq Q Λ i (rfl : ({i} : Multiset I) + β.1 = {i} + β.1)).mapIso e ≪≫
    blackEOfEqFlipIso Q Λ i β.1 V

end Weight

/-- **`eiTop` with `C = k` as a right module** is the flipped restriction of the left
standardization along `appendBlack`. -/
def eiTopFlipIso {b : Fin (ℓ + 1) → Multiset I} (ν₀ : Multiset I)
    (hb : blockPrefix b (ℓ + 1) = ({i} : Multiset I) + ν₀)
    (hα : RootNonViolated (ν := ({i} : Multiset I) + ν₀) (blockRoot b))
    (M : Type) [AddCommGroup M] [Module k M] [Module (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    [IsScalarTower k (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    (ρ : k →ₐ[k] Module.End (BlockAlgebra k Q Λ b)ᵐᵒᵖ M) :
    (flipRestrict Q Λ ν₀).obj (eiTop Q i Λ b ν₀ hb hα k M ρ) ≅
      flipModule Q Λ ν₀ (ModuleCat.of _
        (BlackRes (Q := Q) (Λ := Λ) i ν₀ (LeftStandardization Q Λ b hb hα M))) :=
  tensorActRestrictIso _ _ (flipTensorRingEquiv_apply Q Λ _) _

/-- **`eiLayer` with `C = k` as a right module** is the flipped standardization
`ₖEᵢ M ⊗_{B'} S^L_{α'}`. -/
def eiLayerFlipIso {b b' : Fin (ℓ + 1) → Multiset I} (ν₀ : Multiset I)
    (κ : Fin ℓ) (h0 : leftBlock b' = leftBlock b)
    (hr : ∀ r, r ≠ κ → rightBlock b' r = rightBlock b r)
    (hκ : {i} + rightBlock b' κ = rightBlock b κ) (hb' : blockPrefix b' (ℓ + 1) = ν₀)
    (hα' : RootNonViolated (ν := ν₀) (blockRoot b'))
    (M : Type) [AddCommGroup M] [Module k M] [Module (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    [IsScalarTower k (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    (ρ : k →ₐ[k] Module.End (BlockAlgebra k Q Λ b)ᵐᵒᵖ M) :
    (flipRestrict Q Λ ν₀).obj (eiLayer Q i Λ ν₀ κ h0 hr hκ hb' hα' k M ρ) ≅
      flipModule Q Λ ν₀ (ModuleCat.of _
        (LeftStandardization Q Λ b' hb' hα' (BlockBlackRes Q Λ i κ h0 hr hκ M))) :=
  tensorActRestrictIso _ _ (flipTensorRingEquiv_apply Q Λ _) _

end Categorification.TensorProductCategorification
