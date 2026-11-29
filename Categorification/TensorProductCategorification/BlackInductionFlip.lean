/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.FiFiltrationStatement
import Categorification.WeightedKLR.RedStrands.BlackRouqBlocks
import Categorification.WeightedKLR.RedStrands.BlackModuleCrossTransport
import Categorification.WeightedKLR.RedStrands.BlackModuleEFLeft

/-!
# Induction on right modules against induction on left modules

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and
Proposition 5.5. Webster's categorical action on `T^λ`-modules is written with right modules
(`blackFOfEq`, induction along `appendBlackOp`), and the filtration of Proposition 5.5 with left
modules (`fiTop`, induction along `appendBlack`). The horizontal reflection
`tensorFlipRingEquiv` identifies the two:

* `blackFOfEqFlipIso`: `Fᵢ` of a left module viewed as a right module is the induction of the
  left module along `appendBlack`, viewed as a right module;
* `flipTensorRingEquiv`, `flipRestrict`: modules over `T^λ ⊗ k` as right `T^λ`-modules;
* `fiTopFlipIso`, `fiLayerFlipIso`: `fiTop` and `fiLayer` with `C = k`, as right modules, are
  the flipped induction along `appendBlack` and the flipped standardizations.

These are inputs for the clause TPC3 of Losev–Webster, arXiv:1303.1336v3, §3.2, for Webster's
tensor product categorification.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Stendhal StendhalAlgebra KLR MulOpposite InductionAlong
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)

/-- A left `T^λ_ν`-module viewed as a right module through `tensorFlipRingEquiv`. -/
abbrev flipModule (ν : Multiset I) (V : ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)) :
    ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ :=
  (ModuleCat.restrictScalars (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν).symm.toRingHom).obj V

/-- The action on `flipModule` is the action through `tensorFlipRingEquiv`. -/
theorem flipModule_smul (ν : Multiset I) (V : ModuleCat.{0} (TensorProductAlgebra k Q Λ ν))
    (t : TensorProductAlgebra k Q Λ ν) (v : V) :
    (show flipModule Q Λ ν V from (t • v : V)) =
      tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν t • (show flipModule Q Λ ν V from v) := by
  rw [ModuleCat.restrictScalars.smul_def]
  change t • v = (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν).symm
    (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν t) • v
  rw [RingEquiv.symm_apply_apply]

variable (i : I)

/-- `appendBlackOpOfEq` against `appendBlack` through `tensorFlipRingEquiv`. -/
theorem appendBlackOpOfEq_tensorFlipRingEquiv (ν : Multiset I)
    (t : TensorProductAlgebra k Q Λ ν) :
    appendBlackOpOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = {i} + ν)
        (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν t) =
      tensorFlipRingEquiv (Q := Q) (Λ := Λ) ({i} + ν) (appendBlackNU (Q := Q) (Λ := Λ) i ν t) :=
  appendBlackOp_tensorFlipRingEquiv Q Λ ν i t

/-- **`Fᵢ` of a flipped left module is the flipped induction along `appendBlack`**: for a left
`T^λ_ν`-module `V`, `Fᵢ` (`blackFOfEq`, induction of right modules along `appendBlackOp`) of `V`
viewed as a right module is `Ind V` along `appendBlack` viewed as a right module, by
`z ⊗ v ↦ flip(z) ⊗ v`. -/
def blackFOfEqFlipIso (ν : Multiset I) (V : ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)) :
    (blackFOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = {i} + ν)).obj (flipModule Q Λ ν V) ≅
      flipModule Q Λ ({i} + ν) (ModuleCat.of _ (Ind V (appendBlackNU (Q := Q) (Λ := Λ) i ν))) :=
  let e := Ind.transport (φ := appendBlackNU (Q := Q) (Λ := Λ) i ν)
    (φ' := appendBlackOpOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = {i} + ν))
    (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν) (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ({i} + ν))
    (appendBlackOpOfEq_tensorFlipRingEquiv Q Λ i ν) (N := V) (N' := flipModule Q Λ ν V)
    (AddEquiv.refl _) (flipModule_smul Q Λ ν V)
  LinearEquiv.toModuleIso
    (X₁ := (blackFOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = {i} + ν)).obj (flipModule Q Λ ν V))
    (X₂ := flipModule Q Λ ({i} + ν)
      (ModuleCat.of _ (Ind V (appendBlackNU (Q := Q) (Λ := Λ) i ν))))
    { e.symm with
      map_smul' := fun s x => by
        change e.symm (s • x) = (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ({i} + ν)).symm s •
          e.symm x
        apply e.injective
        rw [AddEquiv.apply_symm_apply]
        refine Eq.trans ?_ (Ind.transport_smul _ _ _ _ _ _ _).symm
        rw [RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }

section TensorAct

variable {A : Type} [Ring A] [Algebra k A] {R : Type} [Ring R] (f : R →+* A)
  (g : R →+* A ⊗[k] k) (hg : ∀ r, g r = f r ⊗ₜ[k] (1 : k))
  {X : Type} [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
  (ρ : k →ₐ[k] Module.End A X)

/-- **A module over `A ⊗ k` restricted along `g : r ↦ f(r) ⊗ 1`** is the `A`-module it was
built from, restricted along `f`: `k` acts on `TensorAct ρ` through scalars. -/
def tensorActRestrictIso :
    (ModuleCat.restrictScalars g).obj (ModuleCat.of (A ⊗[k] k) (TensorAct k A k ρ)) ≅
      (ModuleCat.restrictScalars f).obj (ModuleCat.of A X) :=
  LinearEquiv.toModuleIso
    (X₁ := (ModuleCat.restrictScalars g).obj (ModuleCat.of (A ⊗[k] k) (TensorAct k A k ρ)))
    (X₂ := (ModuleCat.restrictScalars f).obj (ModuleCat.of A X))
    { AddEquiv.refl X with
      map_smul' := fun r x => by
        change (show X from (g r • TensorAct.of (ρ := ρ)
          (show X from x) : TensorAct k A k ρ)) = (f r • (show X from x) : X)
        rw [hg, TensorAct.tmul_smul_of, map_one]
        rfl }

end TensorAct

/-- The ring isomorphism `T^λᵐᵒᵖ ≅ T^λ ⊗ k`, `t ↦ flip(t) ⊗ 1`, along which modules over
`T^λ ⊗ k` become right `T^λ`-modules. -/
def flipTensorRingEquiv (ν : Multiset I) :
    (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ ≃+* TensorProductAlgebra k Q Λ ν ⊗[k] k :=
  (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν).symm.trans
    (Algebra.TensorProduct.rid k k (TensorProductAlgebra k Q Λ ν)).symm.toRingEquiv

theorem flipTensorRingEquiv_apply (ν : Multiset I) (t : (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ) :
    flipTensorRingEquiv Q Λ ν t =
      (tensorFlipRingEquiv (Q := Q) (Λ := Λ) ν).symm t ⊗ₜ[k] (1 : k) := by
  change (Algebra.TensorProduct.rid k k (TensorProductAlgebra k Q Λ ν)).symm _ = _
  rw [Algebra.TensorProduct.rid_symm_apply]
  rfl

/-- **Modules over `T^λ ⊗ k` as right `T^λ`-modules**: restriction along
`flipTensorRingEquiv`. -/
abbrev flipRestrict (ν : Multiset I) :
    ModuleCat.{0} (TensorProductAlgebra k Q Λ ν ⊗[k] k) ⥤
      ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ :=
  ModuleCat.restrictScalars (flipTensorRingEquiv Q Λ ν).toRingHom

/-- **`fiTop` with `C = k` as a right module** is the flipped induction of the left
standardization along `appendBlack`. -/
def fiTopFlipIso {b : Fin (ℓ + 1) → Multiset I} {ν : Multiset I}
    (hb : blockPrefix b (ℓ + 1) = ν) (hα : RootNonViolated (ν := ν) (blockRoot b))
    (M : Type) [AddCommGroup M] [Module k M] [Module (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    [IsScalarTower k (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    (ρ : k →ₐ[k] Module.End (BlockAlgebra k Q Λ b)ᵐᵒᵖ M) :
    (flipRestrict Q Λ ({i} + ν)).obj (fiTop Q i Λ b ν hb hα k M ρ) ≅
      flipModule Q Λ ({i} + ν) (ModuleCat.of _
        (Ind (LeftStandardization Q Λ b hb hα M) (appendBlackNU (Q := Q) (Λ := Λ) i ν))) :=
  tensorActRestrictIso _ _ (flipTensorRingEquiv_apply Q Λ _) _

/-- **`fiLayer` with `C = k` as a right module** is the flipped standardization
`ₖFᵢ M ⊗_{B'} S^L_{α'}`. -/
def fiLayerFlipIso {b b' : Fin (ℓ + 1) → Multiset I} (ν : Multiset I)
    (κ : Fin ℓ) (h0 : leftBlock b = leftBlock b')
    (hr : ∀ r, r ≠ κ → rightBlock b r = rightBlock b' r)
    (hκ : {i} + rightBlock b κ = rightBlock b' κ)
    (hb' : blockPrefix b' (ℓ + 1) = ({i} : Multiset I) + ν)
    (hα' : RootNonViolated (ν := ({i} : Multiset I) + ν) (blockRoot b'))
    (M : Type) [AddCommGroup M] [Module k M] [Module (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    [IsScalarTower k (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    (ρ : k →ₐ[k] Module.End (BlockAlgebra k Q Λ b)ᵐᵒᵖ M) :
    (flipRestrict Q Λ ({i} + ν)).obj (fiLayer Q i Λ ν κ h0 hr hκ hb' hα' k M ρ) ≅
      flipModule Q Λ ({i} + ν) (ModuleCat.of _
        (LeftStandardization Q Λ b' hb' hα' (BlockBlackInd Q Λ i κ h0 hr hκ M))) :=
  tensorActRestrictIso _ _ (flipTensorRingEquiv_apply Q Λ _) _

end Categorification.TensorProductCategorification
