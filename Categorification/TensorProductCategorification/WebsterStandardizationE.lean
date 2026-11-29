/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterTPCData
import Categorification.TensorProductCategorification.WebsterFiltrationTransfer

/-!
# `Fᵢ` of a standardization in a weight space of Webster's action

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and
Proposition 5.5. In a weight space of Webster's action on right `T^λ`-modules with a single block
`β`, the block of `Fᵢ Z` at the successor block of `β` is induction along `appendBlack` of the
left module whose flip is the block of `Z` at `β`:

* `blackModEBlockFlipIso`: this identification for any object `Z` of the weight space;
* `websterWeightSpaceStandardizationBlockIso`: the block at `β` of a standardization of
  `websterWeightSpaceStratification` is the flip of the standardization of
  `websterTupleStratification`.

These are inputs for the clause TPC3 of Losev–Webster, arXiv:1303.1336v3, §3.2, for
`websterTPCData`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

universe u₁

open CategoryTheory Limits Stendhal StendhalAlgebra KLR QuantumGroup KLR.CyclotomicAction

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] (RD : UDot.WeightDatum C X Y) (Λ₀ : X) {x : X}

/-- The blocks of weight `x` mapping to the successor of a block `β` of a weight with a single
block: only `β`. -/
@[instance_reducible]
def uniqueBlockSuccFibre [Subsingleton (WeightBlocks RD Λ₀ x)] (i : I)
    (β : WeightBlocks RD Λ₀ x) :
    Unique {a // blockSucc RD Λ₀ i (rfl : x + RD.iX i = _) a =
      blockSucc RD Λ₀ i (rfl : x + RD.iX i = _) β} where
  default := ⟨β, rfl⟩
  uniq _ := Subsingleton.elim _ _

/-- **`Fᵢ` at the successor block** (Webster, arXiv:1309.3796v3, §4.6): for an object `Z` of a
weight space with a single block `β` whose block at `β` is the flip of a left module `V`, the
block of `Fᵢ Z` at `blockSucc β` is the flip of `Ind V` along `appendBlack`. -/
def blackModEBlockFlipIso [Subsingleton (WeightBlocks RD Λ₀ x)] (i : I)
    (β : WeightBlocks RD Λ₀ x) (Z : blackModWeightSpace Q Λ RD Λ₀ x)
    (V : ModuleCat.{0} (TensorProductAlgebra k Q Λ β.1)) (e : Z β ≅ flipModule Q Λ β.1 V) :
    (blackModE Q Λ RD Λ₀ i (rfl : x + RD.iX i = _)).obj.obj Z
        (blockSucc RD Λ₀ i (rfl : x + RD.iX i = _) β) ≅
      flipModule Q Λ (({i} : Multiset I) + β.1)
        (ModuleCat.of _ (InductionAlong.Ind V (appendBlackNU (Q := Q) (Λ := Λ) i β.1))) :=
  letI := uniqueBlockSuccFibre RD Λ₀ i β
  biproductUniqueIso _ ≪≫
    (blackFOfEq Q Λ i (rfl : ({i} : Multiset I) + β.1 = {i} + β.1)).mapIso e ≪≫
    blackFOfEqFlipIso Q Λ i β.1 V

variable {Q Λ} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q) [Fact (LinearIndependent ℤ RD.iX)]

/-- **The block of a standardization of a weight space** (Webster, arXiv:1309.3796v3,
Corollary 5.22): the block at `β` of `Δ_α M` for `websterWeightSpaceStratification` is the flip of
`Δ_α M` for `websterTupleStratification` of finitely generated left `T^λ_β`-modules. -/
def websterWeightSpaceStandardizationBlockIso (β : WeightBlocks RD Λ₀ x) (α : RootTuple I ℓ)
    (M : haveI := fun β : WeightBlocks RD Λ₀ x =>
        isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
      haveI := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ β
      haveI := isSerreClass_websterWeightLabelling_ltIn Q Λ hR RD Λ₀ β
      (websterWeightSpaceStratification Q Λ hR RD Λ₀ hQ β).Sub α) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    haveI := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ β
    haveI := isSerreClass_websterWeightLabelling_ltIn Q Λ hR RD Λ₀ β
    haveI := isNoetherianRing_tensorProductAlgebra (ν := β.1) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_le (ν := β.1) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn (ν := β.1) Q Λ hR
    (((websterWeightSpaceStratification Q Λ hR RD Λ₀ hQ β).Δ α).obj M).obj.obj β ≅
      flipModule Q Λ β.1 (((websterTupleStratification (ν := β.1) Q Λ hR hQ).Δ α).obj M).obj.obj :=
  haveI := isNoetherianRing_tensorProductAlgebra (ν := β.1) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_le (ν := β.1) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_ltIn (ν := β.1) Q Λ hR
  (piSubsingletonEquivalence β fun β' : WeightBlocks RD Λ₀ x =>
      ModuleCat.{0} (TensorProductAlgebra k Q Λ β'.1)ᵐᵒᵖ).counitIso.app
    (flipModule Q Λ β.1 (((websterTupleStratification (ν := β.1) Q Λ hR hQ).Δ α).obj M).obj.obj)

end Categorification.TensorProductCategorification
