/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedSMoveBimodule
import Categorification.Algebra.DerivedCategoryIsoSingle

/-!
# Proposition 7.22 (b): the vacuum condition on the empty block

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, steps (b) and (c). The input `eσ` of
`SingleRed.blackRegularVacuumSMoveIsoIdOfBimodule` (the S-move with its shift `[n]` fixes the
vacuum `T^λ_∅`) is a statement about the family of all blocks of the vacuum weight space. Since
the S-move is block diagonal (`Stendhal.sMoveShift_evalIso`) and `T^λ_∅` vanishes off the empty
block, it reduces to the empty block (`SingleRed.sMoveVacuumIsoOfBlock`). There, if the S-move of
`T^λ_∅` before its shift (`SingleRed.sMoveVacuumObj`, i.e. `RHom(K₂, T^λ_∅ ⊗ᴸ K₁)`) has
homology only in degree `m`, isomorphic to `T^λ_∅` (the computation of Proposition 7.22 (c)),
then the shift `n = m` gives the vacuum condition (`SingleRed.sMoveVacuumBlockIsoOfHomology`,
from `Categorification.shiftIsoSingleOfHomology`); this fixes `n`.

## Main definitions

* `SingleRed.sMoveVacuumObj`, `SingleRed.sMoveVacuumIsoOfBlock`,
  `SingleRed.sMoveVacuumBlockIsoOfHomology`.
* `SingleRed.blackRegularVacuumSMoveIsoIdOfVacuumHomology`: Proposition 7.22 (b) for one red
  strand with `adj`, `cS`, `hN₂` discharged and `eσ` reduced to the homology of the S-move of
  `T^λ_∅` on the empty block.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory QuantumGroup KLR TwoRep
  CyclotomicAction KL3.Diagram StringDiagrams DoubleDiagram KLRAlgebra MulOpposite DG.DegreeZero

namespace SingleRed

open Pseudofunctor.StrongTrans CupCap
open scoped DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] dgDerivedTensorSignCommShift

open scoped Classical

variable {I : Type} {k : Type} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 1 → I →₀ ℕ} {Λc Λc₂ : Fin 2 → I →₀ ℕ}
  {j j₂ : ℕ} {hj : j ≤ 1} {hj₂ : j₂ ≤ 1} {ν₀ ν₀₂ ν : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  {L₂ : Type} [AddCommGroup L₂] [Module (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [instP : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  [instP₂ : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ)]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L₂] [IsScalarTower k (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hPo : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hL₂ : ∀ (w : Seq (stendhalWeight 2 ν₀₂)) (v : L₂), ¬ IsCapGood ν₀₂ w →
    op (cupMap k Q Λc₂ ν₀₂ (KLRAlgebra.e w)) • v = 0)
  (hκ₂ : ∀ i', IsUnit (cupScalar Q ν₀₂ i')) (hPo₂ : PullOff k Q Λc₂ ν₀₂ L₂)
  (hPL₂ : PullOffLeft k Q Λc₂ ν₀₂ L₂)
  (hfin₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  (hproj₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  {C : CartanDatum I} (hRq : IsRouquierQ C Q)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hPr : CoverRelsNegligible.{0, 0, 0} Λ C hRq (coverDotCentral Λ C hRq)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := 1)) 0 :
      I ⊕ Fin 1 → ℤ) P)
  (hwf : P.WFDom)
  {P' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc j hj) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C))) k}
  (hPr' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc j hj) C hRq
    (coverDotCentral (plusLabels Λ Λc j hj) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C)
      (cyclotomicCoverHighest (I := I) (ℓ := 1 + 2)) 0 : I ⊕ Fin (1 + 2) → ℤ) P')
  (hwf' : P'.WFDom)
  {P₂' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C))) k}
  (hPr₂' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc₂ j₂ hj₂) C hRq
    (coverDotCentral (plusLabels Λ Λc₂ j₂ hj₂) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
      (cyclotomicCoverHighest (I := I) (ℓ := 1 + 2)) 0 : I ⊕ Fin (1 + 2) → ℤ) P₂')
  (hwf₂' : P₂'.WFDom)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin 1, (Λ r i : ℤ))
  (hν₀ : ∀ i, RD.pair (RD.iY i) (ν₀.map RD.iX).sum = ∑ r : Fin 2, (Λc r i : ℤ))
  (hν₀₂ : ∀ i, RD.pair (RD.iY i) (ν₀₂.map RD.iX).sum = ∑ r : Fin 2, (Λc₂ r i : ℤ))
  (hΛ : plusLabels Λ Λc j hj = plusLabels Λ Λc₂ j₂ hj₂)
  (hw : plusWeight RD Λ₀ ν₀ = plusWeight RD Λ₀ ν₀₂) (hinst : HEq instP instP₂)
  (hνν : ν₀ = ν₀₂) (n : ℤ)

set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ ν

set_option hygiene false in
local notation "𝒸" => (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ :
  RevBicat (CL.presCL RD k (univScalars hRq RD)).Bicat)

set_option hygiene false in
local notation "𝔖" => sMoveTransData hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂
  hRq hPr hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst

set_option hygiene false in
local notation "𝕊'" => sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n ν

set_option hygiene false in
local notation "T₀" => TensorProductAlgebra k Q Λ 0

set_option hygiene false in
local notation "V₀" => (_root_.DerivedCategory.singleFunctor (ModuleCat.{0} T₀ᵐᵒᵖ) 0).obj
  (ModuleCat.of T₀ᵐᵒᵖ T₀)

set_option hygiene false in
local notation "P₂" => TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) (ν + ν₀₂)

variable (L L₂) in
/-- **The S-move of `T^λ_∅` before its shift** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22 (c)): `𝕂` of the cup, the relabelling and `RHom(K, -)` of the cap applied to
`T^λ_∅` in degree `0`, on the empty block. -/
def sMoveVacuumObj : _root_.DerivedCategory (ModuleCat.{0} T₀ᵐᵒᵖ) :=
  (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L (rfl : 0 + ν₀ = 0 + ν₀) ⋙
    relabelBlockFunctor hΛ hinst (congrArg ((0 : Multiset I) + ·) hνν) ⋙
    moduleCoevaluationRightAdjointOfEq k Q Λ Λc₂ j₂ hj₂ ν₀₂ L₂
      (rfl : 0 + ν₀₂ = 0 + ν₀₂)).obj V₀

/-- **The vacuum condition from the empty block** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22 (b): "it suffices to check `S P_∅ ≅ P_∅`"): the S-move with its shift is block
diagonal (`sMoveShift_evalIso`) and `T^λ_∅` vanishes off the empty block, so an isomorphism
`e₀` on the empty block gives the input `eσ` of
`SingleRed.blackRegularVacuumSMoveIsoIdOfBimodule`. Route hypotheses (tracked): those of
`CupCap.coevTransData` for both caps, and `hΛ₀`. -/
def sMoveVacuumIsoOfBlock
    (e₀ : (sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n 0).obj V₀ ≅ V₀) :
    (((𝔖).comp (blackShiftTransData hPr hwf hQ hΛ₀ n)).app
        (vacRegion hRq RD Λ₀).as.region).obj.obj (blackRegularVacuum Q Λ RD Λ₀) ≅
      blackRegularVacuum Q Λ RD Λ₀ :=
  Pi.isoMk fun β =>
    (sMoveShift_evalIso hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr hwf
      hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst hνν n _ β).app
        (blackRegularVacuum Q Λ RD Λ₀) ≪≫ by
      haveI := sMoveBlockFunctor_additive hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂
        hproj₂ hΛ hinst hνν n β.1
      obtain ⟨b, hb⟩ := β
      by_cases h : b = 0
      · subst h
        have hv : blackRegularVacuum Q Λ RD Λ₀ ⟨0, hb⟩ = V₀ := by
          simp only [blackRegularVacuum, cast_eq, ↓reduceDIte]
        exact (sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n 0).mapIso (eqToIso hv) ≪≫
          e₀ ≪≫ eqToIso hv.symm
      · have hz := isZero_blackRegularVacuum (Q := Q) (Λ := Λ) (RD := RD) (Λ₀ := Λ₀) ⟨b, hb⟩ h
        exact (Functor.map_isZero
          (sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n b) hz).iso hz

/-- **The vacuum condition from the homology of the S-move of `T^λ_∅`** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22 (c)): if `sMoveVacuumObj` has homology only in
degree `m` (`hX`), isomorphic there to `T^λ_∅` (`eH`), then the S-move with the shift `[m]`
fixes `T^λ_∅` on the empty block (`Categorification.shiftIsoSingleOfHomology`). -/
def sMoveVacuumBlockIsoOfHomology (m : ℤ)
    (hX : ∀ i, i ≠ m → IsZero ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} T₀ᵐᵒᵖ) i).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν)))
    (eH : (_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} T₀ᵐᵒᵖ) m).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν) ≅ ModuleCat.of T₀ᵐᵒᵖ T₀) :
    (sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν m 0).obj V₀ ≅ V₀ :=
  shiftIsoSingleOfHomology (sMoveVacuumObj L L₂ hΛ hinst hνν) m hX eH

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, for the S-move
`[m] ∘ 𝕋₂ ∘ 𝕂₁`** (intermediate statement): the block functor `sMoveBlockFunctor` of the
S-move with the shift `[m]` is isomorphic to the identity, provided the S-move of `T^λ_∅`
before its shift (`sMoveVacuumObj`, `RHom(K₂, T^λ_∅ ⊗ᴸ K₁)` on the empty block) has homology
only in degree `m` (`hX`), isomorphic there to `T^λ_∅` (`eH`): the computation of
Proposition 7.22 (c), which fixes the shift. This is
`SingleRed.blackRegularVacuumSMoveIsoIdOfBimodule` (`adj`, `cS`, `hN₂` discharged) with
`eσ` from `sMoveVacuumIsoOfBlock` and `sMoveVacuumBlockIsoOfHomology`.

Remaining inputs: `hX`, `eH` (Proposition 7.22 (c) in the `RHom` form). Route hypotheses
(tracked): `hS` (`SMove.PreservesCoproductsSMove` for `N₁ ⊗ᴸ -` and `RHom(K₂, -)`), those of
`CupCap.coevTransData` for both caps, and `hΛ₀`. Configuration: `hΛ`, `hw`, `hinst`, `hνν`. -/
def blackRegularVacuumSMoveIsoIdOfVacuumHomology (m : ℤ)
    (hS : SMove.PreservesCoproductsSMove
      (dgDerivedTensor.{0} P₂ᵐᵒᵖ Tᵐᵒᵖ (sMoveCupBimodule (Q := Q) ν L hΛ hνν m))
      (CupCap.coevaluationRightAdjoint k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂))
    (hX : ∀ i, i ≠ m → IsZero ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} T₀ᵐᵒᵖ) i).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν)))
    (eH : (_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} T₀ᵐᵒᵖ) m).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν) ≅ ModuleCat.of T₀ᵐᵒᵖ T₀) :
    sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν m ν ≅ 𝟭 _ :=
  blackRegularVacuumSMoveIsoIdOfBimodule hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂
    hproj₂ hRq hPr hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst hνν m hS
    (sMoveVacuumIsoOfBlock hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr
      hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst hνν m
      (sMoveVacuumBlockIsoOfHomology hΛ hinst hνν m hX eH))

end SingleRed

end Categorification.Stendhal
