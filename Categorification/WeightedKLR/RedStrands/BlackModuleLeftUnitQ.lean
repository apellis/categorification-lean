/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackRouqModuleSumInvQ
import Categorification.WeightedKLR.RedStrands.BlackModuleResIndAdjunctionQ
import Categorification.WeightedKLR.RedStrands.BlackMatrixLeftUnitQ
import Categorification.Algebra.InductionAlongSumInvTransportUnit
import Categorification.Algebra.InductionAlongTransportAdjunctionUnit
import Categorification.TwoRep.SumInvPointwiseApp

/-!
# Brundan's leftward cup for Webster's functors on `T^λ`-modules is the unit of `Eᵢ ⊣ Fᵢ`

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.14) and (1.18),
for Webster's functors on right modules over the tensor product algebra `T^λ`
(arXiv:1309.3796v3, §4.6, Theorem 4.31), with `λ` the right weight of content `i + ν`:

* `clBlackModuleSumInvToQ_g'_last` (`⟨i, λ⟩ < 0`): the last entry of the inverse of (1.8)
  (`clBlackModuleSumInvToQ`) is the unit of `clBlackResIndAdjunctionQ`;
* `clBlackModuleSumInvFromQ_cup` (`0 ≤ ⟨i, λ⟩`): the dotted unit of `Fᵢ ⊣ Eᵢ` with `⟨i, λ⟩`
  dots followed by minus the first entry of the inverse of (1.9) (`clBlackModuleSumInvFromQ`)
  is that unit.

Both come from the all-down matrix ring (`DoubleDiagram.blackMatrixSumInvToQ_g'_last`,
`DoubleDiagram.blackMatrixSumInvFromQ_cup`) through the repaired Lemma 4.29 (`clOpEquivQ`).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Idempotents QuantumGroup QuantumGroup.UDot StringDiagrams
  KLR TwoRep CyclotomicAction DoubleDiagram KL3.Diagram InductionAlong MulOpposite

open scoped Classical

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance 2000] InductionAlong.instModuleInd InductionAlong.Res.instModule

universe u w

variable {I : Type u} {ℓ : ℕ} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {k : Type u} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {hQ : IsRouquierQ C Q}

local notation "RDc" => coordinateDatum Λ C
local notation "KL" => blackScalarsQ Λ C hQ

variable {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)
  (i : I) (ν : Multiset I)

local notation "Pin" => addDownRelations (RDc) (Subtype.val ∘ coordinateRedWeights Λ C)
  (affineCoverQ (clDownwardQ KL) Λ) (signedCapPresentationOf (RDc)
    (redWeight (cyclotomicCoverWeightDatum Λ C)) (CLQ.pres (RDc) k KL) P (clDownwardQ KL) Λ
    fun i j => (CL.CLScalars.t KL i j : k))

/-- **The last entry of the inverse of (1.8) for Webster's functors is the unit of `Eᵢ ⊣ Fᵢ`**
(Brundan, arXiv:1501.00350v1, (1.14), `⟨i, λ⟩ < 0`, with `λ` the right weight of content
`i + ν`). -/
theorem clBlackModuleSumInvToQ_g'_last (hsym : KLRSymm Q)
    (hn : ip (RDc) i (downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν)) < 0) :
    (clBlackModuleSumInvToQ hP hwf i ν hsym hn.le).g'
        ((-ip (RDc) i (downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν))).toNat - 1) =
      (clBlackResIndAdjunctionQ hP hwf i ν).unit := by
  have hE : clBlackResIndAdjunctionQ hP hwf i ν =
      resIndAdjunctionTransport.{u, u} (clOpEquivQ hP hwf ν) (clOpEquivQ hP hwf ({i} + ν))
        (clOpEquiv_appendBlackQ hP hwf i ν)
        (DoubleDiagram.blackResIndAdjunctionQ (Pin) (CL.CLScalars.t KL) i ν
          (clDownwardBlockQ_reflectedBlack P)) := rfl
  rw [hE]
  refine NatTrans.ext (funext fun M => ?_)
  have key := sumInvTo_transport_g'_eq_unit_of_transport
    (m := (-ip (RDc) i (downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν))).toNat - 1)
    (clOpEquivQ hP hwf ν) (clOpEquivQ hP hwf ({i} + ν))
    (clOpEquivQ hP hwf ({i} + ({i} + ν))) (clOpEquiv_appendBlackQ hP hwf i ν)
    (clOpEquiv_appendBlackQ hP hwf i ({i} + ν)) M (ModuleCat.of _ (ClMatViewQ hP hwf i ν M))
    (toClMatViewQ hP hwf i ν M) (toClMatView_smulQ hP hwf i ν M)
    (op_appendedCross_commute Q Λ i ν)
    (blackMatrixCrossQ_commute (Pin) (CL.CLScalars.t KL) i ν (clDownwardBlockQ_reflectedBlack P))
    (clOpEquivQ_appendedCross hP hwf i ν)
    (DoubleDiagram.blackResIndAdjunctionQ (Pin) (CL.CLScalars.t KL) i ν
      (clDownwardBlockQ_reflectedBlack P))
    (intertwines_of_commute (op_appendedDot_commute Q Λ i ν))
    (blackMatrixDotQ_intertwines (Pin) (CL.CLScalars.t KL) i ν
      (clDownwardBlockQ_reflectedBlack P))
    (clOpEquivQ_appendedDot hP hwf i ν)
    (blackMatrixSumInvToQ (Pin) (CL.CLScalars.t KL) i ν (clDownwardBlockQ_reflectedBlack P)
      (ModuleCat.of _ (ClMatViewQ hP hwf i ν M)) hn.le) (by omega)
    (blackMatrixSumInvToQ_g'_last (Pin) (CL.CLScalars.t KL) i ν
      (clDownwardBlockQ_reflectedBlack P) (ModuleCat.of _ (ClMatViewQ hP hwf i ν M)) hn)
  refine Eq.trans (SumInvTo.ofApp_g'_app _ (by omega) M) ?_
  refine Eq.trans (SumInvTo.g'_unique _ ((sumInvTo_transport (clOpEquivQ hP hwf ν)
      (clOpEquivQ hP hwf ({i} + ν))
      (clOpEquivQ hP hwf ({i} + ({i} + ν))) (clOpEquiv_appendBlackQ hP hwf i ν)
      (clOpEquiv_appendBlackQ hP hwf i ({i} + ν)) M (ModuleCat.of _ (ClMatViewQ hP hwf i ν M))
      (toClMatViewQ hP hwf i ν M) (toClMatView_smulQ hP hwf i ν M)
      (op_appendedCross_commute Q Λ i ν)
      (blackMatrixCrossQ_commute (Pin) (CL.CLScalars.t KL) i ν
        (clDownwardBlockQ_reflectedBlack P))
      (clOpEquivQ_appendedCross hP hwf i ν)
      (intertwines_of_commute (op_appendedDot_commute Q Λ i ν))
      (blackMatrixDotQ_intertwines (Pin) (CL.CLScalars.t KL) i ν
        (clDownwardBlockQ_reflectedBlack P))
      (clOpEquivQ_appendedDot hP hwf i ν)
      (blackMatrixSumInvToQ (Pin) (CL.CLScalars.t KL) i ν (clDownwardBlockQ_reflectedBlack P)
        (ModuleCat.of _ (ClMatViewQ hP hwf i ν M)) hn.le)).congr
      (blackModuleSigma_app Λ hsym i ν M).symm
      (funext fun m => (blackDottedCap_app Λ i ν m M).symm) rfl) (by omega)) ?_
  rw [SumInvTo.congr_g']
  refine Eq.trans ?_ (Eq.trans key ?_) <;> rfl

/-- **Brundan's formula (1.18) for Webster's functors gives the unit of `Eᵢ ⊣ Fᵢ`** (Brundan,
arXiv:1501.00350v1, (1.18), `0 ≤ ⟨i, λ⟩`): the dotted unit of `Fᵢ ⊣ Eᵢ` with `⟨i, λ⟩` dots
followed by minus the first entry of the inverse of (1.9). -/
theorem clBlackModuleSumInvFromQ_cup (hsym : KLRSymm Q)
    (hn : 0 ≤ ip (RDc) i (downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν))) :
    ((blackAdjOfEq Q Λ i (rfl : ({i} : Multiset I) + ({i} + ν) = _)).unit ≫
        Functor.whiskerRight (powComp (indDotOfEq Q Λ i rfl)
          (ip (RDc) i (downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν))).toNat)
          (blackEOfEq Q Λ i rfl)) ≫ (-(clBlackModuleSumInvFromQ hP hwf i ν hsym hn).f') =
      (clBlackResIndAdjunctionQ hP hwf i ν).unit := by
  have hE : clBlackResIndAdjunctionQ hP hwf i ν =
      resIndAdjunctionTransport.{u, u} (clOpEquivQ hP hwf ν) (clOpEquivQ hP hwf ({i} + ν))
        (clOpEquiv_appendBlackQ hP hwf i ν)
        (DoubleDiagram.blackResIndAdjunctionQ (Pin) (CL.CLScalars.t KL) i ν
          (clDownwardBlockQ_reflectedBlack P)) := rfl
  rw [hE]
  refine NatTrans.ext (funext fun M => ?_)
  rw [NatTrans.comp_app, NatTrans.app_neg]
  have hd' := blackMatrixDotQ_intertwines (Pin) (CL.CLScalars.t KL) i ({i} + ν)
    (clDownwardBlockQ_reflectedBlack P)
  have hdd := clOpEquivQ_appendedDot_eq hP hwf i ({i} + ν)
  have key := sumInvFrom_transport_cup_eq_unit_of_transport
    (clOpEquivQ hP hwf ν) (clOpEquivQ hP hwf ({i} + ν))
    (clOpEquivQ hP hwf ({i} + ({i} + ν))) (clOpEquiv_appendBlackQ hP hwf i ν)
    (clOpEquiv_appendBlackQ hP hwf i ({i} + ν)) M (ModuleCat.of _ (ClMatViewQ hP hwf i ν M))
    (toClMatViewQ hP hwf i ν M) (toClMatView_smulQ hP hwf i ν M)
    (op_appendedCross_commute Q Λ i ν)
    (blackMatrixCrossQ_commute (Pin) (CL.CLScalars.t KL) i ν (clDownwardBlockQ_reflectedBlack P))
    (clOpEquivQ_appendedCross hP hwf i ν)
    (DoubleDiagram.blackResIndAdjunctionQ (Pin) (CL.CLScalars.t KL) i ν
      (clDownwardBlockQ_reflectedBlack P))
    (intertwines_of_commute (op_appendedDot_commute Q Λ i ({i} + ν))) hd' hdd
    (blackMatrixSumInvFromQ (Pin) (CL.CLScalars.t KL) i ν (clDownwardBlockQ_reflectedBlack P)
      (ModuleCat.of _ (ClMatViewQ hP hwf i ν M)) hn)
    (ip (RDc) i (downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν))).toNat ?_
  · refine Eq.trans (congrArg₂ (· ≫ ·) (blackDottedCup_app Λ i ν _ M)
      (congrArg Neg.neg ((SumInvFrom.ofApp_f'_app _ M).trans (SumInvFrom.f'_unique _
        ((sumInvFrom_transport (clOpEquivQ hP hwf ν)
      (clOpEquivQ hP hwf ({i} + ν))
      (clOpEquivQ hP hwf ({i} + ({i} + ν))) (clOpEquiv_appendBlackQ hP hwf i ν)
      (clOpEquiv_appendBlackQ hP hwf i ({i} + ν)) M (ModuleCat.of _ (ClMatViewQ hP hwf i ν M))
      (toClMatViewQ hP hwf i ν M) (toClMatView_smulQ hP hwf i ν M)
      (op_appendedCross_commute Q Λ i ν)
      (blackMatrixCrossQ_commute (Pin) (CL.CLScalars.t KL) i ν
        (clDownwardBlockQ_reflectedBlack P))
      (clOpEquivQ_appendedCross hP hwf i ν)
      (intertwines_of_commute (op_appendedDot_commute Q Λ i ({i} + ν))) hd' hdd
      (blackMatrixSumInvFromQ (Pin) (CL.CLScalars.t KL) i ν (clDownwardBlockQ_reflectedBlack P)
        (ModuleCat.of _ (ClMatViewQ hP hwf i ν M)) hn)).congr
      (blackModuleSigma_app Λ hsym i ν M).symm
      (funext fun m => (blackDottedCup_app Λ i ν m M).symm) rfl))))) ?_
    rw [SumInvFrom.congr_f']
    refine Eq.trans ?_ (Eq.trans key ?_) <;> rfl
  · exact blackMatrixSumInvFromQ_cup (Pin) (CL.CLScalars.t KL) i ν
      (clDownwardBlockQ_reflectedBlack P) (ModuleCat.of _ (ClMatViewQ hP hwf i ν M)) hn

end Categorification.Stendhal
