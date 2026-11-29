/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackCompletedLeftUnitQ
import Categorification.WeightedKLR.RedStrands.BlackRouqMatrixSumInvQ
import Categorification.WeightedKLR.RedStrands.BlackModuleResIndAdjunctionQ
import Categorification.Diagrams.KLR.MatEndModuleSumInvUnit

/-!
# Brundan's leftward cup on modules over the all-down matrix ring is the unit of `Eᵢ ⊣ Fᵢ`

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.14) and (1.18),
for Webster's functors on all right modules over the all-down matrix rings of the black action
of Cautis–Lauda's `U_Q(g)` (arXiv:1309.3796v3, §4.6, Theorem 4.31):

* `blackMatrixSumInvToQ_g'_last` (`⟨i, λ⟩ < 0`): the last entry of the inverse of (1.8)
  (`blackMatrixSumInvToQ`) is the unit of `blackResIndAdjunctionQ`;
* `blackMatrixSumInvFromQ_cup` (`0 ≤ ⟨i, λ⟩`): the dotted unit with `⟨i, λ⟩` dots followed by
  minus the first entry of the inverse of (1.9) (`blackMatrixSumInvFromQ`) is that unit.

Here `λ` is the right weight of content `i + ν`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.DoubleDiagram

open CategoryTheory CategoryTheory.Idempotents QuantumGroup QuantumGroup.UDot StringDiagrams
  KLR TwoRep CyclotomicAction KL3.Diagram InductionAlong MulOpposite


attribute [local instance] HomTensor.bimodule
attribute [local instance 2000] InductionAlong.instModuleInd InductionAlong.Res.instModule

universe w u v

section Generic

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I} {X Y : Type v}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}} {k : Type w} [CommRing k]
  {sc : KL3.Diagram.CL.CLScalars C k}
  (P : Presentation (signature RD (fun r => (Λ r).val)) k)
  (hP : ∀ r : (CLQ.pres RD k sc).Rel,
    P.lin (blackMirrorLinear RD (fun r => (Λ r).val) ((CLQ.pres RD k sc).rel r)) = 0)
  (i : I) {μ ν ν₂ : X} (h₁ : wt RD μ [(false, i)] = ν) (h₁' : wt RD ν [(true, i)] = μ)
  (h₂ : wt RD ν [(false, i)] = ν₂) (h₂' : wt RD ν₂ [(true, i)] = ν)

/-- **Brundan's formula (1.18) in the completed black action**, in the form of the inverse of
(1.9) used on modules over the matrix rings (`0 ≤ ⟨i, ν⟩`). -/
theorem blackCompletedDottedSumInvFromQ_cup (hn : 0 ≤ ip RD i ν) :
    ((blackCompletedAdjunctionQ P hP i h₂ h₂').unit ≫
        Functor.whiskerRight ((show End (completionMap (blackAct P [(false, i)] h₂)) from
          completionMap₂ (blackMapQ P hP h₂ h₂ (dnDotQ (sc := sc) i ν))) ^ (ip RD i ν).toNat)
          (completionMap (blackAct P [(true, i)] h₂'))) ≫
      (-((blackCompletedSigmaSumInvFromQ P hP i h₁ h₁' h₂ h₂' (dnDotCellQ k sc i h₂)
        (homTrQ_dnDotCellQ k sc i h₂) (dnCrossCellQ k sc i h₁ h₂)
        (homTrQ_dnCrossCellQ k sc i h₁ h₂) hn).congr rfl
          (funext fun m => blackCompletedDottedCupQ_eq P hP i h₂ h₂' m) rfl).f') =
      (blackCompletedAdjunctionOpQ P hP i h₁ h₁').unit :=
  (congrArg (fun z => z ≫ _) (blackCompletedDottedCupQ_eq P hP i h₂ h₂' _).symm).trans
    (blackCompletedSigmaSumInvFromQ_cup i P hP h₁ h₁' h₂ h₂'
      (dnCrossCellQ k sc i h₁ h₂) (homTrQ_dnCrossCellQ k sc i h₁ h₂)
      (dnDotCellQ k sc i h₂) (homTrQ_dnDotCellQ k sc i h₂) hn)

end Generic

section Block

open scoped Classical

variable {I : Type u} {C : CartanDatum I} {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {RD : WeightDatum C X Y} {ℓ : ℕ} {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}}
  {k : Type w} [CommRing k] {sc : KL3.Diagram.CL.CLScalars C k}
  (P : Presentation.{w, max u v} (signature RD (Subtype.val ∘ Λ)) k)
  (t : I → I → kˣ) (i : I) (ν : Multiset I)

local notation "Q" => addRedUpRelations RD (Subtype.val ∘ Λ) k
  (addMixedBlackRelations RD (Subtype.val ∘ Λ) k t P)

variable (hP : ∀ r : (KL3.Diagram.CLQ.pres RD k sc).Rel,
  (addRedUpRelations RD (Subtype.val ∘ Λ) k (addMixedBlackRelations RD (Subtype.val ∘ Λ) k t P)).lin
    (blackMirrorLinear RD (Subtype.val ∘ Λ) ((KL3.Diagram.CLQ.pres RD k sc).rel r)) = 0)

/-- **The last entry of the inverse of (1.8) on modules over the all-down matrix ring is the unit
of `Eᵢ ⊣ Fᵢ`** (Brundan, arXiv:1501.00350v1, (1.14), `⟨i, λ⟩ < 0`). -/
theorem blackMatrixSumInvToQ_g'_last (M : ModuleCat.{max u v w} (downwardMatrix (Q) ({i} + ν))ᵐᵒᵖ)
    (hn : ip RD i (downRightWeight RD Λ ({i} + ν)) < 0) :
    (blackMatrixSumInvToQ P t i ν hP M hn.le).g'
        ((-ip RD i (downRightWeight RD Λ ({i} + ν))).toNat - 1) =
      (blackResIndAdjunctionQ P t i ν hP).unit.app M := by
  unfold blackMatrixSumInvToQ blackFamilySumInvToQ blackResIndAdjunctionQ
  apply KLR.Diagram.MatEnd.resIndSumInvTo_g'_eq_unit
  · omega
  · exact blackCompletedSigmaSumInvToQ_g'_last i (Q) hP (wt_downRightWeight i ν)
      (wt_upDownRightWeight i ν) (wt_downRightWeight i ({i} + ν))
      (wt_upDownRightWeight i ({i} + ν)) (dnDotCellQ k sc i (wt_downRightWeight i ν))
      (homTrQ_dnDotCellQ k sc i (wt_downRightWeight i ν))
      (dnCrossCellQ k sc i (wt_downRightWeight i ν) (wt_downRightWeight i ({i} + ν)))
      (homTrQ_dnCrossCellQ k sc i (wt_downRightWeight i ν) (wt_downRightWeight i ({i} + ν))) hn

/-- **Brundan's formula (1.18) on modules over the all-down matrix ring** (`0 ≤ ⟨i, λ⟩`): the
dotted unit with `⟨i, λ⟩` dots followed by minus the first entry of the inverse of (1.9) is the
unit of `Eᵢ ⊣ Fᵢ` (Brundan, arXiv:1501.00350v1, (1.18)). -/
theorem blackMatrixSumInvFromQ_cup (M : ModuleCat.{max u v w} (downwardMatrix (Q) ({i} + ν))ᵐᵒᵖ)
    (hn : 0 ≤ ip RD i (downRightWeight RD Λ ({i} + ν))) :
    ModuleCat.ofHom (Res.map (natMap (KLR.Diagram.MatEnd.intertwines_natEmb _
        (appendDown_injective i) (blackAct_downObj (Q) i)
        (blackMapQ (Q) hP (wt_downRightWeight i ({i} + ν)) (wt_downRightWeight i ({i} + ν))
          (dnDotQ (sc := sc) i (downRightWeight RD Λ ({i} + ν))))) ^
          (ip RD i (downRightWeight RD Λ ({i} + ν))).toNat : Module.End _ _) ∘ₗ
        unitMap (φ := KLR.Diagram.MatEnd.mapEmbOp _ (appendDown_injective i)
          (blackAct_downObj (Q) i)) M) ≫
      (-(blackMatrixSumInvFromQ P t i ν hP M hn).f') =
      (blackResIndAdjunctionQ P t i ν hP).unit.app M := by
  unfold blackMatrixSumInvFromQ blackFamilySumInvFromQ blackResIndAdjunctionQ
  apply KLR.Diagram.MatEnd.resIndSumInvFrom_cup_eq_unit
  refine blackCompletedDottedSumInvFromQ_cup (Q) hP i _ _ _ _ hn

end Block

end Categorification.Stendhal.DoubleDiagram
