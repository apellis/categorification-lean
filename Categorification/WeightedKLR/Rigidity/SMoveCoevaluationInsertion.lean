/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.SMoveTorCoevaluation
import Categorification.WeightedKLR.Rigidity.CupCapDiagrams

/-!
# Red labels of the one-red S-move

The two window insertions in the one-red case of Webster, arXiv:1309.3796v3, §7.3,
Proposition 7.22 and Figure 10 give the same red label list. For the coevaluation
words for the longest element and its reverse, their contents agree by
`coe_expandDiv_dualCoevaluationDividedWord`.
-/

noncomputable section

namespace Categorification.Stendhal.SMove

open KLR.CycKLR QuantumGroup QuantumGroup.UDot

variable {I : Type} [Fintype I] {C : CartanDatum I} (Λ : I → ℕ)
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (RD : WeightDatum C X Y) (highest : X)

/-- The cup insertion before `λ` and the cap insertion after `λ` both give `(λ, λ*, λ)`. -/
theorem plusLabels_sMoveCoevaluation (hΛ : ∀ i, (Λ i : ℤ) = RD.pair (RD.iY i) highest)
    (ν ν' : Multiset I) (hν : ν = ν') :
    CupCap.plusLabels (fun _ : Fin 1 => Finsupp.equivFunOnFinite.symm Λ)
        (coevaluationLabels Λ RD highest ν) 0 (Nat.zero_le 1) =
      CupCap.plusLabels (fun _ : Fin 1 => Finsupp.equivFunOnFinite.symm Λ)
        (coevaluationLabels (fun i => coevaluationLabels Λ RD highest ν (Fin.last 1) i)
          RD (dualHighest RD highest ν) ν') 1 le_rfl := by
  rw [← sMoveCoevaluationLabels_natAdd Λ RD highest hΛ ν ν' hν]
  funext r
  fin_cases r <;> rfl

end Categorification.Stendhal.SMove
