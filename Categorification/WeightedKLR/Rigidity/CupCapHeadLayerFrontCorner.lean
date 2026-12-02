/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockConcatStendhal
import Categorification.WeightedKLR.Rigidity.CupCapWindowCoefRightOrthogonal

/-!
# The first-strand support of the cap coefficients

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. In the mirrored
orthogonality calculation, the corner with a nonempty black block to the left of the
window annihilates the cap coefficients. Its loadings begin with a black strand,
while the cap coefficients are supported at loadings beginning with `μ`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {γ η : Multiset I}

local notation "Λp" => plusLabels Λ Λc 0 le_rfl

private theorem endLoading_first_ne (hγ : γ ≠ 0) (w : Seq (stendhalWeight 2 (γ + η)))
    (hw : w ∈ endSet (ℓ := 0) γ η) :
    w.lbl ⟨0, lt_of_lt_of_le (by norm_num) (two_le_card_stendhalWeight (γ + η))⟩ ≠
      .inr 0 := by
  obtain ⟨s, t, rfl⟩ := mem_endSet.1 hw
  have hpos : 0 < Multiset.card (stendhalWeight 0 γ) := by
    simpa [stendhalWeight] using Multiset.card_pos.2 hγ
  rw [insertSeq_lbl_lt s le_rfl t ⟨0, hpos⟩ hpos rfl]
  cases s.lbl ⟨0, hpos⟩ with
  | inl b => exact Sum.inl_ne_inr
  | inr r => exact r.elim0

/-- The left black-block corner kills cap coefficients supported on `μ ⋯ μ*` when the
black block is nonempty. This is the first-strand support condition for the mirrored
orthogonality calculation in the proof of Webster, arXiv:1309.3796v3, §7.3,
Lemma 7.19. -/
theorem blockTensor_one_smul_windowCoef {L' : Type} [AddCommGroup L']
    [Module (TensorProductAlgebra k Q Λp (γ + η)) L'] (hγ : γ ≠ 0)
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λp (γ + η) (cupMap k Q Λp (γ + η) (e w)) • v = 0)
    (v : WindowCoef Q Λp (γ + η) L') : blockTensor Q Λ Λc γ η 1 • v = 0 := by
  rw [blockTensor_one, endStendhal_one_eq_endIdem]
  change botMap k Q Λ Λc 0 le_rfl γ η (eSum _ (endSet γ η)) • v = 0
  rw [eSum, map_sum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun w hw => ?_
  exact hL' w v fun h => endLoading_first_ne hγ w hw h.1

end Categorification.Stendhal.CupCap
