/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackLeftOrderedShuffle
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCutOrdered

/-!
# The allowed window words of a nonzero exterior loading

For the nested layers in Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, a fixed
prefix and suffix either exclude every window loading or allow precisely the
red-ordered window loadings. The existence of a single compatible word detects
the required separation of red colours at both cuts.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {a b : ℕ} (θ β : Multiset I)

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd b)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight b β)

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν')

variable {p W : Multiset (I ⊕ Fin (a + b))} {c : ℕ} (h₁ : q.val.α + q.val.β = p + W)
  (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
  (s : Seq (r.val.α + r.val.β))

set_option hygiene false in
local notation "Tw" => cutInputOrderedWindowLoadings θ β q t h h₁ r s

open Classical in
/-- Every allowed window word has its red strands in order. Once one is allowed,
every ordered word of the same weight is allowed. -/
theorem cutInputOrderedWindowLoadings_eq_redOrdered (hw : (Tw).Nonempty) :
    Tw = Finset.univ.filter (IsRedOrdered (μ := r.val.γ + r.val.δ)) := by
  obtain ⟨w₀, hw₀⟩ := hw
  have h₀ := (mem_cutInputOrderedWindowLoadings θ β q t h h₁ r s w₀).1 hw₀
  rw [isRedOrdered_seqCast_iff] at h₀
  have ht := redSeparated_of_isRedOrdered_append _ _ h₀
  have hout := (isRedOrdered_append_iff ht _ _).1 h₀
  have hpre := hout.1
  rw [isRedOrdered_seqCast_iff, isRedOrdered_seqCast_iff] at hpre
  have hp := redSeparated_of_isRedOrdered_append _ _ hpre
  have hs := (isRedOrdered_append_iff hp _ _).1 hpre
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_cutInputOrderedWindowLoadings, isRedOrdered_seqCast_iff, isRedOrdered_append_iff ht, and_iff_left hout.2,
    isRedOrdered_seqCast_iff, isRedOrdered_seqCast_iff, isRedOrdered_append_iff hp,
    and_iff_right hs.1, isRedOrdered_seqCast_iff]

end Categorification.Stendhal.CupCap
