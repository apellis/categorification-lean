/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeyIdentityShuffle
import Categorification.WeightedKLR.RedStrands.PartialStandardizationAction

/-!
# The empty tail of the trace cut

In Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, the cut at the
right endpoint has no tail red strands. A supported coordinate then has no tail strands,
since otherwise the tail loading starts with a violated black strand.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ}
  {θ β : Multiset I}

local notation "A" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
local notation "D" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)

variable {N : Type*} [AddCommGroup N] [Module (cutFactorAlgebra Q Λ θ β) N]

/-- A supported inverse-shuffle coordinate with no tail reds has empty tail weight,
and its shuffle is the identity. This is the endpoint of the trace cut in Webster v3,
§7.3, proof of Lemma 7.19. -/
theorem cutSuffixShuffle_eq_one_of_noTailRed (s : Seq (A + D))
    (u : Shuffle (Seq.card_add' A D)) (x : CutInput Q Λ θ β N)
    (hx : concatIdem (Q := stendhalQ Q Λ) (u.1 • s) • x ≠ 0) (hr : r = 0) :
    D = 0 ∧ u.1 = 1 := by
  obtain ⟨_, t, _, _, _, _, ht⟩ :=
    cutShuffle_supported_input Q Λ θ β N s u (fun h => hx (h x))
  have hD : D = 0 := by
    by_contra hne
    have hpos : 0 < Multiset.card D := Multiset.card_pos.mpr hne
    let p : Fin (Multiset.card D) := ⟨0, hpos⟩
    have hm : t.lbl p ∈ D :=
      (congrArg (fun μ => t.lbl p ∈ μ) t.2).mp (Multiset.mem_map.2 ⟨p, Finset.mem_univ p, rfl⟩)
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.1 hm
    apply ht
    refine ⟨hpos, ?_⟩
    change (t.lbl p).isLeft
    rw [← hz]
    rcases z with b | u
    · rfl
    · exact Fin.elim0 (Fin.cast hr u)
  refine ⟨hD, shuffle_eq_one_of_tail_fixed u (fun y => ?_)⟩
  exact Fin.elim0 (Fin.cast (by rw [hD, Multiset.card_zero]) y)

end Categorification.Stendhal
