/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeyIndAssoc
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutBlockPass
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutShuffle

/-!
# The crossing word of the leading Mackey comparison

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. At the cut after
the window, the Mackey map uses the minimal double coset representative. Its
diagram is the block passage of the outgoing head strands across the window.
-/

namespace Categorification.TypeA

/-- The residual suffix word and the first-red row, after insertion of the
window, are the shifted word of the entire suffix shuffle. -/
theorem shiftWord_suffix_firstRed (p N d : ℕ) (ρ : List ℕ) :
    (shiftWord p ρ).map (· + N) ++ List.range' (p + N) d =
      shiftWord (p + N) (ρ ++ List.range' 0 d) := by
  have hc : (fun q : ℕ => q + N) ∘ (p + ·) = (p + N + ·) := by
    funext q
    dsimp
    omega
  simp only [shiftWord, List.map_append, List.map_map, List.map_add_range', Nat.add_zero, hc]

end Categorification.TypeA

namespace Categorification.KLR.KLRAlgebra

open Equiv TypeA

variable {I : Type*} {ν ν' ν'' ν''' : Multiset I}

/-- A full prefix in the zero Mackey layer leaves no outgoing head weight. -/
theorem fullPrefix_gamma_eq_zero (q : MackeyQuad ν ν' ν'' ν''')
    (hβ : q.β = 0) (hfull : ν.card = ν''.card) : q.γ = 0 := by
  have h₁ := congrArg Multiset.card q.h₁
  have h₃ := congrArg Multiset.card q.h₃
  rw [hβ, Multiset.add_zero] at h₁
  rw [Multiset.card_add, h₁, hfull] at h₃
  exact Multiset.card_eq_zero.mp (by omega)

/-- With no outgoing head weight the rectangular passage has no crossings. -/
theorem blockPassWord_gamma_eq_zero (q : MackeyQuad ν ν' ν'' ν''')
    (hγ : q.γ = 0) :
    blockPassWord q.α.card q.γ.card q.β.card = [] := by
  rw [hγ, Multiset.card_zero]
  simp only [blockPassWord, List.range'_zero, List.flatMap_nil]

private theorem quad_blockPassWord_bound (q : MackeyQuad ν ν' ν'' ν''') :
    q.α.card + q.γ.card + q.β.card ≤ (ν + ν').card := by
  have hleft := congrArg Multiset.card q.h₁
  have hright := congrArg Multiset.card q.h₂
  simp only [Multiset.card_add] at hleft hright ⊢
  omega

/-- The explicit block passage represents the minimal double coset permutation of the
Mackey datum. It exchanges the `γ` and `β` blocks and fixes `α` and `δ`. -/
theorem wordProd_blockPassWord_eq_quadPerm (h : ν'' + ν''' = ν + ν')
    (q : MackeyQuad ν ν' ν'' ν''') :
    wordProd (ν + ν').card (blockPassWord q.α.card q.γ.card q.β.card) = quadPerm h q := by
  apply Equiv.ext
  intro p
  apply Fin.ext
  rw [wordProd_blockPassWord_val _ _ _ (quad_blockPassWord_bound q), quadPerm_val]
  have hc := congrArg Multiset.card q.h₃
  rw [Multiset.card_add] at hc
  split_ifs <;> omega

/-- Passing the outgoing strands across the window and then shuffling the
suffix takes the bottom loading `(αγ)(βδ)` to the top loading `(αβ)σ(γδ)`. -/
theorem wordProd_suffix_blockPass_smul (h : ν'' + ν''' = ν + ν')
    (q : MackeyQuad ν ν' ν'' ν''') (a : Seq q.α) (b : Seq q.β)
    (g : Seq q.γ) (d : Seq q.δ) (ρ : List ℕ) (hρ : ValidWord ν'.card ρ) :
    wordProd (ν'' + ν''').card (shiftWord ν.card ρ ++ blockPassWord q.α.card q.γ.card q.β.card) •
      ((seqCast q.h₃ (a.append g)).append (seqCast q.h₄ (b.append d))) =
      seqCast h.symm ((seqCast q.h₁ (a.append b)).append
        (wordProd ν'.card ρ • seqCast q.h₂ (g.append d))) := by
  have hcast {μ μ' : Multiset I} (he : μ = μ') (t : Seq μ) (σ : List ℕ) :
      seqCast he (wordProd μ.card σ • t) = wordProd μ'.card σ • seqCast he t := by
    cases he
    rfl
  have hback {μ μ' : Multiset I} (he : μ = μ') (t : Seq μ') :
      seqCast he (seqCast he.symm t) = t := by
    cases he
    rfl
  apply seqCast_injective h
  rw [hcast, hback, wordProd_append, mul_smul, wordProd_blockPassWord_eq_quadPerm h q,
    quadPerm_smul h q, wordProd_shiftWord (Seq.card_add' ν ν') hρ,
    Seq.blockPerm_smul_append, one_smul]

variable {k : Type*} [DecidableEq I] [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- The KLR diagram of the Mackey permutation is the diagram of the explicit block passage.
This identifies the crossing in the leading Mackey map of Webster v3, Lemma 7.19, with the
passage across the window. -/
theorem ψw_blockPassWord_eq_quadPerm (h : ν'' + ν''' = ν + ν')
    (q : MackeyQuad ν ν' ν'' ν''') :
    (ψw (blockPassWord q.α.card q.γ.card q.β.card) : KLRAlgebra k Q (ν + ν')) =
      ψw (canWord (ν + ν').card (quadPerm h q)) := by
  have hperm := wordProd_blockPassWord_eq_quadPerm h q
  apply ψw_eq_of_isReduced_isShuffle (isReduced_blockPassWord _ _ _ (quad_blockPassWord_bound q))
    (isReduced_canWord _ _) (hperm.trans (wordProd_canWord _ _).symm)
  rw [hperm]
  exact (quadPerm_spec h q).1.1

/-- The image under `Ξ` of a pure representative is the class of the rectangular
passage between its top and bottom algebra factors. This is the layer formula for
the window comparison in Webster v3, Lemma 7.19, trace half. -/
theorem indMackeyLeftMap_tmul_blockPass (h : ν'' + ν''' = ν + ν')
    (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR Q ν'' ν''') N]
    [IsScalarTower k (TensorKLR Q ν'' ν''') N] (q : MackeyQuad ν ν' ν'' ν''')
    {c : ℕ} (hc : q.β.card = c) (t : MackeyTop Q q) (b : MackeyBot Q q) (x : N) :
    let r := concat Q ν ν' t * ψw (blockPassWord q.α.card q.γ.card q.β.card) * botConcat Q h b
    let hr : r ∈ mackeyBimodFilt Q h c := by
      simpa only [r, ψw_blockPassWord_eq_quadPerm h q] using
        concat_mul_ψD_mul_mem (Q := Q) h q hc t b
    indMackeyLeftMap h N q hc (BalancedTensor.tmul t (BalancedTensor.tmul b x)) =
      indSubquotBil h N c (subquotOf h r hr) x := by
  intro r hr
  rw [indMackeyLeftMap_tmul, mackeyMap_tmul]
  apply congrArg (fun z => indSubquotBil h N c z x)
  apply subquotOf_congr
  dsimp only [r]
  rw [ψw_blockPassWord_eq_quadPerm h q]

end Categorification.KLR.KLRAlgebra
