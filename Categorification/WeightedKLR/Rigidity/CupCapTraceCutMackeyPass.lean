/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeyIndAssoc
import Categorification.KLR.Reindex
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

/-- Relabelling the colours of a loading and recasting its weight preserve the
action of the same crossing word on positions. -/
theorem seqCast_map_wordProd_smul {J : Type*} (f : I → J)
    {μ : Multiset I} {μ' : Multiset J} (h : μ.map f = μ') (s : Seq μ) (σ : List ℕ) :
    seqCast h (Seq.map f (wordProd μ.card σ • s)) =
      wordProd μ'.card σ • seqCast h (Seq.map f s) := by
  have hc : μ.card = μ'.card := (Multiset.card_map f μ).symm.trans (congrArg Multiset.card h)
  have hperm {a b : ℕ} (he : a = b) (x : Fin b) :
      Fin.cast he.symm ((wordProd b σ)⁻¹ x) =
        (wordProd a σ)⁻¹ (Fin.cast he.symm x) := by
    cases he
    rfl
  apply Subtype.ext
  funext x
  rw [seqCast_apply, Seq.smul_apply, seqCast_apply]
  change f ((wordProd μ.card σ • s).1 (Fin.cast hc.symm x)) =
    f (s.1 (Fin.cast hc.symm ((wordProd μ'.card σ)⁻¹ x)))
  rw [Seq.smul_apply, hperm hc]
  rfl

/-- Relabelling does not depend on a preliminary cast of the source weight. -/
theorem seqCast_map_seqCast_eq {J : Type*} (f : I → J)
    {μ μ' : Multiset I} {ω : Multiset J} (h : μ = μ')
    (h₁ : μ'.map f = ω) (h₂ : μ.map f = ω) (s : Seq μ) :
    seqCast h₁ (Seq.map f (seqCast h s)) = seqCast h₂ (Seq.map f s) := by
  cases h
  rfl

/-- Two successive weight casts of a loading equal the direct cast. -/
theorem seqCast_seqCast_eq {μ μ' ω : Multiset I} (h₁ : μ = μ') (h₂ : μ' = ω)
    (h₃ : μ = ω) (s : Seq μ) : seqCast h₂ (seqCast h₁ s) = seqCast h₃ s := by
  cases h₁
  cases h₂
  rfl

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

/-- A crossing word acts on positions independently of a cast of the weight. -/
theorem seqCast_wordProd_smul {μ μ' : Multiset I} (h : μ = μ')
    (s : Seq μ) (ρ : List ℕ) :
    seqCast h (wordProd μ.card ρ • s) = wordProd μ'.card ρ • seqCast h s := by
  cases h
  rfl

/-- The two top pieces of an inverse cut loading supported in the zero
Mackey layer are recovered from the four bottom pieces. -/
theorem suffixShuffle_top_pieces_of_inverse_loading (h : ν'' + ν''' = ν + ν')
    (q : MackeyQuad ν ν' ν'' ν''') (hβ : q.β = 0)
    (a : Seq q.α) (b : Seq q.β) (g : Seq q.γ) (d : Seq q.δ)
    (ρ : List ℕ) (hρ : ValidWord ν'.card ρ) (i : Seq ν) (j : Seq ν')
    (hinv : (wordProd (ν'' + ν''').card (shiftWord ν.card ρ))⁻¹ •
      seqCast h.symm (i.append j) =
      (seqCast q.h₃ (a.append g)).append (seqCast q.h₄ (b.append d))) :
    i = seqCast q.h₁ (a.append b) ∧
      j = wordProd ν'.card ρ • seqCast q.h₂ (g.append d) := by
  have hpass : blockPassWord q.α.card q.γ.card q.β.card = [] := by
    simp [hβ, blockPassWord]
  have hmove := wordProd_suffix_blockPass_smul h q a b g d ρ hρ
  rw [hpass, List.append_nil, ← hinv, smul_inv_smul] at hmove
  exact Seq.append_inj.1 (seqCast_injective h.symm hmove)

/-- Once the two top pieces have been identified, the inverse loading of the
loaded plus word is the four-piece bottom loading of the plus Mackey datum. -/
theorem wordProd_suffix_blockPass_inv_smul (h : ν'' + ν''' = ν + ν')
    (q : MackeyQuad ν ν' ν'' ν''') (a : Seq q.α) (b : Seq q.β)
    (g : Seq q.γ) (d : Seq q.δ) (ρ : List ℕ) (hρ : ValidWord ν'.card ρ)
    (i : Seq ν) (j : Seq ν') (l : Seq (ν'' + ν'''))
    (hload : seqCast h.symm (i.append j) = l)
    (hi : i = seqCast q.h₁ (a.append b))
    (hj : j = wordProd ν'.card ρ • seqCast q.h₂ (g.append d)) :
    (wordProd (ν'' + ν''').card
      (shiftWord ν.card ρ ++ blockPassWord q.α.card q.γ.card q.β.card))⁻¹ • l =
      (seqCast q.h₃ (a.append g)).append (seqCast q.h₄ (b.append d)) := by
  have hm := wordProd_suffix_blockPass_smul h q a b g d ρ hρ
  rw [← hi, ← hj, hload] at hm
  rw [← hm, inv_smul_smul]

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
