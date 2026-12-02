/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Filtration
import Categorification.TypeA.Matsumoto
import Categorification.TypeA.Parabolic
import Categorification.TypeA.WeakOrder

/-!
# Reduced KLR lifts of two-block shuffles

For the leading Mackey comparison in Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19,
the window and the tail can be treated as a single block when comparing the two crossing
words of the strands leaving the head block. For a two-block shuffle their reduced lifts in
the KLR algebra agree by commutation of distant crossings.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open Equiv TypeA

private theorem length_wordProd_append_eq {m : ℕ} {ρ σ : List ℕ}
    (h : IsReduced m (ρ ++ σ)) :
    length m (wordProd m ρ) + length m (wordProd m σ) =
      length m (wordProd m (ρ ++ σ)) := by
  have hv := validWord_append.1 h.validWord
  have hρ := length_wordProd_le hv.1
  have hσ := length_wordProd_le hv.2
  have hprod := length_mul_le (wordProd m ρ) (wordProd m σ)
  rw [← wordProd_append] at hprod
  have hlen := h.length_eq
  rw [List.length_append] at hlen
  omega

private theorem reduced_prefix {m : ℕ} {ρ σ : List ℕ}
    (h : IsReduced m (ρ ++ σ)) : IsReduced m ρ := by
  have hv := validWord_append.1 h.validWord
  have hadd := length_wordProd_append_eq h
  have hσ := length_wordProd_le hv.2
  have hlen := h.length_eq
  rw [List.length_append] at hlen
  refine (isReduced_iff_length_le hv.1).2 ?_
  omega

private theorem right_descent_of_reduced_append {m : ℕ} {ρ : List ℕ} {p : ℕ}
    (h : IsReduced m (ρ ++ [p])) :
    ∃ hp : p + 1 < m, wordProd m (ρ ++ [p]) ⟨p + 1, hp⟩ <
      wordProd m (ρ ++ [p]) ⟨p, by omega⟩ := by
  have hp := h.validWord p (by simp)
  let w := wordProd m ρ
  have hlen := h.length_eq
  rw [List.length_append, List.length_singleton, (reduced_prefix h).length_eq,
    wordProd_append, wordProd_singleton] at hlen
  have hdesc : w ⟨p, by omega⟩ < w ⟨p + 1, hp⟩ := by
    by_contra! hle
    have hgt : w ⟨p + 1, hp⟩ < w ⟨p, by omega⟩ :=
      lt_of_le_of_ne hle (w.injective.ne (by simp [Fin.ext_iff]))
    have hdec := length_mul_sadj_of_gt hp hgt
    change length m w + 1 = length m (w * sadj m p) at hlen
    omega
  exact ⟨hp, by
    simpa only [wordProd_append, wordProd_singleton, Perm.mul_apply, sadj_apply_left hp,
      sadj_apply_right hp] using hdesc⟩

private theorem shuffle_invSet_crosses {m n r : ℕ} {h : n + r = m}
    {w : Perm (Fin m)} (hw : IsShuffle h w) {a b : Fin m}
    (hinv : (a, b) ∈ invSet m w⁻¹) : a.val < n ∧ n ≤ b.val := by
  obtain ⟨hab, hba⟩ := mem_invSet.1 hinv
  obtain ⟨a, rfl⟩ := (blockEquiv h).surjective a
  obtain ⟨b, rfl⟩ := (blockEquiv h).surjective b
  rcases a with a | a <;> rcases b with b | b
  · exact False.elim (lt_asymm hba (hw.1 ((blockEquiv_inl_lt_inl h).1 hab)))
  · simp
  · exact False.elim (not_blockEquiv_inr_lt_inl h b a hab)
  · exact False.elim (lt_asymm hba (hw.2 ((blockEquiv_inr_lt_inr h).1 hab)))

private theorem right_descents_not_adjacent {m n r : ℕ} {h : n + r = m}
    {u w : Perm (Fin m)} (hw : IsShuffle h w)
    (hsub : invSet m u⁻¹ ⊆ invSet m w⁻¹) {p : ℕ} (hp : p + 2 < m)
    (ha : u ⟨p + 1, by omega⟩ < u ⟨p, by omega⟩)
    (hb : u ⟨p + 2, hp⟩ < u ⟨p + 1, by omega⟩) : False := by
  have h₁ := shuffle_invSet_crosses hw
    (hsub (mem_invSet.2 ⟨ha, by simp [Fin.lt_def]⟩ :
      (u ⟨p + 1, by omega⟩, u ⟨p, by omega⟩) ∈ invSet m u⁻¹))
  have h₂ := shuffle_invSet_crosses hw
    (hsub (mem_invSet.2 ⟨hb, by simp [Fin.lt_def]⟩ :
      (u ⟨p + 2, hp⟩, u ⟨p + 1, by omega⟩) ∈ invSet m u⁻¹))
  exact (not_lt_of_ge h₂.2) h₁.1

private theorem no_braid_in_shuffle_word {m n r : ℕ} {h : n + r = m}
    {α β : List ℕ} {p : ℕ} (hred : IsReduced m (α ++ [p, p + 1, p] ++ β))
    (hsh : IsShuffle h (wordProd m (α ++ [p, p + 1, p] ++ β))) : False := by
  have hα : IsReduced m (α ++ [p, p + 1, p]) := reduced_prefix hred
  have hbraid : BraidEquiv (α ++ [p, p + 1, p]) (α ++ [p + 1, p, p + 1]) := by
    simpa only [List.append_nil] using braidEquiv_braid α [] p
  have hα' := hbraid.isReduced_iff.1 hα
  have hab := length_wordProd_append_eq hred
  have hsub : invSet m (wordProd m (α ++ [p, p + 1, p]))⁻¹ ⊆
      invSet m (wordProd m (α ++ [p, p + 1, p] ++ β))⁻¹ := by
    have hprod : (wordProd m (α ++ [p, p + 1, p] ++ β))⁻¹ =
        (wordProd m β)⁻¹ * (wordProd m (α ++ [p, p + 1, p]))⁻¹ := by
      rw [wordProd_append, mul_inv_rev]
    rw [hprod]
    apply invSet_subset_of_length_add
    rw [← hprod, length_inv, length_inv, length_inv, add_comm]
    exact hab
  obtain ⟨_, hd⟩ := right_descent_of_reduced_append
    (ρ := α ++ [p, p + 1]) (p := p) (by simpa only [List.append_assoc, List.cons_append,
      List.nil_append] using hα)
  obtain ⟨hp, hd'⟩ := right_descent_of_reduced_append
    (ρ := α ++ [p + 1, p]) (p := p + 1) (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hα')
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hd hd'
  have he := hbraid.wordProd_eq hα.validWord
  rw [← he] at hd'
  exact right_descents_not_adjacent hsh hsub hp hd hd'

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

private theorem ψw_eq_of_braidEquiv_isShuffle {n r : ℕ} {h : n + r = ν.card}
    {ρ σ : List ℕ} (he : BraidEquiv ρ σ) (hρ : IsReduced ν.card ρ)
    (hsh : IsShuffle h (wordProd ν.card ρ)) :
    (ψw ρ : KLRAlgebra k Q ν) = ψw σ := by
  induction he with
  | rel _ _ hStep =>
    cases hStep with
    | comm α β hlt =>
      simp only [ψw_append, ψw_cons, ψw_nil, mul_one, ψ_mul_ψ _ _ hlt]
    | braid α β p => exact False.elim (no_braid_in_shuffle_word hρ hsh)
  | refl => rfl
  | symm ρ σ he ih =>
    have hσ := (BraidEquiv.isReduced_iff he).2 hρ
    exact (ih hσ ((BraidEquiv.wordProd_eq he hσ.validWord).symm ▸ hsh)).symm
  | trans ρ σ τ he₁ _ ih₁ ih₂ =>
    exact (ih₁ hρ hsh).trans
      (ih₂ ((BraidEquiv.isReduced_iff he₁).1 hρ)
        (BraidEquiv.wordProd_eq he₁ hρ.validWord ▸ hsh))

/-- The KLR lift of a two-block shuffle is independent of its reduced word. -/
theorem ψw_eq_of_isReduced_isShuffle {n r : ℕ} {h : n + r = ν.card}
    {ρ σ : List ℕ} (hρ : IsReduced ν.card ρ) (hσ : IsReduced ν.card σ)
    (hw : wordProd ν.card ρ = wordProd ν.card σ) (hsh : IsShuffle h (wordProd ν.card ρ)) :
    (ψw ρ : KLRAlgebra k Q ν) = ψw σ :=
  ψw_eq_of_braidEquiv_isShuffle (braidEquiv_of_isReduced hρ hσ hw) hρ hsh

end Categorification.KLR.KLRAlgebra
