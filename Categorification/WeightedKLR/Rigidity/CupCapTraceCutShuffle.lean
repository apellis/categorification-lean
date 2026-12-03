/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Crystal.IndDecomp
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

namespace Categorification.TypeA

open Equiv

variable {n n' m : ℕ} (h : n + n' = m)

/-- A shuffle fixes every position before the first preimage of its right block. -/
theorem IsShuffle.fixed_prefix_of_firstRight {u : Perm (Fin m)} (hu : IsShuffle h u)
    {p : ℕ} (hd : 0 < n')
    (hfirst : (u⁻¹ (blockEquiv h (.inr ⟨0, hd⟩))).val = p) :
    p ≤ n ∧ ∀ x : Fin m, x.val < p → u x = x := by
  have hinv (x : Fin m) : u⁻¹ (u x) = x := u.symm_apply_apply x
  have hp : p < m := hfirst ▸ (u⁻¹ (blockEquiv h (.inr ⟨0, hd⟩))).isLt
  have hleft (x : Fin m) (hx : x.val < p) : (u x).val < n := by
    obtain ⟨a | b, hab⟩ := (blockEquiv h).surjective (u x)
    · rw [← hab, blockEquiv_inl_val]
      exact a.isLt
    · have hb := hu.2.monotone (show (⟨0, hd⟩ : Fin n') ≤ b from Nat.zero_le _)
      change u⁻¹ (blockEquiv h (.inr ⟨0, hd⟩)) ≤ u⁻¹ (blockEquiv h (.inr b)) at hb
      rw [hab, hinv] at hb
      change (u⁻¹ (blockEquiv h (.inr ⟨0, hd⟩))).val ≤ x.val at hb
      omega
  have hall (r : ℕ) : ∀ x : Fin m, x.val = r → x.val < p → u x = x := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x hxr hx
      have hl : x.val ≤ (u x).val := by
        by_contra! hlt
        have hf := ih (u x).val (by omega) (u x) rfl (by omega)
        exact (ne_of_lt hlt) (congrArg Fin.val (u.injective hf))
      apply Fin.ext
      apply le_antisymm _ hl
      by_contra! hlt
      have hux := hleft x hx
      let a : Fin n := ⟨x.val, by omega⟩
      let b : Fin n := ⟨(u x).val, hux⟩
      have hab := hu.1 (show a < b from hlt)
      change u⁻¹ (blockEquiv h (.inl a)) < u⁻¹ (blockEquiv h (.inl b)) at hab
      rw [show blockEquiv h (.inl a) = x from Fin.ext rfl,
        show blockEquiv h (.inl b) = u x from Fin.ext rfl, hinv] at hab
      have hi : (u⁻¹ x).val < x.val := hab
      have hf := ih (u⁻¹ x).val (by omega) (u⁻¹ x) rfl (by omega)
      have he : x = u⁻¹ x := (u.apply_symm_apply x).symm.trans hf
      exact (ne_of_lt hi) (congrArg Fin.val he.symm)
  refine ⟨?_, fun x => hall x.val x rfl⟩
  by_contra! hp'
  let x : Fin m := ⟨n, by omega⟩
  have hx : x.val < p := hp'
  have hl := hleft x hx
  rw [hall x.val x rfl hx] at hl
  exact (lt_irrefl n) hl

private theorem exists_blockPerm_one_of_fixed_prefix {p r m : ℕ} (hm : p + r = m)
    (u : Perm (Fin m)) (hu : ∀ x : Fin m, x.val < p → u x = x) :
    ∃ v : Perm (Fin r), u = blockPerm hm 1 v := by
  let pos : Fin r → Fin m := fun b => blockEquiv hm (.inr b)
  have hpos (b : Fin r) : p ≤ (u (pos b)).val := by
    by_contra! hlt
    have he := u.injective (hu (u (pos b)) hlt)
    have hv := congrArg Fin.val he
    change (u (pos b)).val = p + b.val at hv
    omega
  let f : Fin r → Fin r := fun b =>
    ⟨(u (pos b)).val - p, by have := (u (pos b)).isLt; have := hpos b; omega⟩
  have hf (b : Fin r) : pos (f b) = u (pos b) := by
    apply Fin.ext
    change p + ((u (pos b)).val - p) = (u (pos b)).val
    exact Nat.add_sub_of_le (hpos b)
  have hi : Function.Injective f := by
    intro b b' e
    have he := u.injective ((hf b).symm.trans ((congrArg pos e).trans (hf b')))
    exact Sum.inr.inj ((blockEquiv hm).injective he)
  let v := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi)
  refine ⟨v, Equiv.ext fun x => ?_⟩
  obtain ⟨a | b, rfl⟩ := (blockEquiv hm).surjective x
  · rw [hu _ a.isLt, blockPerm_inl, Perm.one_apply]
  · rw [blockPerm_inr]
    exact (hf b).symm

/-- A shuffle restricts past the fixed prefix preceding the first preimage of the
right block. The remaining shuffle moves the first right strand to position zero.
This is the shuffle step in the leading-generator calculation for Webster,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19. -/
theorem IsShuffle.factor_of_firstRight {u : Perm (Fin m)} (hu : IsShuffle h u)
    {p : ℕ} (hd : 0 < n')
    (hfirst : (u⁻¹ (blockEquiv h (.inr ⟨0, hd⟩))).val = p) :
    ∃ (hle : p ≤ n) (v : Perm (Fin ((n - p) + n'))),
      IsShuffle (rfl : (n - p) + n' = (n - p) + n') v ∧
      u = blockPerm (by omega : p + ((n - p) + n') = m) 1 v ∧
      (v⁻¹ (blockEquiv (rfl : (n - p) + n' = (n - p) + n') (.inr ⟨0, hd⟩))).val = 0 := by
  obtain ⟨hle, hfix⟩ := hu.fixed_prefix_of_firstRight h hd hfirst
  let hm : p + ((n - p) + n') = m := by omega
  obtain ⟨v, hv⟩ := exists_blockPerm_one_of_fixed_prefix hm u hfix
  let hs : (n - p) + n' = (n - p) + n' := rfl
  have hl (a : Fin (n - p)) : blockEquiv h (.inl ⟨p + a.val, by have := a.isLt; omega⟩) =
      blockEquiv hm (.inr (blockEquiv hs (.inl a))) := by
    apply Fin.ext
    simp only [blockEquiv_inl_val, blockEquiv_inr_val]
  have hr (b : Fin n') : blockEquiv h (.inr b) =
      blockEquiv hm (.inr (blockEquiv hs (.inr b))) := by
    apply Fin.ext
    simp only [blockEquiv_inr_val]
    omega
  refine ⟨hle, v, ⟨?_, ?_⟩, hv, ?_⟩
  · intro a b hab
    have ha := hu.1 (show (⟨p + a.val, by have := a.isLt; omega⟩ : Fin n) <
        ⟨p + b.val, by have := b.isLt; omega⟩ from Nat.add_lt_add_left hab p)
    change u⁻¹ (blockEquiv h (.inl ⟨p + a.val, by have := a.isLt; omega⟩)) <
      u⁻¹ (blockEquiv h (.inl ⟨p + b.val, by have := b.isLt; omega⟩)) at ha
    rw [hl a, hl b, hv, blockPerm_inv, blockPerm_inr, blockPerm_inr] at ha
    exact (blockEquiv_inr_lt_inr hm).1 ha
  · intro a b hab
    have ha := hu.2 hab
    change u⁻¹ (blockEquiv h (.inr a)) < u⁻¹ (blockEquiv h (.inr b)) at ha
    rw [hr a, hr b, hv, blockPerm_inv, blockPerm_inr, blockPerm_inr] at ha
    exact (blockEquiv_inr_lt_inr hm).1 ha
  · rw [hr, hv, blockPerm_inv, blockPerm_inr, blockEquiv_inr_val] at hfirst
    omega

end Categorification.TypeA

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

/-- The reversed KLR lift of a shuffle fixing a prefix is the shifted reduced
lift of its inverse on the suffix. -/
theorem ψw_shufWord_reverse_eq_shiftWord_of_blockPerm {ν' : Multiset I}
    {p : ℕ} {v : Perm (Fin ((ν.card - p) + ν'.card))}
    (u : Shuffle (Seq.card_add' ν ν'))
    (hp : p + ((ν.card - p) + ν'.card) = (ν + ν').card)
    (hu : u.1 = blockPerm hp 1 v) :
    (ψw (shufWord u).reverse : KLRAlgebra k Q (ν + ν')) =
      ψw (shiftWord p (canWord ((ν.card - p) + ν'.card) v⁻¹)) := by
  let σ := shiftWord p (canWord ((ν.card - p) + ν'.card) v⁻¹)
  have hv := validWord_canWord ((ν.card - p) + ν'.card) v⁻¹
  have hprod : wordProd (ν + ν').card σ = u.1⁻¹ := by
    dsimp only [σ]
    rw [wordProd_shiftWord hp hv, wordProd_canWord, hu, blockPerm_inv, inv_one]
  have hred : IsReduced (ν + ν').card σ := by
    refine ⟨hv.shiftWord hp, ?_⟩
    dsimp only [σ]
    rw [wordProd_shiftWord hp hv, wordProd_canWord, length_blockPerm, length_one,
      zero_add, length_shiftWord, length_canWord]
  have hrev : IsReduced (ν + ν').card σ.reverse :=
    ⟨validWord_reverse.2 hred.validWord,
      by rw [List.length_reverse, wordProd_reverse, length_inv]; exact hred.2⟩
  have hcomp : (ψw (shufWord u) : KLRAlgebra k Q (ν + ν')) = ψw σ.reverse :=
    ψw_eq_of_isReduced_isShuffle (shufWord_spec u).1 hrev
      (by rw [(shufWord_spec u).2, wordProd_reverse, hprod, inv_inv])
      (by rw [(shufWord_spec u).2]; exact u.2)
  simpa only [hflip_ψw, List.reverse_reverse, σ] using congrArg hflip hcomp

end Categorification.KLR.KLRAlgebra
