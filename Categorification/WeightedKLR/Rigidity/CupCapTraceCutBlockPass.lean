/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Filtration
import Categorification.TypeA.Inversions

/-!
# Moving the first red strand together with the cap window

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. In the leading
Mackey term, the head strands leaving the window cross the first red strand of the tail.
Passing each head strand under the window and then across that red strand gives the
same diagram as passing all head strands under the window first and then across the red.
-/

namespace Categorification.KLR.KLRAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}

/-- The crossing word which sends each of the `d` strands starting at `p` across the
adjacent block of `n` strands to their right, starting with the rightmost strand. -/
def blockPassWord (p d n : ℕ) : List ℕ :=
  (List.range' p d).flatMap fun q => (List.range' q n).reverse

private theorem blockPassWord_succ (p d n : ℕ) :
    blockPassWord p (d + 1) n = blockPassWord p d n ++ (List.range' (p + d) n).reverse := by
  simp only [blockPassWord, List.range'_1_concat (s := p) (n := d), List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem crossing_lt_of_mem_blockPassWord {p d n r : ℕ}
    (hr : r ∈ blockPassWord p d n) : r + 1 < p + d + n := by
  obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hr
  rw [List.mem_range'_1] at hq
  rw [List.mem_reverse, List.mem_range'_1] at hr
  omega

/-- Splitting off the rightmost strand of the block gives exactly the same crossing diagram.
This compares the passages across the window and first red strand with their two successive
block crossings in the leading Mackey term of Webster v3, Lemma 7.19. -/
theorem ψw_blockPassWord_succ (p d n : ℕ) :
    (ψw (blockPassWord p d (n + 1)) : KLRAlgebra k Q ν) =
      ψw (List.range' (p + n) d) * ψw (blockPassWord p d n) := by
  induction d with
  | zero => simp [blockPassWord]
  | succ d ih =>
    have hcomm : ∀ L : List ℕ, (∀ i ∈ L, i + 1 < p + d + n) →
        (ψw L : KLRAlgebra k Q ν) * ψ (p + d + n) =
          ψ (p + d + n) * ψw L := by
      intro L hL
      induction L with
      | nil => simp
      | cons i L ihL =>
        rw [ψw_cons, mul_assoc, ihL (fun r hr => hL r (List.mem_cons_of_mem _ hr)),
          ← mul_assoc, ψ_mul_ψ _ _ (hL i (by simp)), mul_assoc]
    rw [blockPassWord_succ p d (n + 1), blockPassWord_succ p d n, ψw_append, ψw_append, ih,
      List.range'_1_concat (s := p + d) (n := n), List.reverse_append, List.reverse_singleton,
      List.singleton_append, ψw_cons, List.range'_1_concat (s := p + n) (n := d), ψw_append,
      ψw_cons, ψw_nil, mul_one, show p + n + d = p + d + n by omega]
    rw [mul_assoc, ← mul_assoc (ψw (blockPassWord p d n)), hcomm _ (fun _ => crossing_lt_of_mem_blockPassWord),
      mul_assoc, mul_assoc]


open Equiv TypeA

private theorem wordProd_reverseRange_val {m : ℕ} (p n : ℕ) (h : p + n < m) (x : Fin m) :
    (wordProd m (List.range' p n).reverse x).val =
      if x.val = p then p + n else if p < x.val ∧ x.val ≤ p + n then x.val - 1 else x.val := by
  induction n with
  | zero =>
    simp only [List.range'_zero, List.reverse_nil, wordProd_nil, Perm.one_apply, Nat.add_zero]
    split_ifs <;> omega
  | succ n ih =>
    rw [List.range'_1_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      wordProd_cons, Perm.mul_apply, sadj_val_of_lt (by omega), ih (by omega)]
    unfold swapNat
    split_ifs <;> omega

/-- The permutation of the passage word exchanges the two consecutive blocks. -/
theorem wordProd_blockPassWord_val {m : ℕ} (p d n : ℕ) (h : p + d + n ≤ m) (x : Fin m) :
    (wordProd m (blockPassWord p d n) x).val =
      if p ≤ x.val ∧ x.val < p + d then x.val + n
      else if p + d ≤ x.val ∧ x.val < p + d + n then x.val - d else x.val := by
  induction d generalizing x with
  | zero =>
    simp only [blockPassWord, List.range'_zero, List.flatMap_nil, wordProd_nil, Perm.one_apply,
      Nat.add_zero, Nat.sub_zero]
    split_ifs <;> omega
  | succ d ih =>
    rw [blockPassWord_succ, wordProd_append, Perm.mul_apply, ih (by omega) _,
      wordProd_reverseRange_val _ _ (by omega)]
    split_ifs <;> omega

theorem blockPassWord_length (p d n : ℕ) : (blockPassWord p d n).length = d * n := by
  induction d with
  | zero => simp [blockPassWord]
  | succ d ih =>
    rw [blockPassWord_succ, List.length_append, ih, List.length_reverse, List.length_range',
      Nat.add_mul, one_mul]

private theorem card_finset_filter_interval {m : ℕ} (p n : ℕ) (h : p + n ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter fun x => p ≤ x.val ∧ x.val < p + n).card = n := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m)).filter (fun x => x.val < p + n)) (fun x => p ≤ x.val)
  have hlo :
      ((Finset.univ : Finset (Fin m)).filter (fun x => x.val < p + n)).filter
          (fun x => ¬ p ≤ x.val) =
        (Finset.univ : Finset (Fin m)).filter (fun x => x.val < p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hlo, Finset.filter_filter, Fin.card_filter_val_lt, Fin.card_filter_val_lt] at hsum
  simpa only [and_comm] using (show
    ((Finset.univ : Finset (Fin m)).filter fun x => x.val < p + n ∧ p ≤ x.val).card = n by omega)

/-- The word for exchanging the two consecutive blocks is reduced. -/
theorem isReduced_blockPassWord {m : ℕ} (p d n : ℕ) (h : p + d + n ≤ m) :
    IsReduced m (blockPassWord p d n) := by
  refine ⟨fun _ hy => (crossing_lt_of_mem_blockPassWord hy).trans_le h, ?_⟩
  have hset :
      invSet m (wordProd m (blockPassWord p d n)) =
        ((Finset.univ : Finset (Fin m)).filter fun x => p ≤ x.val ∧ x.val < p + d) ×ˢ
          ((Finset.univ : Finset (Fin m)).filter fun x => p + d ≤ x.val ∧ x.val < p + d + n) := by
    ext ⟨a, b⟩
    simp only [mem_invSet, Fin.lt_def, wordProd_blockPassWord_val p d n h, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  rw [blockPassWord_length, length_eq_invCount, invCount, hset, Finset.card_product,
    card_finset_filter_interval p d (by omega), card_finset_filter_interval (p+d) n h]

end Categorification.KLR.KLRAlgebra
