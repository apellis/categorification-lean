/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicCornerDimension

/-!
# Hu–Shi polynomials for orthogonal sets of colours

Hu–Shi, arXiv:2108.05508v5, Theorem 1.1 computes the graded dimension of a cyclotomic sequence
corner `e(𝐬) R^Λ(β) e(𝐭)` as the Laurent polynomial `huShiPolynomial C Λ 𝐬 𝐭`. When the colours
split into two classes, given by `p : I → Bool`, with `A C x y = 0` for colours of different
classes, the recursion defining that polynomial never pairs a letter of one class with a letter of
the other. The polynomial is then the product of the polynomials of the two subwords of each class
(`huShiPolynomial_eq_mul_filter`), and for a colouring with orthogonal colour classes it is the
product over the classes (`huShiPolynomial_eq_prod_filter`). Relabelling the colours along an
injective map preserving the Cartan integers does not change it (`huShiPolynomial_map`). At `q = 1`
it is the dimension of the corner (`finrank_corner_eq_evalOne`).

This is the dimension input for Webster, arXiv:1309.3796v3, Corollary 5.27, where the colours of
the different copies of `g` in `g^{⊕n}` are orthogonal.
-/

noncomputable section
namespace Categorification.KLR.CycKLR
open QuantumGroup QuantumGroup.UDot LieLean.QuantumGroup

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} (Λ : I → ℕ) (p : I → Bool)

local notation "LP" => LaurentPolynomial ℤ

omit [DecidableEq I] in
/-- A marked position of a word splits it into prefix, label and suffix. -/
theorem append_of_mem_markedWords {t : List I} {z : List I × I × List I}
    (hz : z ∈ markedWords t) : z.1 ++ z.2.1 :: z.2.2 = t := by
  induction t generalizing z with
  | nil => simp [markedWords] at hz
  | cons a t ih =>
    simp only [markedWords, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨y, hy, rfl⟩
    · rfl
    · simp [ih hy]

/-- Marking a letter of the class `p` in a word is marking it in the subword of that class. -/
theorem sum_markedWords_filter {R : Type*} [AddCommMonoid R] {i : I} (hi : p i = true)
    (t : List I) (g : List I → List I → R) :
    ((markedWords t).map fun z =>
        if i = z.2.1 then g (z.1.filter p) ((z.1 ++ z.2.2).filter p) else 0).sum =
      ((markedWords (t.filter p)).map fun z =>
        if i = z.2.1 then g z.1 (z.1 ++ z.2.2) else 0).sum := by
  induction t generalizing g with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha]
      simp only [markedWords, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        List.filter_nil, List.nil_append, List.cons_append, List.filter_cons_of_pos ha]
      congr 1
      exact ih fun x y => g (a :: x) (a :: y)
    · rw [List.filter_cons_of_neg ha]
      simp only [markedWords, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        List.nil_append, List.cons_append, List.filter_cons_of_neg ha]
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [ite_eq_right hne, zero_add]
      exact ih g

omit [DecidableEq I] in
/-- The coroot pairing of a letter of the class `p` only sees the letters of that class. -/
theorem prefixPair_filter (hA : ∀ x y, p x ≠ p y → A C x y = 0) (i : I) (l : List I) :
    prefixPair C Λ i l = prefixPair C Λ i (l.filter fun x => p x == p i) := by
  unfold prefixPair
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a = p i
    · rw [List.filter_cons_of_pos (by simp [h])]
      simp [ih]
    · rw [List.filter_cons_of_neg (by simp [h])]
      simp [ih, hA i a (Ne.symm h)]

omit [DecidableEq I] in
private theorem filter_beq_of_true {i : I} (hi : p i = true) (l : List I) :
    l.filter (fun x => p x == p i) = l.filter p := by
  congr 1; funext x; rw [hi]; cases p x <;> rfl

private theorem fromRight_nil (t : List I) :
    huShiFromRight C Λ [] t = huShiFromRight C Λ [] (t.filter p) *
      huShiFromRight C Λ [] (t.filter fun x => !p x) := by
  simp only [huShiFromRight]
  cases t with
  | nil => simp
  | cons a t =>
    cases h : p a <;> simp [h]

private theorem fromRight_cons (hA : ∀ x y, p x ≠ p y → A C x y = 0) {i : I} (hi : p i = true)
    (rs : List I)
    (ih : ∀ t, huShiFromRight C Λ rs t = huShiFromRight C Λ (rs.filter p) (t.filter p) *
      huShiFromRight C Λ (rs.filter fun x => !p x) (t.filter fun x => !p x)) (t : List I) :
    huShiFromRight C Λ (i :: rs) t = huShiFromRight C Λ ((i :: rs).filter p) (t.filter p) *
      huShiFromRight C Λ ((i :: rs).filter fun x => !p x) (t.filter fun x => !p x) := by
  have hni : (!p i) = false := by simp [hi]
  rw [List.filter_cons_of_pos hi, List.filter_cons_of_neg (by simp [hi])]
  simp only [huShiFromRight]
  set H := huShiFromRight C Λ (rs.filter fun x => !p x) (t.filter fun x => !p x)
  have hterm : ∀ z ∈ markedWords t,
      (if i = z.2.1 then qIntU (qUnitLP ^ di C i) (prefixPair C Λ i z.1) *
        huShiFromRight C Λ rs (z.1 ++ z.2.2) else 0) =
      (if i = z.2.1 then qIntU (qUnitLP ^ di C i) (prefixPair C Λ i (z.1.filter p)) *
        huShiFromRight C Λ (rs.filter p) ((z.1 ++ z.2.2).filter p) else 0) * H := by
    intro z hz
    split_ifs with h
    · have ht := append_of_mem_markedWords hz
      have hrest : (z.1 ++ z.2.2).filter (fun x => !p x) = t.filter fun x => !p x := by
        rw [← ht, List.filter_append, List.filter_append,
          List.filter_cons_of_neg (by simp [← h, hi])]
      rw [ih, hrest, prefixPair_filter Λ p hA i, filter_beq_of_true p hi, mul_assoc]
    · rw [zero_mul]
  rw [List.map_congr_left hterm, List.sum_map_mul_right, sum_markedWords_filter p hi t
    (fun x y => qIntU (qUnitLP ^ di C i) (prefixPair C Λ i x) *
      huShiFromRight C Λ (rs.filter p) y)]
  rw [prefixPair_filter Λ p hA i rs.reverse, filter_beq_of_true p hi, List.filter_reverse]
  ring

/-- **Hu–Shi polynomials factor over orthogonal classes of colours**, in the right-to-left form
used to define `huShiPolynomial`. -/
theorem huShiFromRight_eq_mul_filter (hA : ∀ x y, p x ≠ p y → A C x y = 0) (rs t : List I) :
    huShiFromRight C Λ rs t = huShiFromRight C Λ (rs.filter p) (t.filter p) *
      huShiFromRight C Λ (rs.filter fun x => !p x) (t.filter fun x => !p x) := by
  induction rs generalizing t with
  | nil => exact fromRight_nil Λ p t
  | cons i rs ih =>
    cases hi : p i
    · have hA' : ∀ x y, (!p x) ≠ (!p y) → A C x y = 0 := fun x y h =>
        hA x y fun h' => h (by rw [h'])
      have ih' : ∀ t, huShiFromRight C Λ rs t =
          huShiFromRight C Λ (rs.filter fun x => !p x) (t.filter fun x => !p x) *
          huShiFromRight C Λ (rs.filter fun x => !!p x) (t.filter fun x => !!p x) := by
        intro t; simp only [Bool.not_not]; rw [mul_comm]; exact ih t
      have h := fromRight_cons Λ (fun x => !p x) hA' (i := i) (by simp [hi]) rs ih' t
      simp only [Bool.not_not] at h
      rw [h, mul_comm]
    · exact fromRight_cons Λ p hA hi rs ih t

/-- **Hu–Shi polynomials factor over orthogonal classes of colours.** If `A C x y = 0` whenever
`x` and `y` lie in different classes of `p`, the Hu–Shi polynomial of two words (Hu–Shi,
arXiv:2108.05508v5, Theorem 1.1) is the product of those of their subwords in each class. -/
theorem huShiPolynomial_eq_mul_filter (hA : ∀ x y, p x ≠ p y → A C x y = 0) (s t : List I) :
    huShiPolynomial C Λ s t = huShiPolynomial C Λ (s.filter p) (t.filter p) *
      huShiPolynomial C Λ (s.filter fun x => !p x) (t.filter fun x => !p x) := by
  simp only [huShiPolynomial, ← List.filter_reverse]
  exact huShiFromRight_eq_mul_filter Λ p hA s.reverse t

/-- Hu–Shi polynomials of the empty words. -/
theorem huShiPolynomial_nil : huShiPolynomial C Λ [] [] = 1 := by
  simp [huShiPolynomial, huShiFromRight]

/-- **Hu–Shi polynomials factor over a colouring with orthogonal colour classes.** If
`A C x y = 0` whenever `c x ≠ c y`, the Hu–Shi polynomial (Hu–Shi, arXiv:2108.05508v5,
Theorem 1.1) of two words is the product over the colour classes of those of their subwords. -/
theorem huShiPolynomial_eq_prod_filter {κ : Type*} [Fintype κ] [DecidableEq κ] (c : I → κ)
    (hA : ∀ x y, c x ≠ c y → A C x y = 0) (s t : List I) :
    huShiPolynomial C Λ s t =
      ∏ a, huShiPolynomial C Λ (s.filter fun x => c x = a) (t.filter fun x => c x = a) := by
  have key : ∀ S : Finset κ, huShiPolynomial C Λ (s.filter fun x => c x ∈ S)
      (t.filter fun x => c x ∈ S) =
      ∏ a ∈ S, huShiPolynomial C Λ (s.filter fun x => c x = a) (t.filter fun x => c x = a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [huShiPolynomial_nil]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, ← ih,
        huShiPolynomial_eq_mul_filter Λ (fun x => decide (c x = a))
          (fun x y h => hA x y fun h' => h (by simp [h']))]
      simp only [List.filter_filter]
      congr 2 <;> (congr 1; funext x; by_cases h : c x = a <;> simp [h, ha])
  rw [← key Finset.univ]
  simp only [Finset.mem_univ, decide_true, List.filter_true]

omit [DecidableEq I] in
/-- The coroot pairing after a relabelled prefix. -/
theorem prefixPair_map {J : Type*} {C' : CartanDatum J} (Λ' : J → ℕ) (f : I → J)
    (hA : ∀ x y, A C' (f x) (f y) = A C x y) (i : I) (l : List I) :
    prefixPair C' Λ' (f i) (l.map f) = prefixPair C (Λ' ∘ f) i l := by
  simp [prefixPair, List.map_map, Function.comp_def, hA]

omit [DecidableEq I] in
private theorem markedWords_map' {J : Type*} (f : I → J) (w : List I) :
    markedWords (w.map f) = (markedWords w).map (fun t => (t.1.map f, f t.2.1, t.2.2.map f)) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [markedWords, ih, List.map_map, Function.comp_def]

/-- Relabelling the colours along an injective map that preserves the Cartan integers and the
symmetrizing integers does not change the Hu–Shi recursion. -/
theorem huShiFromRight_map {J : Type*} [DecidableEq J] {C' : CartanDatum J} (Λ' : J → ℕ)
    (f : I → J) (hf : Function.Injective f) (hA : ∀ x y, A C' (f x) (f y) = A C x y)
    (hd : ∀ x, di C' (f x) = di C x) (l m : List I) :
    huShiFromRight C' Λ' (l.map f) (m.map f) = huShiFromRight C (Λ' ∘ f) l m := by
  induction l generalizing m with
  | nil => simp [huShiFromRight]
  | cons i l ih =>
    simp only [List.map_cons, huShiFromRight, markedWords_map', List.map_map]
    rw [← List.map_reverse, prefixPair_map Λ' f hA, hd]
    congr 2
    apply List.map_congr_left
    intro z _
    simp only [Function.comp_apply, hf.eq_iff, ← List.map_append, ih, prefixPair_map Λ' f hA]

/-- Relabelling the colours along an injective map that preserves the Cartan integers and the
symmetrizing integers does not change the Hu–Shi polynomial. -/
theorem huShiPolynomial_map {J : Type*} [DecidableEq J] {C' : CartanDatum J} (Λ' : J → ℕ)
    (f : I → J) (hf : Function.Injective f) (hA : ∀ x y, A C' (f x) (f y) = A C x y)
    (hd : ∀ x, di C' (f x) = di C x) (s t : List I) :
    huShiPolynomial C' Λ' (s.map f) (t.map f) = huShiPolynomial C (Λ' ∘ f) s t := by
  rw [huShiPolynomial, ← List.map_reverse, huShiFromRight_map Λ' f hf hA hd, huShiPolynomial]

private theorem evalOne_qIntU (d n : ℤ) : evalOne (qIntU (qUnitLP ^ d) n) = n := by
  have h (r : ℕ) : evalOne (qNatU (qUnitLP ^ d) r) = (r : ℤ) := by
    rw [qNatU_eq_qint, qint_eq_sum, map_sum]
    simp only [← zpow_mul, val_qUnitLP_zpow, evalOne_T, Finset.sum_const, Finset.card_range,
      nsmul_one]
  cases n with
  | ofNat r => exact h r
  | negSucc r => rw [qIntU, map_neg, h]; omega

/-- Hu–Shi, arXiv:2108.05508v5, Theorem 1.1 at `q = 1`: the dimension of a cyclotomic sequence
corner is the value at `q = 1` of the Hu–Shi polynomial of the two sequences. -/
theorem finrank_corner_eq_evalOne {k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    (hP : IsRouquierQ C Q) {β : Multiset I} (s t : Seq β) :
    (Module.finrank k (corner k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ j) s t) : ℤ) =
      evalOne (huShiPolynomial C Λ (List.ofFn s.1) (List.ofFn t.1)) := by
  rw [finrank_corner_permutationFormula hP Λ s t, huShiPolynomial_eq_sum_permutations, map_sum]
  simp only [map_prod, map_mul, evalOne_T, one_mul, evalOne_qIntU]

end Categorification.KLR.CycKLR
