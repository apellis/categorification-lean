/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicHuShiOrthogonal
import Categorification.KLR.Prop32Mult
import Categorification.TensorProductCategorification.PowerRouquierQ
import Categorification.TensorProductCategorification.PowerWeights
import Categorification.KLR.CyclotomicConcatDimension
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Corner dimensions of the cyclotomic KLR algebras of `g^{⊕n}`

Webster, arXiv:1309.3796v3, Corollary 5.27 identifies the categorification of a tensor product of
simple modules over the copies of `g` in `g^{⊕n}` with the tensor product of the cyclotomic KLR
algebras of the copies. The comparison of dimensions uses the Hu–Shi formula (Hu–Shi,
arXiv:2108.05508v5, Theorem 1.1): the colours of different copies are orthogonal, so the Hu–Shi
polynomial of two words of `g^{⊕n}` is the product over the copies of the Hu–Shi polynomials of
their subwords in each copy (`KLR.CycKLR.huShiPolynomial_eq_prod_filter`).

## Main results

* `copyPart β j`: the colours of `g` of the part of `β` in copy `j`.
* `copySeq s j`: the subsequence of `s` in copy `j`, as a sequence of `copyPart β j`.
* `finrank_corner_power`: the dimension of the corner `e(𝐬) R^Λ(β) e(𝐭)` of the cyclotomic KLR
  algebra of `g^{⊕n}` is the product over the copies `j` of the dimensions of the corners
  `e(𝐬_j) R^{Λ_j}(β_j) e(𝐭_j)` of the cyclotomic KLR algebras of `g`.
* `concatSeq u`: the copy-sorted sequence of `g^{⊕n}` with subsequences `u_j` in copy `j`.
* `finrank_copySortedCorner`: the corner of `R^Λ(β)` at the sum of the copy-sorted idempotents
  has the dimension of `⊗_j R^{Λ_j}(β_j)`, the product of the dimensions of the factors
  (`finrank_piTensorProduct`).
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open QuantumGroup QuantumGroup.UDot KLR KLR.CycKLR
open scoped TensorProduct

variable {I : Type*} {n : ℕ}

/-- The part in copy `j` of a multiset of colours of `g^{⊕n}`, as a multiset of colours of `g`. -/
def copyPart (β : Multiset (Fin n × I)) (j : Fin n) : Multiset I :=
  (β.filter fun c => c.1 = j).map Prod.snd

/-- The subword in copy `j` of a word of `g^{⊕n}`, as a word of `g`. -/
def copyWord (l : List (Fin n × I)) (j : Fin n) : List I :=
  (l.filter fun c => c.1 = j).map Prod.snd

theorem coe_copyWord (l : List (Fin n × I)) (j : Fin n) :
    (copyWord l j : Multiset I) = copyPart (l : Multiset (Fin n × I)) j := by
  simp [copyWord, copyPart]

theorem coe_ofFn_seq {J : Type*} {β : Multiset J} (s : Seq β) :
    ((List.ofFn s.1 : List J) : Multiset J) = β := by
  exact (Fin.univ_val_map _).symm.trans s.2

/-- The subsequence in copy `j` of a sequence of `g^{⊕n}`. -/
def copySeq {β : Multiset (Fin n × I)} (s : Seq β) (j : Fin n) : Seq (copyPart β j) :=
  KLRAlgebra.Seq.ofList (copyWord (List.ofFn s.1) j) (by rw [coe_copyWord, coe_ofFn_seq])

theorem ofFn_copySeq {β : Multiset (Fin n × I)} (s : Seq β) (j : Fin n) :
    List.ofFn (copySeq s j).1 = copyWord (List.ofFn s.1) j :=
  KLRAlgebra.Seq.ofFn_ofList _ _

/-- The words of `g^{⊕n}` in copy `j` are the words of `g` placed in copy `j`. -/
theorem filter_eq_map_copyWord (l : List (Fin n × I)) (j : Fin n) :
    (l.filter fun c => c.1 = j) = (copyWord l j).map (Prod.mk j) := by
  rw [copyWord, List.map_map]
  conv_lhs => rw [← List.map_id (List.filter _ l)]
  refine List.map_congr_left fun c hc => ?_
  have hc : c.1 = j := by simpa using (List.mem_filter.1 hc).2
  exact Prod.ext hc rfl

/-- Distinct copies are orthogonal: their Cartan integers vanish. -/
theorem power_A_of_ne (C : CartanDatum I) {a b : Fin n × I} (h : a.1 ≠ b.1) :
    A (C.power n) a b = 0 := by
  simp [A, CartanDatum.power_dot, h]

/-- Within a copy the Cartan integers of `g^{⊕n}` are those of `g`. -/
theorem power_A_mk (C : CartanDatum I) (j : Fin n) (x y : I) :
    A (C.power n) (j, x) (j, y) = A C x y := by
  simp [A, CartanDatum.power_dot]

/-- Within a copy the symmetrizing integers of `g^{⊕n}` are those of `g`. -/
theorem power_di_mk (C : CartanDatum I) (j : Fin n) (x : I) :
    di (C.power n) (j, x) = di C x := by
  simp [di, CartanDatum.power_dot]

/-- **The Hu–Shi polynomial of `g^{⊕n}` is the product over the copies.** -/
theorem huShiPolynomial_power [DecidableEq I] (C : CartanDatum I) (Λ : Fin n → I → ℕ)
    (s t : List (Fin n × I)) :
    huShiPolynomial (C.power n) (fun c => Λ c.1 c.2) s t =
      ∏ j, huShiPolynomial C (Λ j) (copyWord s j) (copyWord t j) := by
  rw [huShiPolynomial_eq_prod_filter _ Prod.fst fun x y h => power_A_of_ne C h]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [filter_eq_map_copyWord, filter_eq_map_copyWord,
    huShiPolynomial_map _ (Prod.mk j) (Prod.mk_right_injective j) (power_A_mk C j)
      (power_di_mk C j)]
  rfl

/-- **Corner dimensions of the cyclotomic KLR algebras of `g^{⊕n}`.** For Rouquier parameters
`Q` of `g` and cyclotomic polynomials `X^{Λ_j(i)}`, the corner `e(𝐬) R^Λ(β) e(𝐭)` of the
cyclotomic KLR algebra of `g^{⊕n}` (parameters `powerQ Q n`) has dimension the product over the
copies `j` of the dimensions of the corners `e(𝐬_j) R^{Λ_j}(β_j) e(𝐭_j)`. Input for Webster,
arXiv:1309.3796v3, Corollary 5.27, through the Hu–Shi formula (arXiv:2108.05508v5, Theorem 1.1).
The sequences need not be sorted by copy. -/
theorem finrank_corner_power [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
    {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    {β : Multiset (Fin n × I)} (s t : Seq β) :
    Module.finrank k (corner k (powerQ Q n)
        (fun c => (Polynomial.X : Polynomial k) ^ Λ c.1 c.2) s t) =
      ∏ j, Module.finrank k (corner k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i)
        (copySeq s j) (copySeq t j)) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_prod,
    finrank_corner_eq_evalOne (fun c : Fin n × I => Λ c.1 c.2) (isRouquierQ_powerQ hQ) s t,
    huShiPolynomial_power, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [finrank_corner_eq_evalOne (Λ j) hQ, ofFn_copySeq, ofFn_copySeq]

/-! ### Copy-sorted sequences -/

/-- The concatenation, in the order of the copies, of words of `g` placed in their copies. -/
def concatWord (u : Fin n → List I) : List (Fin n × I) :=
  (List.finRange n).flatMap fun j => (u j).map (Prod.mk j)

private theorem flatMap_ite_eq {α γ : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {j : α} (hj : j ∈ l) (g : α → List γ) :
    l.flatMap (fun a => if a = j then g a else []) = g j := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    by_cases h : a = j
    · subst h
      rw [List.flatMap_eq_nil_iff.2, List.append_nil]
      · simp
      · intro b hb
        rw [ite_eq_right]
        rintro rfl
        exact hl.1 hb
    · rw [ite_eq_right h, List.nil_append]
      exact ih hl.2 ((List.mem_cons.1 hj).resolve_left (Ne.symm h))

theorem copyWord_concatWord (u : Fin n → List I) (j : Fin n) :
    copyWord (concatWord u) j = u j := by
  have h : ∀ j', ((u j').map (Prod.mk j')).filter (fun c => decide (c.1 = j)) =
      if j' = j then (u j').map (Prod.mk j') else [] := by
    intro j'
    split_ifs with h
    · subst h; simp
    · simp [List.filter_map, Function.comp_def, h]
  rw [copyWord, concatWord, List.filter_flatMap]
  simp only [h]
  rw [flatMap_ite_eq (List.nodup_finRange n) (List.mem_finRange j), List.map_map]
  simp [Function.comp_def]

theorem coe_concatWord [DecidableEq I] {β : Multiset (Fin n × I)} (u : Π j, Seq (copyPart β j)) :
    ((concatWord fun j => List.ofFn (u j).1 : List (Fin n × I)) : Multiset (Fin n × I)) = β := by
  apply copyCounts_injective
  funext j
  change Multiset.toFinsupp (copyPart _ j) = Multiset.toFinsupp (copyPart β j)
  rw [← coe_copyWord, copyWord_concatWord, coe_ofFn_seq]

/-- The copy-sorted sequence of `g^{⊕n}` whose subsequence in copy `j` is `u_j`. -/
def concatSeq [DecidableEq I] {β : Multiset (Fin n × I)} (u : Π j, Seq (copyPart β j)) : Seq β :=
  KLRAlgebra.Seq.ofList _ (coe_concatWord u)

theorem copySeq_concatSeq [DecidableEq I] {β : Multiset (Fin n × I)}
    (u : Π j, Seq (copyPart β j)) (j : Fin n) :
    copySeq (concatSeq u) j = u j := by
  apply KLRAlgebra.Seq.ofList_eq_of_eq
  rw [concatSeq, KLRAlgebra.Seq.ofFn_ofList, copyWord_concatWord]

theorem concatSeq_injective [DecidableEq I] {β : Multiset (Fin n × I)} :
    Function.Injective (concatSeq (β := β)) := fun u v h =>
  funext fun j => by rw [← copySeq_concatSeq u j, h, copySeq_concatSeq]

/-! ### The dimension of the copy-sorted corner -/

section Dimension

variable {k : Type*} [Field k]

/-- **The copy-sorted corner of the cyclotomic KLR algebra of `g^{⊕n}`.** Let `E` be the sum of
the idempotents `e(𝐬)` of the copy-sorted sequences `𝐬` of `β`. The corner `E R^Λ(β) E` has
dimension `∏_j dim R^{Λ_j}(β_j)`, the dimension of the tensor product of the cyclotomic KLR
algebras of the copies (Webster, arXiv:1309.3796v3, Corollary 5.27; from the Hu–Shi formula,
arXiv:2108.05508v5, Theorem 1.1, through `finrank_corner_power`). -/
theorem finrank_copySortedCorner [DecidableEq I] {C : CartanDatum I}
    {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    (β : Multiset (Fin n × I)) :
    Module.finrank k (cornerSpace k
        (∑ u, CycKLR.mk k (powerQ Q n) (fun c => (Polynomial.X : Polynomial k) ^ Λ c.1 c.2) β
          (KLRAlgebra.e (concatSeq u)))
        (∑ u, CycKLR.mk k (powerQ Q n) (fun c => (Polynomial.X : Polynomial k) ^ Λ c.1 c.2) β
          (KLRAlgebra.e (concatSeq u)))) =
      ∏ j, Module.finrank k
        (CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i) (copyPart β j)) := by
  have := finiteDimensional_of_isRouquierQ (isRouquierQ_powerQ hQ)
    (fun c : Fin n × I => Λ c.1 c.2) β
  have hE : OrthogonalIdempotents fun u : Π j, Seq (copyPart β j) =>
      CycKLR.mk k (powerQ Q n) (fun c => (Polynomial.X : Polynomial k) ^ Λ c.1 c.2) β
        (KLRAlgebra.e (concatSeq u)) := ((completeOrthogonalIdempotents_e (Q := powerQ Q n)
    (fun c : Fin n × I => (Polynomial.X : Polynomial k) ^ Λ c.1 c.2) β).toOrthogonalIdempotents
      ).embedding ⟨concatSeq, concatSeq_injective⟩
  rw [finrank_corner_sum hE]
  have hR : ∀ j, Module.finrank k
      (CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i) (copyPart β j)) =
      ∑ p : Seq (copyPart β j) × Seq (copyPart β j), Module.finrank k
        (CycKLR.corner k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i) p.1 p.2) := by
    intro j
    have := finiteDimensional_of_isRouquierQ hQ (Λ j) (copyPart β j)
    exact finrank_eq_sum_corner _ _
  simp only [hR]
  rw [Fintype.prod_sum, ← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← corner_eq_cornerSpace, finrank_corner_power hQ]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [copySeq_concatSeq, copySeq_concatSeq]
  rfl

omit [Field k] in
/-- The dimension of a finite tensor product of finite-dimensional spaces is the product of the
dimensions. -/
theorem finrank_piTensorProduct [Field k] {M : Fin n → Type*} [∀ j, AddCommGroup (M j)]
    [∀ j, Module k (M j)] [∀ j, FiniteDimensional k (M j)] :
    Module.finrank k (⨂[k] j, M j) = ∏ j, Module.finrank k (M j) := by
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun j => Module.finBasis k (M j)),
    Fintype.card_pi]
  simp

end Dimension

end Categorification.TensorProductCategorification
