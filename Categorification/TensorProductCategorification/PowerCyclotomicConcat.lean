/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.PowerCornerDimension
import Categorification.TensorProductCategorification.PowerCategoricalAction
import Categorification.Algebra.PiTensorProductCons
import Categorification.Algebra.CommutingFamily
import Categorification.KLR.Reindex
import Categorification.Algebra.TensorNonUnitalMap

/-!
# The copy-sorted corner of the cyclotomic KLR algebra of `g^{⊕n}`

Let `β` be the multiset of colours of `g^{⊕n}` (colours `Fin n × I`, parameters `powerQ Q n`)
with parts `μ_j` in the copies (`assemble μ`; every multiset is of this form,
`assemble_copyPart`), and let `E` be the sum of the idempotents `e(𝐬)` of the sequences `𝐬` of
`β` sorted by copy (`sortedSet`). Over a field, for Rouquier parameters `Q` and cyclotomic
polynomials `X^{Λ_j(i)}`, the corner `E R^Λ(β) E` is the tensor product `⊗_j R^{Λ_j}(μ_j)` of
the cyclotomic KLR algebras of the parts: there is an injective nonunital algebra map
`⊗_j R^{Λ_j}(μ_j) → R^Λ(β)` taking `1` to `E` with image `E R^Λ(β) E`
(`copyCornerMap`, `isCopyCornerMap_copyCornerMap`, `copyCornerMap_injective`). This is Webster,
arXiv:1309.3796v3, Corollary 5.27, at the level of the algebras.

The map is built by induction on `n`, splitting off the first copy with the binary cyclotomic
concatenation for orthogonal colours (`CycKLR.cycConcatHom_surjective`). Injectivity follows from
the equality of dimensions (`finrank_copySortedCorner`).

The idempotent `E` is full: `Σ_l b_l E c_l = 1` (`exists_sum_mul_sortedIdem_mul_eq_one`), since
every `e(𝐭)` factors through a copy-sorted `e(𝐬)` by crossings of strands of different copies,
which square to the identity (`exists_e_eq_mul_e_sorted`).
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup QuantumGroup.UDot KLR KLR.CycKLR KLR.KLRAlgebra
open scoped TensorProduct

variable {I : Type*} {n : ℕ}

/-- The cyclotomic polynomials `X^{Λ_j(i)}` of `g^{⊕n}` (`powerCyc` of the copies'
polynomials `X^{Λ_j(i)}`). -/
local notation:max "powX" Λ:max => powerCyc fun j i => (Polynomial.X : Polynomial _) ^ Λ j i


/-! ### Words sorted by copy -/

/-- A word of `g^{⊕n}` is sorted by copy. -/
def IsCopySorted (l : List (Fin n × I)) : Prop :=
  l.Pairwise fun a b => a.1 ≤ b.1

instance (l : List (Fin n × I)) : Decidable (IsCopySorted l) := by
  unfold IsCopySorted; infer_instance

/-- In a word sorted by copy whose copies are all at least `j`, the letters in copy `j` come
first. -/
theorem filter_append_filter_of_isCopySorted {l : List (Fin n × I)} (hl : IsCopySorted l)
    {j : Fin n} (hj : ∀ c ∈ l, j ≤ c.1) :
    l.filter (fun c => c.1 = j) ++ l.filter (fun c => c.1 ≠ j) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [IsCopySorted, List.pairwise_cons] at hl
    by_cases ha : a.1 = j
    · have h1 := ih hl.2 fun c hc => hj c (List.mem_cons_of_mem a hc)
      simp only [List.filter_cons, ha, decide_true, ne_eq, not_true_eq_false, decide_false,
        ite_true, Bool.false_eq_true, ite_false, List.cons_append]
      exact congrArg (a :: ·) h1
    · have hlt : j < a.1 := lt_of_le_of_ne (hj a List.mem_cons_self) (Ne.symm ha)
      have hne : ∀ c ∈ a :: t, c.1 ≠ j := fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ha
        · exact (lt_of_lt_of_le hlt (hl.1 c hc)).ne'
      rw [List.filter_eq_nil_iff.2 fun c hc => by simpa using hne c hc,
        List.filter_eq_self.2 fun c hc => by simpa using hne c hc, List.nil_append]

/-- A word sorted by copy, with copies in a strictly increasing list `K`, is the concatenation
over `K` of its subwords in the copies. -/
theorem flatMap_filter_of_isCopySorted : ∀ (K : List (Fin n)), K.Pairwise (· < ·) →
    ∀ (l : List (Fin n × I)), IsCopySorted l → (∀ c ∈ l, c.1 ∈ K) →
      K.flatMap (fun j => l.filter fun c => c.1 = j) = l
  | [], _, l, _, hK => by
    rcases l with _ | ⟨a, t⟩
    · rfl
    · exact absurd (hK a List.mem_cons_self) (List.not_mem_nil)
  | j :: K, hKs, l, hl, hK => by
    rw [List.pairwise_cons] at hKs
    have hj : ∀ c ∈ l, j ≤ c.1 := fun c hc => by
      rcases List.mem_cons.1 (hK c hc) with h | h
      · exact h.ge
      · exact (hKs.1 _ h).le
    have hrest := flatMap_filter_of_isCopySorted K hKs.2 (l.filter fun c => c.1 ≠ j)
      (hl.sublist List.filter_sublist) (fun c hc => by
        rw [List.mem_filter] at hc
        exact (List.mem_cons.1 (hK c hc.1)).resolve_left (by simpa using hc.2))
    rw [List.flatMap_cons]
    conv_rhs => rw [← filter_append_filter_of_isCopySorted hl hj]
    congr 1
    rw [← hrest]
    refine List.flatMap_congr fun j' hj' => ?_
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    have : j' ≠ j := (hKs.1 j' hj').ne'
    by_cases h : c.1 = j' <;> simp [h, this]

/-- A word sorted by copy is the concatenation of its subwords in the copies. -/
theorem concatWord_copyWord {l : List (Fin n × I)} (hl : IsCopySorted l) :
    concatWord (copyWord l) = l := by
  rw [concatWord]
  simp only [← filter_eq_map_copyWord]
  exact flatMap_filter_of_isCopySorted _ (List.pairwise_lt_finRange n) l hl
    fun c _ => List.mem_finRange _

/-- Concatenations of words placed in their copies are sorted by copy. -/
theorem isCopySorted_concatWord (u : Fin n → List I) : IsCopySorted (concatWord u) := by
  rw [IsCopySorted, concatWord, List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, (List.pairwise_lt_finRange n).imp fun h x hx y hy => ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => le_rfl)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
    exact h.le

/-! ### Sequences sorted by copy -/

variable [DecidableEq I]

omit [DecidableEq I] in
theorem seq_ext_ofFn {J : Type*} {β : Multiset J} {s t : Seq β}
    (h : List.ofFn s.1 = List.ofFn t.1) : s = t :=
  Subtype.ext (List.ofFn_injective h)

omit [DecidableEq I] in
theorem mem_of_mem_ofFn {J : Type*} {β : Multiset J} (s : Seq β) {c : J}
    (hc : c ∈ List.ofFn s.1) : c ∈ β := by
  obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hc
  exact s.mem b

/-- The sequences of `β` sorted by copy. -/
noncomputable def sortedSet (β : Multiset (Fin n × I)) : Finset (Seq β) :=
  Finset.univ.filter fun s => IsCopySorted (List.ofFn s.1)

omit [DecidableEq I] in
theorem mem_sortedSet {β : Multiset (Fin n × I)} {s : Seq β} :
    s ∈ sortedSet β ↔ IsCopySorted (List.ofFn s.1) := by
  simp [sortedSet]

theorem ofFn_concatSeq {β : Multiset (Fin n × I)} (u : Π j, Seq (copyPart β j)) :
    List.ofFn (concatSeq u).1 = concatWord fun j => List.ofFn (u j).1 :=
  KLRAlgebra.Seq.ofFn_ofList _ _

/-- A sequence sorted by copy is the concatenation of its subsequences in the copies. -/
theorem concatSeq_copySeq {β : Multiset (Fin n × I)} {s : Seq β}
    (hs : IsCopySorted (List.ofFn s.1)) : concatSeq (copySeq s) = s :=
  seq_ext_ofFn (by
    rw [ofFn_concatSeq]
    simp only [ofFn_copySeq]
    exact concatWord_copyWord hs)

/-- The sequences sorted by copy are the concatenations of sequences of the copies. -/
theorem sortedSet_eq_image (β : Multiset (Fin n × I)) :
    sortedSet β = Finset.univ.image concatSeq := by
  ext s
  rw [mem_sortedSet, Finset.mem_image]
  constructor
  · exact fun hs => ⟨copySeq s, Finset.mem_univ _, concatSeq_copySeq hs⟩
  · rintro ⟨u, _, rfl⟩
    rw [ofFn_concatSeq]
    exact isCopySorted_concatWord _

/-- The copy-sorted idempotent is the sum of the idempotents of the concatenations. -/
theorem eSum_sortedSet {k : Type*} [CommRing k] (Q : Fin n × I → Fin n × I → MvPolynomial (Fin 2) k)
    (β : Multiset (Fin n × I)) :
    (eSum Q (sortedSet β) : KLRAlgebra k Q β) = ∑ u, e (concatSeq u) := by
  rw [sortedSet_eq_image, eSum, Finset.sum_image fun u _ v _ h => concatSeq_injective h]

/-- **Sorted sequences after splitting off the first copy.** If all colours of `ν` lie in copy
`0` and none of `ν'` does, the sequences of `ν + ν'` sorted by copy are the concatenations `𝐢𝐣`
with `𝐣` sorted by copy. -/
theorem sortedSet_add {ν ν' : Multiset (Fin (n + 1) × I)} (hν : ∀ c ∈ ν, c.1 = 0)
    (hν' : ∀ c ∈ ν', c.1 ≠ 0) :
    sortedSet (ν + ν') =
      (Finset.univ ×ˢ sortedSet ν').image fun p : Seq ν × Seq ν' => p.1.append p.2 := by
  ext s
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, mem_sortedSet]
  constructor
  · intro hs
    have hl : ((List.ofFn s.1 : List _) : Multiset _) = ν + ν' := coe_ofFn_seq s
    have h1 : (((List.ofFn s.1).filter fun c => c.1 = 0 : List _) : Multiset _) = ν := by
      rw [← Multiset.filter_coe, hl, Multiset.filter_add, Multiset.filter_eq_self.2 hν,
        Multiset.filter_eq_nil.2 hν', add_zero]
    have h2 : (((List.ofFn s.1).filter fun c => c.1 ≠ 0 : List _) : Multiset _) = ν' := by
      rw [← Multiset.filter_coe, hl, Multiset.filter_add,
        Multiset.filter_eq_nil.2 fun c hc => not_not.2 (hν c hc),
        Multiset.filter_eq_self.2 hν', zero_add]
    refine ⟨(KLRAlgebra.Seq.ofList _ h1, KLRAlgebra.Seq.ofList _ h2), ?_, ?_⟩
    · rw [KLRAlgebra.Seq.ofFn_ofList]
      exact hs.sublist List.filter_sublist
    · apply seq_ext_ofFn
      rw [ofFn_append, KLRAlgebra.Seq.ofFn_ofList, KLRAlgebra.Seq.ofFn_ofList]
      exact filter_append_filter_of_isCopySorted hs fun c _ => Fin.zero_le _
  · rintro ⟨⟨i, j⟩, hj, rfl⟩
    rw [ofFn_append, IsCopySorted, List.pairwise_append]
    refine ⟨List.pairwise_of_forall_mem_list fun a ha b _ => ?_, hj, fun a ha b _ => ?_⟩ <;>
    · rw [hν a (mem_of_mem_ofFn i ha)]
      exact Fin.zero_le _

omit [DecidableEq I] in
theorem ofFn_seqMap {J J' : Type*} (f : J → J') {β : Multiset J} (s : Seq β) :
    List.ofFn (Seq.map f s).1 = (List.ofFn s.1).map f := by
  apply List.ext_getElem <;> simp [Seq.map]

omit [DecidableEq I] in
theorem isCopySorted_map_succ (l : List (Fin n × I)) :
    IsCopySorted (l.map fun c => (c.1.succ, c.2)) ↔ IsCopySorted l := by
  simp [IsCopySorted, List.pairwise_map, Fin.succ_le_succ_iff]

omit [DecidableEq I] in
theorem succ_injective_prod :
    Function.Injective fun c : Fin n × I => (c.1.succ, c.2) := fun a b h => by
  simp only [Prod.mk.injEq, Fin.succ_inj] at h
  exact Prod.ext h.1 h.2

/-- Sorted sequences of a multiset of colours moved up one copy. -/
theorem sortedSet_map_succ (γ : Multiset (Fin n × I)) :
    sortedSet (γ.map fun c => (c.1.succ, c.2)) =
      (sortedSet γ).image (Seq.map fun c : Fin n × I => (c.1.succ, c.2)) := by
  ext t
  obtain ⟨s, rfl⟩ := (Seq.map_bijective succ_injective_prod γ).2 t
  rw [Finset.mem_image, mem_sortedSet, ofFn_seqMap, isCopySorted_map_succ]
  constructor
  · exact fun hs => ⟨s, mem_sortedSet.2 hs, rfl⟩
  · rintro ⟨s', hs', h⟩
    rw [← (Seq.map_bijective succ_injective_prod γ).1 h]
    exact mem_sortedSet.1 hs'

/-! ### Assembling the parts in the copies -/

/-- The multiset of colours of `g^{⊕n}` with parts `μ_j` in the copies. -/
def assemble (μ : Fin n → Multiset I) : Multiset (Fin n × I) :=
  ∑ j, (μ j).map (Prod.mk j)

omit [DecidableEq I] in
theorem assemble_succ (μ : Fin (n + 1) → Multiset I) :
    assemble μ = (μ 0).map (Prod.mk 0) +
      (assemble fun j => μ j.succ).map fun c => (c.1.succ, c.2) := by
  rw [assemble, Fin.sum_univ_succ, assemble]
  congr 1
  have := map_sum (Multiset.mapAddMonoidHom fun c : Fin n × I => (c.1.succ, c.2))
    (fun j => (μ j.succ).map (Prod.mk j)) Finset.univ
  simp only [Multiset.coe_mapAddMonoidHom, Multiset.map_map] at this
  rw [this]
  rfl

omit [DecidableEq I] in
theorem copyPart_add (β β' : Multiset (Fin n × I)) (j : Fin n) :
    copyPart (β + β') j = copyPart β j + copyPart β' j := by
  simp [copyPart, Multiset.filter_add]

omit [DecidableEq I] in
theorem copyPart_assemble : ∀ {n : ℕ} (μ : Fin n → Multiset I) (j : Fin n),
    copyPart (assemble μ) j = μ j
  | 0, _, j => j.elim0
  | n + 1, μ, j => by
    rw [assemble_succ, copyPart_add]
    cases j using Fin.cases with
    | zero =>
      have h1 : copyPart ((μ 0).map (Prod.mk (0 : Fin (n + 1)))) 0 = μ 0 := by
        simp [copyPart, Multiset.filter_map, Multiset.map_map]
      have h2 : copyPart ((assemble fun j => μ j.succ).map fun c => (c.1.succ, c.2)) 0 = 0 := by
        simp [copyPart, Multiset.filter_map, Fin.succ_ne_zero]
      rw [h1, h2, add_zero]
    | succ j =>
      have h1 : copyPart ((μ 0).map (Prod.mk 0)) j.succ = 0 := by
        simp [copyPart, Multiset.filter_map, (Fin.succ_ne_zero j).symm]
      have h2 : copyPart ((assemble fun j => μ j.succ).map fun c => (c.1.succ, c.2)) j.succ =
          copyPart (assemble fun j => μ j.succ) j := by
        simp [copyPart, Multiset.filter_map, Multiset.map_map]
      rw [h1, h2, zero_add, copyPart_assemble]

theorem assemble_copyPart (β : Multiset (Fin n × I)) : assemble (copyPart β) = β :=
  copyCounts_injective (funext fun j => by
    change Multiset.toFinsupp (copyPart _ j) = Multiset.toFinsupp (copyPart β j)
    rw [copyPart_assemble])

/-! ### The copy-sorted corner -/

attribute [local instance 1100] cornerAlgebra

section Corner

variable {k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}

omit [DecidableEq I] in
theorem powerCyc_X_pow (Λ : Fin n → I → ℕ) :
    (powX Λ : Fin n × I → Polynomial k) = fun c => Polynomial.X ^ Λ c.1 c.2 :=
  rfl

variable (Q) in
/-- The copy-sorted idempotent `E` of `R^Λ(β)`: the sum of the `e(𝐬)` with `𝐬` sorted by copy. -/
noncomputable def sortedIdem (Λ : Fin n → I → ℕ) (β : Multiset (Fin n × I)) :
    CycKLR k (powerQ Q n) (powX Λ) β :=
  mk k _ _ β (eSum (powerQ Q n) (sortedSet β))

/-- A nonunital algebra map onto the copy-sorted corner: it takes `1` to `E` and every `E z E`
is a value. -/
def IsCopyCornerMap {Λ : Fin n → I → ℕ} {β : Multiset (Fin n × I)} {T : Type*} [Ring T]
    [Algebra k T] (φ : T →ₙₐ[k] CycKLR k (powerQ Q n) (powX Λ) β) : Prop :=
  φ 1 = sortedIdem Q Λ β ∧ ∀ z, ∃ x, φ x = sortedIdem Q Λ β * z * sortedIdem Q Λ β

/-- The inclusion of the concatenation corner, as a nonunital algebra map. -/
noncomputable def concatCornerValHom {J : Type*} [DecidableEq J]
    {P : J → J → MvPolynomial (Fin 2) k} (a : J → Polynomial k) (ν ν' : Multiset J) :
    ConcatCorner P a ν ν' →ₙₐ[k] CycKLR k P a (ν + ν') where
  toFun c := c.val
  map_smul' c x := Corner.val_smul c x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem cycConcatHom_eSum_tmul {J : Type*} [DecidableEq J] {P : J → J → MvPolynomial (Fin 2) k}
    (a : J → Polynomial k) {ν ν' : Multiset J} (hdisj : ∀ x ∈ ν, x ∉ ν')
    (hQ : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1) (T : Finset (Seq ν)) (T' : Finset (Seq ν')) :
    (cycConcatHom a hdisj hQ (mk k P a ν (eSum P T) ⊗ₜ mk k P a ν' (eSum P T'))).val =
      mk k P a (ν + ν') (eSum P ((T ×ˢ T').image fun p => p.1.append p.2)) := by
  rw [cycConcatHom_tmul_mk]
  simp only [eSum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, concat_e_tmul_e]
  rw [Finset.sum_image fun x _ y _ h => Prod.ext_iff.2 (Seq.append_inj.1 h), Finset.sum_product,
    Finset.sum_comm]

omit [DecidableEq I] in
theorem powerQ_succ_succ :
    (fun x y : Fin n × I => powerQ Q (n + 1) (x.1.succ, x.2) (y.1.succ, y.2)) = powerQ Q n := by
  funext x y
  simp [powerQ, Fin.succ_inj]

omit [DecidableEq I] in
theorem powerQ_zero_zero :
    (fun x y : I => powerQ Q (n + 1) ((0 : Fin (n + 1)), x) (0, y)) = Q := by
  funext x y
  simp [powerQ]

/-- Transport of a cyclotomic quotient along an equality of KLR parameters. -/
noncomputable def cycCongrQ {J : Type*} [DecidableEq J] {P P' : J → J → MvPolynomial (Fin 2) k}
    (h : P = P') (a : J → Polynomial k) (ν : Multiset J) :
    CycKLR k P a ν ≃ₐ[k] CycKLR k P' a ν := by
  subst h
  exact AlgEquiv.refl

theorem cycCongrQ_mk {J : Type*} [DecidableEq J] {P P' : J → J → MvPolynomial (Fin 2) k}
    (h : P = P') (a : J → Polynomial k) (ν : Multiset J) (s : Seq ν) :
    cycCongrQ h a ν (mk k P a ν (e s)) = mk k P' a ν (e s) := by
  subst h
  rfl

/-- The reindexing of cyclotomic quotients along `c ↦ (c.1 + 1, c.2)`, for the parameters of
`g^{⊕n}`. -/
noncomputable def reindexSucc (Λ : Fin (n + 1) → I → ℕ) (γ : Multiset (Fin n × I)) :
    CycKLR k (powerQ Q n) (powX (fun j => Λ j.succ)) γ ≃ₐ[k]
      CycKLR k (powerQ Q (n + 1)) (powX Λ) (γ.map fun c => (c.1.succ, c.2)) :=
  (cycCongrQ powerQ_succ_succ.symm _ γ).trans
    (CycKLR.reindexEquiv succ_injective_prod (powerQ Q (n + 1)) γ (powX Λ))

theorem reindexSucc_e (Λ : Fin (n + 1) → I → ℕ) (γ : Multiset (Fin n × I)) (s : Seq γ) :
    reindexSucc (Q := Q) Λ γ (mk k _ _ γ (e s)) =
      mk k _ _ _ (e (Seq.map (fun c => (c.1.succ, c.2)) s)) := by
  exact (congrArg (CycKLR.reindexEquiv succ_injective_prod (powerQ Q (n + 1)) γ (powX Λ))
    (cycCongrQ_mk _ _ γ s)).trans (CycKLR.reindexEquiv_e succ_injective_prod s)

/-- The reindexing of cyclotomic quotients of `g` into copy `0` of `g^{⊕(n+1)}`. -/
noncomputable def reindexZero (Λ : Fin (n + 1) → I → ℕ) (μ : Multiset I) :
    CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ 0 i) μ ≃ₐ[k]
      CycKLR k (powerQ Q (n + 1)) (powX Λ) (μ.map (Prod.mk 0)) :=
  (cycCongrQ powerQ_zero_zero.symm _ μ).trans
    (CycKLR.reindexEquiv (Prod.mk_right_injective (0 : Fin (n + 1))) (powerQ Q (n + 1)) μ
      (powX Λ))

omit [DecidableEq I] in
private theorem toNonUnitalAlgHom_apply {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (f : A →ₐ[k] B) (x : A) : f.toNonUnitalAlgHom x = f x :=
  rfl

/-- **Base case: no copies.** The cyclotomic quotient of the empty multiset is one-dimensional,
and its copy-sorted idempotent is `1`. -/
theorem exists_isCopyCornerMap_zero (hP : IsRouquierQ C Q) (Λ : Fin 0 → I → ℕ)
    (μ : Fin 0 → Multiset I) :
    ∃ φ : (⨂[k] j, CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i) (μ j)) →ₙₐ[k]
      CycKLR k (powerQ Q 0) (powX Λ) (assemble μ), IsCopyCornerMap φ := by
  have h0 : assemble μ = 0 := by simp [assemble]
  have hnil : ∀ s : Seq (assemble μ), List.ofFn s.1 = [] := fun s =>
    (Multiset.coe_eq_zero _).1 ((coe_ofFn_seq s).trans h0)
  have hsorted : sortedSet (assemble μ) = Finset.univ := by
    ext s
    simp only [mem_sortedSet, Finset.mem_univ, iff_true, hnil s]
    exact List.Pairwise.nil
  have hE : sortedIdem Q Λ (assemble μ) = 1 := by
    rw [sortedIdem, hsorted, eSum, sum_e, map_one]
  have : FiniteDimensional k (CycKLR k (powerQ Q 0) (powX Λ) (assemble μ)) :=
    finiteDimensional_of_isRouquierQ (isRouquierQ_powerQ hP) (fun c : Fin 0 × I => Λ c.1 c.2)
      (assemble μ)
  have hcard : Fintype.card (Seq (assemble μ)) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨KLRAlgebra.Seq.ofList [] (by rw [h0]; rfl),
      fun s => seq_ext_ofFn (by rw [hnil, hnil])⟩
  have hdim : Module.finrank k (CycKLR k (powerQ Q 0) (powX Λ) (assemble μ)) = 1 := by
    rw [finrank_eq_sum_corner]
    have hp : ∀ p : Seq (assemble μ) × Seq (assemble μ),
        Module.finrank k (corner k (powerQ Q 0) (powX Λ) p.1 p.2) = 1 := fun p => by
      apply Nat.cast_injective (R := ℤ)
      rw [powerCyc_X_pow,
        finrank_corner_eq_evalOne (fun c : Fin 0 × I => Λ c.1 c.2) (isRouquierQ_powerQ hP),
        hnil, hnil, huShiPolynomial_nil, map_one, Nat.cast_one]
    simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, smul_eq_mul,
      mul_one]
  have := Module.nontrivial_of_finrank_eq_succ hdim
  have hspan := (finrank_eq_one_iff_of_nonzero'
    (1 : CycKLR k (powerQ Q 0) (powX Λ) (assemble μ)) one_ne_zero).1 hdim
  refine ⟨(PiTensorProduct.liftCommuting (fun i => i.elim0) fun i => i.elim0).toNonUnitalAlgHom,
    ?_, fun z => ?_⟩
  · rw [hE, toNonUnitalAlgHom_apply, map_one]
  · obtain ⟨c, hc⟩ := hspan z
    refine ⟨c • 1, ?_⟩
    rw [hE, one_mul, mul_one, toNonUnitalAlgHom_apply, map_smul, map_one, hc]

/-- The cyclotomic concatenation for orthogonal colours, as a nonunital algebra map into
`R^a(ν + ν')`. -/
noncomputable def cycConcatVal {J : Type*} [DecidableEq J] {P : J → J → MvPolynomial (Fin 2) k}
    (a : J → Polynomial k) {ν ν' : Multiset J} (hdisj : ∀ x ∈ ν, x ∉ ν')
    (hQ : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1) :
    CycKLR k P a ν ⊗[k] CycKLR k P a ν' →ₙₐ[k] CycKLR k P a (ν + ν') :=
  (concatCornerValHom a ν ν').comp (cycConcatHom a hdisj hQ).toNonUnitalAlgHom

theorem cycConcatVal_apply {J : Type*} [DecidableEq J] {P : J → J → MvPolynomial (Fin 2) k}
    (a : J → Polynomial k) {ν ν' : Multiset J} (hdisj : ∀ x ∈ ν, x ∉ ν')
    (hQ : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1) (t : CycKLR k P a ν ⊗[k] CycKLR k P a ν') :
    cycConcatVal a hdisj hQ t = (cycConcatHom a hdisj hQ t).val :=
  rfl

omit [DecidableEq I] in
theorem disj_of_copy {ν ν' : Multiset (Fin (n + 1) × I)} (hν : ∀ c ∈ ν, c.1 = 0)
    (hν' : ∀ c ∈ ν', c.1 ≠ 0) : ∀ x ∈ ν, x ∉ ν' :=
  fun x hx hx' => hν' x hx' (hν x hx)

omit [DecidableEq I] in
theorem powerQ_eq_one_of_copy {ν ν' : Multiset (Fin (n + 1) × I)} (hν : ∀ c ∈ ν, c.1 = 0)
    (hν' : ∀ c ∈ ν', c.1 ≠ 0) : ∀ x ∈ ν, ∀ y ∈ ν', powerQ Q (n + 1) x y = 1 :=
  fun x hx y hy => by
    rw [powerQ, ite_eq_right_iff]
    intro h
    exact absurd (h ▸ hν x hx) (hν' y hy)

/-- **The inductive step: splitting off the first copy.** If all colours of `ν` lie in copy `0`
and none of `ν'` does, a surjection onto `R^Λ(ν)` and a map onto the copy-sorted corner of
`R^Λ(ν')` give, through the cyclotomic concatenation, a map onto the copy-sorted corner of
`R^Λ(ν + ν')`. -/
theorem isCopyCornerMap_concat (hP : IsRouquierQ C Q) (Λ : Fin (n + 1) → I → ℕ)
    {ν ν' : Multiset (Fin (n + 1) × I)} (hν : ∀ c ∈ ν, c.1 = 0) (hν' : ∀ c ∈ ν', c.1 ≠ 0)
    {A T : Type*} [Ring A] [Algebra k A] [Ring T] [Algebra k T]
    (ρ : A →ₐ[k] CycKLR k (powerQ Q (n + 1)) (powX Λ) ν) (hρ : Function.Surjective ρ)
    (φ : T →ₙₐ[k] CycKLR k (powerQ Q (n + 1)) (powX Λ) ν') (hφ : IsCopyCornerMap φ) :
    IsCopyCornerMap ((cycConcatVal (powX Λ) (disj_of_copy hν hν')
      (powerQ_eq_one_of_copy hν hν')).comp (tensorMapNonUnital ρ.toNonUnitalAlgHom φ)) := by
  have hdisj := disj_of_copy hν hν'
  have hQ1 := powerQ_eq_one_of_copy (Q := Q) hν hν'
  have hsym : KLRSymm (powerQ Q (n + 1)) := fun a b h => ((isRouquierQ_powerQ hP).symm a b h).symm
  set Cv := cycConcatVal (powX Λ) hdisj hQ1
  have hCv : ∀ t, Cv t = (cycConcatHom (powX Λ) hdisj hQ1 t).val := fun _ => rfl
  have hE : Cv (1 ⊗ₜ sortedIdem Q Λ ν') = sortedIdem Q Λ (ν + ν') := by
    have h1 : (1 : CycKLR k (powerQ Q (n + 1)) (powX Λ) ν) =
        mk k _ (powX Λ) ν (eSum _ Finset.univ) := by
      rw [eSum, sum_e, map_one]
    rw [hCv, h1, sortedIdem, cycConcatHom_eSum_tmul, sortedIdem, sortedSet_add hν hν']
  set O := mk k (powerQ Q (n + 1)) (powX Λ) (ν + ν') (eSum _ (concatSet ν ν'))
  have hO : Cv 1 = O := by
    rw [hCv, map_one]
    rfl
  have hOidem : O * O = O := ((eSum_idem (Q := powerQ Q (n + 1)) (concatSet ν ν')).map
    (mk k (powerQ Q (n + 1)) (powX Λ) (ν + ν'))).eq
  have hEO : sortedIdem Q Λ (ν + ν') * O = sortedIdem Q Λ (ν + ν') := by
    rw [← hE, ← hO, ← map_mul, mul_one]
  have hOE : O * sortedIdem Q Λ (ν + ν') = sortedIdem Q Λ (ν + ν') := by
    rw [← hE, ← hO, ← map_mul, one_mul]
  refine ⟨?_, fun z => ?_⟩
  · rw [NonUnitalAlgHom.comp_apply, Algebra.TensorProduct.one_def, tensorMapNonUnital_tmul,
      toNonUnitalAlgHom_apply, map_one, hφ.1, hE]
  · have hc : O * (O * z * O) * O = O * z * O := by
      rw [← mul_assoc, ← mul_assoc, hOidem, mul_assoc, mul_assoc, mul_assoc, hOidem, ← mul_assoc]
    obtain ⟨w, hw⟩ := cycConcatHom_surjective (powX Λ) hsym hdisj hQ1
      (Corner.mk (idem := (eSum_idem (Q := powerQ Q (n + 1)) (concatSet ν ν')).map
        (mk k (powerQ Q (n + 1)) (powX Λ) (ν + ν'))) (O * z * O) hc)
    have hw' : Cv w = O * z * O := by rw [hCv, hw]; rfl
    obtain ⟨y, hy⟩ := exists_tensorMapNonUnital_eq ρ.toNonUnitalAlgHom φ hρ hφ.2 w
    refine ⟨y, ?_⟩
    rw [NonUnitalAlgHom.comp_apply, hy, map_mul, map_mul, hE, hw', ← mul_assoc, ← mul_assoc,
      hEO, mul_assoc, mul_assoc, hOE, ← mul_assoc]

omit [DecidableEq I] in
theorem copy_zero_of_mem {μ : Multiset I} :
    ∀ c ∈ μ.map (Prod.mk (0 : Fin (n + 1))), c.1 = 0 :=
  fun c hc => by obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hc; rfl

omit [DecidableEq I] in
theorem copy_ne_zero_of_mem {γ : Multiset (Fin n × I)} :
    ∀ c ∈ γ.map (fun c => (c.1.succ, c.2)), c.1 ≠ 0 :=
  fun c hc => by obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hc; exact Fin.succ_ne_zero _

/-- The nonunital algebra map of a cyclotomic quotient as a map out of a type of the form
`CycKLR`, transported along an equality of multisets. -/
noncomputable def castCycHom {J : Type*} [DecidableEq J] {P : J → J → MvPolynomial (Fin 2) k}
    (a : J → Polynomial k) {β δ : Multiset J} (h : β = δ) :
    CycKLR k P a β →ₙₐ[k] CycKLR k P a δ :=
  (CyclotomicAction.castCyc P a h).toAlgHom.toNonUnitalAlgHom

theorem castCycHom_apply {J : Type*} [DecidableEq J] {P : J → J → MvPolynomial (Fin 2) k}
    (a : J → Polynomial k) {β δ : Multiset J} (h : β = δ) (r : CycKLR k P a β) :
    castCycHom a h r = CyclotomicAction.castCyc P a h r :=
  rfl

/-- The copy-sorted corner map, by induction on the number of copies: for `n + 1` copies, the
reindexed cyclotomic quotient of copy `0` concatenated with the reindexed map of the other
copies. -/
noncomputable def copyCornerMap :
    ∀ {n : ℕ} (Λ : Fin n → I → ℕ) (μ : Fin n → Multiset I),
      (⨂[k] j, CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i) (μ j)) →ₙₐ[k]
        CycKLR k (powerQ Q n) (powX Λ) (assemble μ)
  | 0, _, _ => (PiTensorProduct.liftCommuting (fun i => i.elim0) fun i => i.elim0).toNonUnitalAlgHom
  | n + 1, Λ, μ =>
    let A := fun r : Fin (n + 1) =>
      CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ r i) (μ r)
    (castCycHom (powX Λ) (assemble_succ μ).symm).comp
      ((cycConcatVal (powX Λ) (disj_of_copy copy_zero_of_mem copy_ne_zero_of_mem)
        (powerQ_eq_one_of_copy copy_zero_of_mem copy_ne_zero_of_mem)).comp
        ((tensorMapNonUnital (reindexZero Λ (μ 0)).toAlgHom.toNonUnitalAlgHom
          ((reindexSucc Λ _).toAlgHom.toNonUnitalAlgHom.comp
            (copyCornerMap (fun j => Λ j.succ) (fun j => μ j.succ)))).comp
          (PiTensorProduct.consAlgEquiv k A).toAlgHom.toNonUnitalAlgHom))

theorem isCopyCornerMap_castCycHom {Λ : Fin n → I → ℕ} {β δ : Multiset (Fin n × I)}
    (h : β = δ) {T : Type*} [Ring T] [Algebra k T]
    {φ : T →ₙₐ[k] CycKLR k (powerQ Q n) (powX Λ) β} (hφ : IsCopyCornerMap φ) :
    IsCopyCornerMap ((castCycHom (powX Λ) h).comp φ) := by
  subst h
  exact hφ

theorem isCopyCornerMap_comp_algEquiv {Λ : Fin n → I → ℕ} {β : Multiset (Fin n × I)}
    {T T' : Type*} [Ring T] [Algebra k T] [Ring T'] [Algebra k T'] (e : T' ≃ₐ[k] T)
    {φ : T →ₙₐ[k] CycKLR k (powerQ Q n) (powX Λ) β} (hφ : IsCopyCornerMap φ) :
    IsCopyCornerMap (φ.comp e.toAlgHom.toNonUnitalAlgHom) := by
  refine ⟨?_, fun z => ?_⟩
  · change φ (e 1) = _
    rw [map_one]
    exact hφ.1
  · obtain ⟨x, hx⟩ := hφ.2 z
    refine ⟨e.symm x, ?_⟩
    change φ (e (e.symm x)) = _
    rw [e.apply_symm_apply]
    exact hx

/-- **The copy-sorted corner map is onto the copy-sorted corner.** -/
theorem isCopyCornerMap_copyCornerMap (hP : IsRouquierQ C Q) :
    ∀ {n : ℕ} (Λ : Fin n → I → ℕ) (μ : Fin n → Multiset I),
      IsCopyCornerMap (copyCornerMap (k := k) (Q := Q) Λ μ)
  | 0, Λ, μ => by
    have h0 : assemble μ = 0 := by simp [assemble]
    have hnil : ∀ s : Seq (assemble μ), List.ofFn s.1 = [] := fun s =>
      (Multiset.coe_eq_zero _).1 ((coe_ofFn_seq s).trans h0)
    have hsorted : sortedSet (assemble μ) = Finset.univ := by
      ext s
      simp only [mem_sortedSet, Finset.mem_univ, iff_true, hnil s]
      exact List.Pairwise.nil
    have hE : sortedIdem Q Λ (assemble μ) = 1 := by
      rw [sortedIdem, hsorted, eSum, sum_e, map_one]
    have : FiniteDimensional k (CycKLR k (powerQ Q 0) (powX Λ) (assemble μ)) :=
      finiteDimensional_of_isRouquierQ (isRouquierQ_powerQ hP) (fun c : Fin 0 × I => Λ c.1 c.2)
        (assemble μ)
    have hcard : Fintype.card (Seq (assemble μ)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨KLRAlgebra.Seq.ofList [] (by rw [h0]; rfl),
        fun s => seq_ext_ofFn (by rw [hnil, hnil])⟩
    have hdim : Module.finrank k (CycKLR k (powerQ Q 0) (powX Λ) (assemble μ)) = 1 := by
      rw [finrank_eq_sum_corner]
      have hp : ∀ p : Seq (assemble μ) × Seq (assemble μ),
          Module.finrank k (corner k (powerQ Q 0) (powX Λ) p.1 p.2) = 1 := fun p => by
        apply Nat.cast_injective (R := ℤ)
        rw [powerCyc_X_pow,
          finrank_corner_eq_evalOne (fun c : Fin 0 × I => Λ c.1 c.2) (isRouquierQ_powerQ hP),
          hnil, hnil, huShiPolynomial_nil, map_one, Nat.cast_one]
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, smul_eq_mul,
        mul_one]
    have := Module.nontrivial_of_finrank_eq_succ hdim
    have hspan := (finrank_eq_one_iff_of_nonzero'
      (1 : CycKLR k (powerQ Q 0) (powX Λ) (assemble μ)) one_ne_zero).1 hdim
    refine ⟨?_, fun z => ?_⟩
    · change PiTensorProduct.liftCommuting (fun i => i.elim0) (fun i => i.elim0) 1 = _
      rw [hE, map_one]
    · obtain ⟨c, hc⟩ := hspan z
      refine ⟨c • 1, ?_⟩
      change PiTensorProduct.liftCommuting (fun i => i.elim0) (fun i => i.elim0) (c • 1) = _
      rw [hE, one_mul, mul_one, map_smul, map_one, hc]
  | n + 1, Λ, μ => by
    obtain ⟨h1', hs'⟩ :=
      isCopyCornerMap_copyCornerMap hP (fun j => Λ j.succ) (fun j => μ j.succ)
    set φ' := copyCornerMap (k := k) (Q := Q) (fun j => Λ j.succ) (fun j => μ j.succ)
    set R := reindexSucc (Q := Q) Λ (assemble fun j => μ j.succ)
    have hRE : R (sortedIdem Q (fun j => Λ j.succ) (assemble fun j => μ j.succ)) =
        sortedIdem Q Λ ((assemble fun j => μ j.succ).map fun c => (c.1.succ, c.2)) := by
      rw [sortedIdem, sortedIdem, eSum, eSum, map_sum, map_sum, map_sum, sortedSet_map_succ,
        Finset.sum_image fun x _ y _ h => (Seq.map_bijective succ_injective_prod _).1 h]
      exact Finset.sum_congr rfl fun s _ => reindexSucc_e Λ _ s
    have hφ'' : IsCopyCornerMap (R.toAlgHom.toNonUnitalAlgHom.comp φ') := by
      refine ⟨?_, fun z => ?_⟩
      · rw [NonUnitalAlgHom.comp_apply, h1']
        exact hRE
      · obtain ⟨x, hx⟩ := hs' (R.symm z)
        refine ⟨x, ?_⟩
        rw [NonUnitalAlgHom.comp_apply, hx]
        change R _ = _
        rw [map_mul, map_mul, hRE, AlgEquiv.apply_symm_apply]
    exact isCopyCornerMap_castCycHom (assemble_succ μ).symm (isCopyCornerMap_comp_algEquiv _
      (isCopyCornerMap_concat hP Λ copy_zero_of_mem copy_ne_zero_of_mem
        (reindexZero (Q := Q) Λ (μ 0)).toAlgHom (reindexZero (Q := Q) Λ (μ 0)).surjective _ hφ''))

/-- **The copy-sorted corner of the cyclotomic KLR algebra of `g^{⊕n}`** (Webster,
arXiv:1309.3796v3, Corollary 5.27, at the level of the algebras). Over a field, for Rouquier
parameters `Q` of `g` and cyclotomic polynomials `X^{Λ_j(i)}`, for the multiset `β` of colours
with parts `μ_j` in the copies, the nonunital algebra map `copyCornerMap :
⊗_j R^{Λ_j}(μ_j) → R^Λ(β)`, which takes `1` to the copy-sorted idempotent `E` and has image the
corner `E R^Λ(β) E` (`isCopyCornerMap_copyCornerMap`), is injective. -/
theorem copyCornerMap_injective (hP : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    (μ : Fin n → Multiset I) : Function.Injective (copyCornerMap (k := k) (Q := Q) Λ μ) := by
  obtain ⟨h1, hs⟩ := isCopyCornerMap_copyCornerMap (k := k) (Q := Q) hP Λ μ
  set φ := copyCornerMap (k := k) (Q := Q) Λ μ
  have hFD := fun j => finiteDimensional_of_isRouquierQ hP (Λ j) (μ j)
  have : FiniteDimensional k
      (⨂[k] j, CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i) (μ j)) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun j => Module.finBasis k _)
  have hrange : LinearMap.range φ.linear =
      cornerSpace k (sortedIdem Q Λ (assemble μ)) (sortedIdem Q Λ (assemble μ)) := by
    ext z
    rw [LinearMap.mem_range, mem_cornerSpace]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨φ x, ?_⟩
      change sortedIdem Q Λ (assemble μ) * (φ x * sortedIdem Q Λ (assemble μ)) = φ x
      rw [← h1, ← map_mul, ← map_mul, mul_one, one_mul]
    · rintro ⟨b, rfl⟩
      obtain ⟨x, hx⟩ := hs b
      exact ⟨x, by rw [← mul_assoc]; exact hx⟩
  have hE : sortedIdem Q Λ (assemble μ) =
      ∑ u, mk k (powerQ Q n) (powX Λ) (assemble μ) (e (concatSeq u)) := by
    rw [sortedIdem, eSum_sortedSet, map_sum]
  have hdim := finrank_copySortedCorner hP Λ (assemble μ)
  rw [← powerCyc_X_pow, ← hE, ← hrange] at hdim
  have hprod : ∏ j, Module.finrank k (CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i)
      (copyPart (assemble μ) j)) =
      Module.finrank k (⨂[k] j, CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i)
        (μ j)) := by
    rw [finrank_piTensorProduct]
    exact Finset.prod_congr rfl fun j _ => by rw [copyPart_assemble]
  rw [hprod] at hdim
  have hker := LinearMap.finrank_range_add_finrank_ker φ.linear
  rw [hdim] at hker
  have h0 : Module.finrank k (LinearMap.ker φ.linear) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h0
  exact LinearMap.ker_eq_bot.1 h0

end Corner

/-! ### The copy-sorted idempotent is full -/

section Full

open TypeA

variable {k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

omit [DecidableEq I] in
/-- The weighted sum `Σ_a a · copy(t_a)` of the copies of a sequence. -/
def copyMoment {β : Multiset (Fin n × I)} (t : Seq β) : ℕ :=
  ∑ a : Fin (Multiset.card β), (a : ℕ) * ((t.1 a).1 : ℕ)

omit [DecidableEq I] in
theorem copyMoment_le {β : Multiset (Fin n × I)} (t : Seq β) :
    copyMoment t ≤ Multiset.card β * (Multiset.card β * n) := by
  calc copyMoment t ≤ ∑ _a : Fin (Multiset.card β), Multiset.card β * n :=
        Finset.sum_le_sum fun a _ => Nat.mul_le_mul a.2.le (t.1 a).1.2.le
    _ = _ := by simp

omit [DecidableEq I] in
/-- Crossing two adjacent strands of decreasing copies increases the copy moment. -/
theorem copyMoment_lt {β : Multiset (Fin n × I)} (t : Seq β) {j : ℕ}
    (hj : j + 1 < Multiset.card β)
    (hlt : (t.1 ⟨j + 1, hj⟩).1 < (t.1 ⟨j, by omega⟩).1) :
    copyMoment t < copyMoment (sadj (Multiset.card β) j • t) := by
  set J : Fin (Multiset.card β) := ⟨j, by omega⟩
  set J1 : Fin (Multiset.card β) := ⟨j + 1, hj⟩
  have hJ : J1 ∈ Finset.univ.erase J := Finset.mem_erase.2 ⟨by simp [J, J1, Fin.ext_iff], by simp⟩
  have hsplit : ∀ g : Fin (Multiset.card β) → ℕ,
      ∑ a, g a = g J + (g J1 + ∑ a ∈ (Finset.univ.erase J).erase J1, g a) := fun g => by
    rw [Finset.add_sum_erase _ _ hJ, Finset.add_sum_erase _ _ (Finset.mem_univ J)]
  have hval : ∀ a, (sadj (Multiset.card β) j • t).1 a = t.1 (sadj (Multiset.card β) j a) :=
    fun a => by rw [Seq.smul_apply, ← Equiv.Perm.inv_def, sadj_inv]
  rw [copyMoment, copyMoment, hsplit, hsplit (fun a => (a : ℕ) * _), hval, hval,
    sadj_apply_left hj, sadj_apply_right hj]
  have hrest : ∑ a ∈ (Finset.univ.erase J).erase J1, (a : ℕ) * ((t.1 a).1 : ℕ) =
      ∑ a ∈ (Finset.univ.erase J).erase J1,
        (a : ℕ) * (((sadj (Multiset.card β) j • t).1 a).1 : ℕ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 := Finset.ne_of_mem_erase ha
    have ha2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    rw [hval, sadj_apply_of_ne a (fun h => ha2 (Fin.ext h)) (fun h => ha1 (Fin.ext h))]
  rw [hrest]
  have hlt' : ((t.1 J1).1 : ℕ) < ((t.1 J).1 : ℕ) := hlt
  simp only [J, J1] at hlt' ⊢
  nlinarith

omit [DecidableEq I] in
theorem copy_le_of_adjacent {β : Multiset (Fin n × I)} (t : Seq β)
    (h : ∀ j (hj : j + 1 < Multiset.card β), (t.1 ⟨j, by omega⟩).1 ≤ (t.1 ⟨j + 1, hj⟩).1) :
    ∀ d (a b : Fin (Multiset.card β)), (b : ℕ) = a + d → (t.1 a).1 ≤ (t.1 b).1
  | 0, a, b, hab => by rw [show b = a from Fin.ext (by omega)]
  | d + 1, a, b, hab => by
    have hb : (b : ℕ) - 1 + 1 < Multiset.card β := by omega
    have := copy_le_of_adjacent t h d a ⟨b - 1, by omega⟩ (by show (b : ℕ) - 1 = a + d; omega)
    have hbe : (⟨(b : ℕ) - 1 + 1, hb⟩ : Fin (Multiset.card β)) = b := Fin.ext (by
      show (b : ℕ) - 1 + 1 = b
      omega)
    have h2 := h (b - 1) hb
    rw [hbe] at h2
    exact this.trans h2

/-- **Every sequence idempotent factors through a copy-sorted one.** For the parameters of
`g^{⊕n}`, every `e(𝐭)` is `b e(𝐬) c` for a sequence `𝐬` sorted by copy: crossings of strands of
different copies square to the identity, since `Q = 1` across copies. -/
theorem exists_e_eq_mul_e_sorted {β : Multiset (Fin n × I)} (t : Seq β) :
    ∃ s ∈ sortedSet β, ∃ b c : KLRAlgebra k (powerQ Q n) β, e t = b * e s * c := by
  suffices h : ∀ d (t : Seq β),
      Multiset.card β * (Multiset.card β * n) - copyMoment t = d →
        ∃ s ∈ sortedSet β, ∃ b c : KLRAlgebra k (powerQ Q n) β, e t = b * e s * c from
    h _ t rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t hd
    by_cases hs : t ∈ sortedSet β
    · exact ⟨t, hs, 1, 1, by rw [one_mul, mul_one]⟩
    obtain ⟨j, hj, hlt⟩ : ∃ j, ∃ hj : j + 1 < Multiset.card β,
        (t.1 ⟨j + 1, hj⟩).1 < (t.1 ⟨j, by omega⟩).1 := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      refine hs (mem_sortedSet.2 ?_)
      rw [IsCopySorted, List.pairwise_ofFn]
      intro a b hab
      exact copy_le_of_adjacent t hcon (b - a) a b (by omega)
    have hM := copyMoment_lt t hj hlt
    have hle := copyMoment_le (sadj (Multiset.card β) j • t)
    obtain ⟨s, hs', b, c, he⟩ := ih _ (by omega) (sadj (Multiset.card β) j • t) rfl
    refine ⟨s, hs', ψ j * b, c * ψ j, ?_⟩
    have hne : t.1 ⟨j, by omega⟩ ≠ t.1 ⟨j + 1, hj⟩ := fun h => hlt.ne (by rw [h])
    have hQ1 : powerQ Q n (t.1 ⟨j, by omega⟩) (t.1 ⟨j + 1, hj⟩) = 1 := by
      rw [powerQ, ite_eq_right_iff]
      exact fun h => absurd h hlt.ne'
    rw [← ψ_mul_ψ_mul_e_of_one j hj hne hQ1, mul_assoc, ψ_mul_e, he]
    simp only [mul_assoc]

/-- **The copy-sorted idempotent is full**: `Σ_l b_l E c_l = 1` in `R^Λ(β)`. -/
theorem exists_sum_mul_sortedIdem_mul_eq_one (Λ : Fin n → I → ℕ) (β : Multiset (Fin n × I)) :
    ∃ (m : ℕ) (b c : Fin m → CycKLR k (powerQ Q n) (powX Λ) β),
      ∑ l, b l * sortedIdem Q Λ β * c l = 1 := by
  choose s hs b c hbc using fun t : Seq β => exists_e_eq_mul_e_sorted (Q := Q) t
  set R := mk k (powerQ Q n) (powX Λ) β
  refine ⟨Fintype.card (Seq β), fun l => R (b ((Fintype.equivFin _).symm l) *
    e (s ((Fintype.equivFin _).symm l))), fun l => R (c ((Fintype.equivFin _).symm l)), ?_⟩
  rw [Equiv.sum_comp (Fintype.equivFin _).symm
    (fun t => R (b t * e (s t)) * sortedIdem Q Λ β * R (c t))]
  rw [← map_one R, ← sum_e, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hbc t, sortedIdem, ← map_mul, ← map_mul, mul_assoc (b t) (e (s t)), e_mul_eSum]
  simp only [hs t, ite_true]

end Full

end Categorification.TensorProductCategorification
