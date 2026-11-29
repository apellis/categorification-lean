/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CutWordMaskTags
import Categorification.WeightedKLR.Rigidity.GradedCutStandardization
import Categorification.WeightedKLR.Rigidity.OrderedFactorwiseCut
import Categorification.WeightedKLR.RedStrands.DividedProjectives
import Categorification.WeightedKLR.RedStrands.TensorLatticeCoordinates

/-!
# Word characters of partial standardizations at a cut

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
partial standardization `𝕊^{λ_1…λ_a; λ_{a+1}…λ_{a+r}}` after Definition 5.4) and §4.7: if the
word characters of `X` (first `a` red strands) and `Y` (last `r` red strands) are given by
functionals `f` and `g` on the ordinary tensor-word vectors, each vanishing on words of other
black content, then the word character of `𝕊(X ⊠ Y)` at the loading of a tensor word `w` is
`(f ⊗ g)` of the split `tensorSplit (barOrdinaryWord w)` of the ordinary vector of `w`
(`cutStandardization_word_eq_factorTensorTest`). This is the analogue for `r ≥ 1` red strands in
the second block of `standardizationTestAt_word_of_wordCharacters` (one red strand, cyclotomic
second factor), and the step of the proof of Proposition 7.20 that computes the class of
`𝕊^{λ_1…λ_j; μ μ*}` (with `r = 2`).

The proof matches three expansions:
* the graded character of `𝕊(X ⊠ Y)` is a sum over the shuffles of the two blocks with the
  affine shuffle degrees (`gdimPoly_cutStandardization_extTensor`, Khovanov–Lauda I,
  arXiv:0803.4121v2, Lemma 2.20); only shuffles whose second word starts with the red strand
  `a + 1` contribute (`gdimPoly_cutSuffixProjection_eq_zero`);
* these shuffles correspond to the masks of the strands after the red strand `a + 1`
  (`lastRedShuffleMaskEquiv`);
* the split of the ordinary vector is the sum over the same masks (`tensorSplit_barOrdinaryWord`),
  and the affine degree of a shuffle is the exponent of its mask (`cut_indShuffleDegree`,
  `labelCrossing_eq_degΨ`, `cutExponent_eq_shuffleCrossingSum`).

## Main results

* `shuffleCrossingSum_indShuffleDegree`, `cut_indShuffleDegree`.
* `gdimPoly_cutSuffixProjection_eq_zero`.
* `cutStandardization_word_eq_factorTensorTest`, `cutStandardization_word_eq_orderedFactorwise`.
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open KLR KLRAlgebra Categorification.Graded QuantumGroup KL2 LieLean LieLean.QuantumGroup
open LieLean.QuantumGroup.GrandLoop LusztigF
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Lists

variable {J : Type*}

theorem shuffleCrossingSum_false_prepend (f : J → J → ℤ) (p : List J) (t : List (J × Bool)) :
    shuffleCrossingSum f (p.map (fun z => (z, false)) ++ t) = shuffleCrossingSum f t := by
  induction p with
  | nil => rfl
  | cons x p ih => simpa [shuffleCrossingSum] using ih

theorem shuffleCrossingSum_congr {f g : J → J → ℤ} (t : List (J × Bool))
    (h : ∀ x y, (y, false) ∈ t → f x y = g x y) :
    shuffleCrossingSum f t = shuffleCrossingSum g t := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨x, d⟩ := z
    simp only [shuffleCrossingSum]
    rw [ih (fun x' y hy => h x' y (List.mem_cons_of_mem _ hy))]
    congr 2
    refine congrArg List.sum (List.map_congr_left ?_)
    intro z hz
    obtain ⟨y, e⟩ := z
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact h x y (List.mem_cons_of_mem _ hz)
    · rfl

theorem maskInv_eq_shuffleCrossingSum {n : ℕ} (f : J → J → ℤ) (w : Fin n → J)
    (b : Fin n → Bool) :
    PreF.maskInv f w b = shuffleCrossingSum f (List.ofFn fun j => (w j, b j)) := by
  induction n with
  | zero => simp [PreF.maskInv, shuffleCrossingSum]
  | succ n ih =>
    rw [List.ofFn_succ, shuffleCrossingSum, ← ih]
    unfold PreF.maskInv
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ, List.map_ofFn, List.sum_ofFn]
      simp only [lt_irrefl, false_and, ↓reduceIte, zero_add, Fin.succ_pos, true_and,
        Function.comp_apply]
      cases b 0
      · simp
      · simp
        apply Finset.sum_congr rfl
        intro j _
        cases b j.succ <;> simp
    · apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_succ]
      simp only [Fin.not_lt_zero, false_and, ↓reduceIte, zero_add, Fin.succ_lt_succ_iff]

theorem mem_of_mem_maskSubword {x : J} {d : Bool} {t : List (J × Bool)}
    (h : x ∈ maskSubword d t) : x ∈ t.map Prod.fst := by
  obtain ⟨z, hz, he⟩ := List.mem_filterMap.1 h
  split_ifs at he
  cases he
  exact List.mem_map_of_mem hz

theorem tagMask_map_fst (s : List J) (c : Fin s.length → Bool) :
    (tagMask s c).map Prod.fst = s := by
  simp [tagMask, List.map_ofFn, Function.comp_def]

theorem zip_ofFn_eq_tagMask (s : List J) (c : Fin s.length → Bool) :
    s.zip (List.ofFn c) = tagMask s c := by
  apply List.ext_getElem
  · simp [tagMask]
  · intro j h₁ h₂
    simp [tagMask]

theorem maskSubword_lastRedMask (d : Bool) (p : List J) (r : J) (s : List J)
    (c : Fin s.length → Bool) :
    maskSubword d (lastRedMask p r s c) =
      (if d then [] else p) ++ maskSubword d ((r, true) :: tagMask s c) := by
  rw [lastRedMask, maskSubword_append]
  congr 1
  induction p with
  | nil => cases d <;> rfl
  | cons x p ih => cases d <;> simp_all [maskSubword]

theorem bitSum_cons {M : Type*} [AddCommMonoid M] (N : ℕ) (F : List Bool → M) :
    bitSum (N + 1) F = bitSum N (fun l => F (false :: l) + F (true :: l)) := by
  unfold bitSum
  refine (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)).symm _
    (fun p => F (List.ofFn (Fin.consEquiv (fun _ => Bool) p)))
    (fun c => by rw [Equiv.apply_symm_apply])).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

end Lists

section Degree

variable {I : Type} [DecidableEq I] {k : Type*} [Field k] {n : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k}

omit [DecidableEq I] in
theorem shuffleCrossingSum_indShuffleDegree {J : Type} [DecidableEq J]
    {Q' : J → J → MvPolynomial (Fin 2) k} (G : GradingDatum Q')
    {μ ν : Multiset J} (s : Seq (μ + ν)) (u : ShuffleOf μ ν s) :
    G.indShuffleDegree u.1 s = shuffleCrossingSum (fun x y => G.degΨ y x) (shuffleTags s u) := by
  rw [GradingDatum.indShuffleDegree_eq_maskInv, maskInv_eq_shuffleCrossingSum]
  rfl

variable (Λ : Fin n → I →₀ ℕ) (C : CartanDatum I) (hQ : IsRouquierQ C Q)
local notation "G" => stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hQ)

omit [DecidableEq I] in
/-- The crossing degree of an earlier strand of the second block with a later black strand of
the first block is the `Δ̄`-exponent `labelCrossing`. -/
theorem labelCrossing_eq_degΨ {Y : Type*} [AddCommGroup Y] {R : C.toLusztig.RootDatum Y}
    (wt : Fin n → Dom R) (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : I ⊕ Fin n) (i : I) : labelCrossing wt x (.inl i) = (G).degΨ (.inl i) x := by
  have hd : (C.toLusztig.d i : ℤ) = C.dot i i / 2 := by
    have h := C.toLusztig.two_mul_d i
    change 2 * (C.toLusztig.d i : ℤ) = C.dot i i at h
    omega
  cases x with
  | inl j =>
    have h := shuffleExponent_eq_crossings (R := R) 0 [j] i
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_sub,
      AddMonoidHom.zero_apply, mul_zero] at h
    change (-R.root j) (ktilde R i) = -C.dot i j
    rw [h]
    rfl
  | inr j =>
    have h := shuffleExponent_eq_crossings (R := R) (wt j).1 [] i
    simp only [List.map_nil, List.sum_nil, sub_zero] at h
    change (wt j).1 (ktilde R i) = C.dot i i / 2 * (Λ j i : ℤ)
    rw [h, highest, hd]

end Degree

section Standard

universe w
variable {I : Type} [DecidableEq I] {k : Type w} [Field k] {a b : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (a + (b + 1)) → I →₀ ℕ) (C : CartanDatum I)
  (hQ : IsRouquierQ C Q) (θ β : Multiset I)

local notation "G" => stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hQ)
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (b + 1)))
  (stendhalWeight a θ)
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (b + 1) β)
local notation "redCut" => (Sum.inr (Fin.natAdd a (0 : Fin (b + 1))) : I ⊕ Fin (a + (b + 1)))

omit [DecidableEq I] in
private theorem symmQ (h : IsRouquierQ C Q) : KLRSymm Q :=
  fun i j hij => (h.symm i j hij).symm

omit [DecidableEq I] in
theorem val_lt_of_inr_mem_left {j : Fin (a + (b + 1))} (h : (Sum.inr j) ∈ α) : j.val < a := by
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.1 h
  cases y with
  | inl => cases hy
  | inr y =>
    cases hy
    exact y.2

omit [DecidableEq I] in
theorem le_val_of_inr_mem_right {j : Fin (a + (b + 1))} (h : (Sum.inr j) ∈ δ) : a ≤ j.val := by
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.1 h
  cases y with
  | inl => cases hy
  | inr y =>
    cases hy
    exact Nat.le_add_right a y

/-- An idempotent of the second block whose loading does not start with the red strand `a + 1`
projects to zero; so the graded dimension of any module there vanishes. -/
theorem gdimPoly_cutSuffixProjection_eq_zero (G' : GradingDatum (stendhalQ Q Λ))
    (Y : GFin (tensorProductGrade (cutSuffixGrading Λ G') β)) (t : Seq δ)
    (ht : (List.ofFn t.1).head? ≠ some redCut) :
    gdimPoly (Graded.idem Y.grading (cutSuffixProjection Q Λ β (e t))) = 0 := by
  have hn : 0 < (δ).card := by simp [stendhalWeight]
  have he : cutSuffixProjection Q Λ β (e t) = 0 := by
    cases hl : t.lbl ⟨0, hn⟩ with
    | inl i =>
      exact redSubfamilyProjection_e_violated_ambient Q Λ (Fin.natAdd a)
        (Fin.natAdd_injective _ a) β t ⟨hn, by rw [hl]; rfl⟩
    | inr j =>
      apply redSubfamilyProjection_e_unordered_ambient Q Λ (Fin.natAdd a)
        (Fin.natAdd_injective _ a) β (Fin.strictMono_natAdd a) t
      intro ho
      have hmem : redCut ∈ δ := by
        refine Multiset.mem_map.2 ⟨.inr 0, ?_, rfl⟩
        simp [stendhalWeight]
      obtain ⟨q, _, hq⟩ := Multiset.mem_map.1 (show redCut ∈ Finset.univ.val.map t.1 by
        rw [t.2]; exact hmem)
      have hj : j ≠ Fin.natAdd a 0 := by
        rintro rfl
        apply ht
        rw [List.head?_eq_getElem?, List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hn)]
        exact congrArg some hl
      have hq0 : (⟨0, hn⟩ : Fin (δ).card) < q := by
        refine lt_of_le_of_ne (Nat.zero_le _) fun h0 => hj ?_
        have : q = ⟨0, hn⟩ := h0.symm
        subst this
        exact Sum.inr.inj (hl.symm.trans hq)
      have hlt := ho _ _ j (Fin.natAdd a 0) hq0 hl hq
      have hja := le_val_of_inr_mem_right (a := a) β (by rw [← hl]; exact t.mem _)
      exact absurd hlt (not_lt.2 (Fin.le_def.2 hja))
  rw [he]
  let := idemDecomposition Y.grading
    (𝒜 := tensorProductGrade (cutSuffixGrading Λ G') β) (Submodule.zero_mem _)
  let : Subsingleton (idemSubspace k Y.carrier
      (0 : TensorProductAlgebra k Q (Λ ∘ Fin.natAdd a) β)) :=
    ⟨fun x y => Subtype.ext (by
      have hx := mem_idemSubspace.1 x.2
      have hy := mem_idemSubspace.1 y.2
      rw [zero_smul] at hx hy
      exact hx.symm.trans hy)⟩
  ext d
  simp [gdimPoly_apply]
  exact Subsingleton.elim _ _


section Masks

omit [DecidableEq I] in
/-- The tags of a mask of the second block after the red strand `a + 1`. -/
theorem cutTags_cons_tagMask (w : TensorWord I (a + (b + 1))) {z : List (I ⊕ Fin (a + (b + 1)))}
    (hz : cutSuffix (b + 1) w = redCut :: z) (d : Bool) (c : Fin z.length → Bool) :
    cutTags (b + 1) w (d :: List.ofFn c) = (redCut, d) :: tagMask z c := by
  rw [cutTags, hz, List.zip_cons_cons, zip_ofFn_eq_tagMask]

omit [DecidableEq I] in
theorem length_cons_ofFn_cutSuffix (w : TensorWord I (a + (b + 1)))
    {z : List (I ⊕ Fin (a + (b + 1)))} (hz : cutSuffix (b + 1) w = redCut :: z) (d : Bool)
    (c : Fin z.length → Bool) : (d :: List.ofFn c).length = (cutSuffix (b + 1) w).length := by
  rw [hz]
  simp

omit [DecidableEq I] in
/-- The letters of the first block of the shuffle of a mask are the ordinary letters of the
first block of `cutTerm`. -/
theorem maskSubword_false_lastRedMask_cut (w : TensorWord I (a + (b + 1))) (hu : w.HasUnitBlacks)
    {z : List (I ⊕ Fin (a + (b + 1)))} (hz : cutSuffix (b + 1) w = redCut :: z)
    (c : Fin z.length → Bool) (hr : cutRedsRight (b + 1) w (true :: List.ofFn c) = true) :
    maskSubword false (lastRedMask ((expandDiv (cutPrefix (b + 1) w).blocks).map
        (Sum.map id (Fin.castAdd (b + 1)))) redCut z c) =
      (expandDiv (appendOrdinaryBlack (cutPrefix (b + 1) w)
        (cutLeft (b + 1) w (true :: List.ofFn c))).blocks).map
          (Sum.map id (Fin.castAdd (b + 1))) := by
  rw [maskSubword_lastRedMask, ← cutTags_cons_tagMask w hz,
    ← cutLeft_map_inl (b + 1) w hu _ (length_cons_ofFn_cutSuffix w hz _ c) hr,
    appendOrdinaryBlack_blocks, List.map_append, List.map_map]
  rfl

omit [DecidableEq I] in
/-- The letters of the second block of the shuffle of a mask are those of the second word of
`cutTerm`. -/
theorem maskSubword_true_lastRedMask_cut (w : TensorWord I (a + (b + 1))) (hu : w.HasUnitBlacks)
    {z : List (I ⊕ Fin (a + (b + 1)))} (hz : cutSuffix (b + 1) w = redCut :: z)
    (p : List (I ⊕ Fin (a + (b + 1)))) (c : Fin z.length → Bool)
    (hr : cutRedsRight (b + 1) w (true :: List.ofFn c) = true) :
    maskSubword true (lastRedMask p redCut z c) =
      (expandDiv (cutRight (b + 1) w (true :: List.ofFn c)).blocks).map
        (Sum.map id (Fin.natAdd a)) := by
  rw [maskSubword_lastRedMask, ← cutTags_cons_tagMask w hz,
    cutRight_labels (b + 1) w hu _ (length_cons_ofFn_cutSuffix w hz _ c) hr]
  rfl

omit [DecidableEq I] in
/-- If the first block of a mask has the letters of `α`, all strands of the second block
marked `false` are black. -/
theorem cutRedsRight_of_maskSubword (w : TensorWord I (a + (b + 1))) (hu : w.HasUnitBlacks)
    {z : List (I ⊕ Fin (a + (b + 1)))} (hz : cutSuffix (b + 1) w = redCut :: z)
    (hz' : ∀ j : Fin (a + (b + 1)), (.inr j : I ⊕ Fin (a + (b + 1))) ∈ z → a < j.val)
    (p : List (I ⊕ Fin (a + (b + 1)))) (c : Fin z.length → Bool)
    (h : (maskSubword false (lastRedMask p redCut z c) : Multiset _) = α) :
    cutRedsRight (b + 1) w (true :: List.ofFn c) = true := by
  rw [cutRedsRight_iff (b + 1) w hu _ (length_cons_ofFn_cutSuffix w hz _ c),
    cutTags_cons_tagMask w hz]
  intro x hx
  have hx' : x ∈ maskSubword false (tagMask z c) := by simpa [maskSubword] using hx
  have hα : x ∈ α := by
    rw [← h, Multiset.mem_coe, maskSubword_lastRedMask]
    exact List.mem_append_right _ hx
  have hzx : x ∈ z := by
    simpa only [tagMask_map_fst] using mem_of_mem_maskSubword hx'
  cases x with
  | inl => rfl
  | inr j => exact absurd (hz' j hzx) (not_lt.2 (val_lt_of_inr_mem_left θ hα).le)

omit [DecidableEq I] in
theorem coe_expandDiv_castAdd (p : TensorWord I a) (h : p.content.toMultiset = θ) :
    (((expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) : List _) : Multiset _) =
      α := by
  rw [← Multiset.map_coe, p.blocks_weight, h]

omit [DecidableEq I] in
theorem coe_expandDiv_natAdd (q : TensorWord I (b + 1)) (h : q.content.toMultiset = β) :
    (((expandDiv q.blocks).map (Sum.map id (Fin.natAdd a)) : List _) : Multiset _) = δ := by
  rw [← Multiset.map_coe, q.blocks_weight, h]

end Masks

omit [DecidableEq I] in
private theorem sum_supported {K M : Type*} [Fintype K] [AddCommMonoid M]
    (p : K → Prop) [DecidablePred p] (f : K → M) (hf : ∀ k, ¬ p k → f k = 0) :
    ∑ k, f k = ∑ k : {k // p k}, f k.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  suffices h : ∑ k : {k // ¬ p k}, f k.1 = 0 by rw [h, add_zero]
  exact Finset.sum_eq_zero fun k _ => hf k.1 k.2

section Character

variable {Y' : Type*} [AddCommGroup Y'] {R : C.toLusztig.RootDatum Y'}
  (wt : Fin (a + (b + 1)) → Dom R)
local notation "L" => RatFunc ℚ
local notation "v" => (RatFunc.X : L)
local notation "wtL" => fun j : Fin a => wt (Fin.castAdd (b + 1) j)
local notation "wtR" => fun j : Fin (b + 1) => wt (Fin.natAdd a j)

/-- **The affine degree of a shuffle at a cut is the exponent of its mask**: for a shuffle of
an ordinary loading whose second word starts with the red strand `a + 1`, with mask `c` on the
strands after it, the affine shuffle degree is `cutExponent` of `c`. -/
theorem cut_indShuffleDegree (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (G' : GradingDatum (stendhalQ Q Λ))
    (hG : ∀ (i : I) (x : I ⊕ Fin (a + (b + 1))), G'.degΨ (.inl i) x = (G).degΨ (.inl i) x)
    (w : TensorWord I (a + (b + 1))) (hu : w.HasUnitBlacks)
    {z : List (I ⊕ Fin (a + (b + 1)))} (hz : cutSuffix (b + 1) w = redCut :: z)
    (s : Seq (α + δ)) (u : ShuffleOf α δ s) (p : List (I ⊕ Fin (a + (b + 1))))
    (c : Fin z.length → Bool) (htags : lastRedMask p redCut z c = shuffleTags s u)
    (hr : cutRedsRight (b + 1) w (true :: List.ofFn c) = true) :
    G'.indShuffleDegree u.1 s = cutExponent (b + 1) w wt (true :: List.ofFn c) := by
  have hlen := length_cons_ofFn_cutSuffix w hz true c
  rw [shuffleCrossingSum_indShuffleDegree, ← htags, lastRedMask, shuffleCrossingSum_false_prepend,
    ← cutTags_cons_tagMask w hz, cutExponent_eq_shuffleCrossingSum (b + 1) w hu wt _ hlen hr]
  refine shuffleCrossingSum_congr _ fun x y hy => ?_
  have hl := (cutRedsRight_iff (b + 1) w hu _ hlen).1 hr y
    (List.mem_filterMap.2 ⟨(y, false), hy, by simp⟩)
  cases y with
  | inl i => exact ((labelCrossing_eq_degΨ Λ C hQ wt highest x i).trans (hG i x).symm).symm
  | inr => cases hl

/-- **Word character of a partial standardization at a cut** (Webster, arXiv:1309.3796v3,
§5.1 and §4.7, (5.10); Khovanov–Lauda I, arXiv:0803.4121v2, Lemma 2.20). Let `X` be a finite
graded module over the algebra of the first `a` red strands and `Y` one over the algebra of the
last `b + 1` red strands. If the graded dimensions of `X` and `Y` at the ordinary loadings of
tensor words are the values of functionals `f` and `g` on the ordinary vectors of the words
(evaluated at `q`), each vanishing on words of other black content, then the graded dimension
of `𝕊(X ⊠ Y)` at the ordinary loading of every tensor word `w` is `f ⊗ g` of the split
`tensorSplit (barOrdinaryWord w)`. The weights `wt` are those of the red strands (`highest`).
The grading `G'` of all strands may be any grading datum with Webster's degrees for crossings
with a black strand (`hG`). -/
theorem cutStandardization_word_eq_factorTensorTest_of_degΨ_eq
    (G' : GradingDatum (stendhalQ Q Λ))
    (hG : ∀ (i : I) (x : I ⊕ Fin (a + (b + 1))), G'.degΨ (.inl i) x = (G).degΨ (.inl i) x)
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ G') θ))
    (Y : GFin (tensorProductGrade (cutSuffixGrading Λ G') β))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (f : TensorSpace wtL →ₗ[L] L) (g : TensorSpace wtR →ₗ[L] L)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        f (barOrdinaryWord p wtL))
    (hY : ∀ (q : TensorWord I (b + 1)) (t : Seq δ),
      List.ofFn t.1 = (expandDiv q.blocks).map (Sum.map id (Fin.natAdd a)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading (cutSuffixProjection Q Λ β (e t)))) =
        g (barOrdinaryWord q wtR))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ → f (barOrdinaryWord p wtL) = 0)
    (hY0 : ∀ q : TensorWord I (b + 1), q.content.toMultiset ≠ β → g (barOrdinaryWord q wtR) = 0)
    (w : TensorWord I (a + (b + 1))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (cutStandardGFin Λ G' θ β (symmQ C hQ) (X.extTensor Y)).grading
      (TensorProductAlgebra.mk Q Λ (θ + β) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ β) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      factorTensorTest (fun _ : Unit => f) (fun _ : Unit => g) () ()
        (tensorSplit wt (barOrdinaryWord w wt)) := by
  classical
  have hu : w.unitBlacks.HasUnitBlacks := w.unitBlacks_hasUnitBlacks
  obtain ⟨z, hz₀, hz'⟩ := cutSuffix_succ_eq_cons b w.unitBlacks
  have hz : cutSuffix (b + 1) w.unitBlacks = redCut :: z := hz₀
  set P := (expandDiv (cutPrefix (b + 1) w.unitBlacks).blocks).map
    (Sum.map (id : I → I) (Fin.castAdd (b + 1))) with hPdef
  have hs : List.ofFn s.1 = P ++ redCut :: z := by
    rw [hw, ← w.expandDiv_unitBlacks, expandDiv_blocks_cut, hz]
  have hP : redCut ∉ P := by
    intro h
    obtain ⟨y, _, hy⟩ := List.mem_map.1 h
    cases y with
    | inl => cases hy
    | inr y =>
      have h1 := congrArg Fin.val (Sum.inr.inj hy)
      have h2 := y.2
      simp at h1
      omega
  have hZ : redCut ∉ z := fun h => absurd (hz' _ h) (by simp)
  let E := lastRedShuffleMaskEquiv s P redCut z hs hP hZ
  -- the left side as a sum over shuffles
  rw [gdimPoly_cutStandardization_extTensor Λ G' θ β (symmQ C hQ) X Y s ho, map_sum]
  simp only [map_mul, integralLaurentEval_T]
  -- the right side as a sum over masks
  rw [← w.barOrdinaryWord_unitBlacks wt, tensorSplit_barOrdinaryWord (b + 1) _ hu wt,
    map_bitSum, show (cutSuffix (b + 1) w.unitBlacks).length = z.length + 1 by rw [hz]; rfl,
    bitSum_cons, bitSum]
  have hfalse : ∀ c : Fin z.length → Bool,
      cutTerm (b + 1) w.unitBlacks wt (false :: List.ofFn c) = 0 := by
    intro c
    rw [cutTerm, ite_eq_right_iff]
    intro h
    exfalso
    have := (cutRedsRight_iff (b + 1) _ hu _ (length_cons_ofFn_cutSuffix _ hz false c)).1 h
      redCut (by rw [cutTags_cons_tagMask _ hz]; simp [maskSubword])
    simp at this
  simp only [hfalse, map_zero, zero_add]
  let fits (c : Fin z.length → Bool) : Prop :=
    (maskSubword false (lastRedMask P redCut z c) : Multiset _) = α ∧
      (maskSubword true (lastRedMask P redCut z c) : Multiset _) = δ
  rw [sum_supported (fun u : ShuffleOf α δ s => (List.ofFn u.split.2.1).head? = some redCut) _
      (fun u hn => by
        rw [gdimPoly_cutSuffixProjection_eq_zero (Λ := Λ) (β := β) _ Y _ hn, map_zero, mul_zero,
          mul_zero]),
    sum_supported fits _ (fun c hc => ?_), ← E.sum_comp]
  · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun u _ => ?_
    have htags := lastRedShuffleMaskEquiv_tags s P redCut z hs hP hZ u
    have hfit := (E u).2
    change lastRedMask P redCut z (E u).1 = _ at htags
    have hr := cutRedsRight_of_maskSubword θ _ hu hz hz' P _ hfit.1
    simp only [cutTerm, hr, ↓reduceIte]
    rw [LinearMap.map_smul, factorTensorTest_tmul, smul_eq_mul,
      cut_indShuffleDegree Λ C hQ θ β wt highest G' hG _ hu hz s u.1 P _ htags hr]
    congr 2
    · refine hX _ _ ?_
      rw [u.1.ofFn_split_fst, ← maskSubword_shuffleTags, ← htags,
        maskSubword_false_lastRedMask_cut _ hu hz _ hr]
    · refine hY _ _ ?_
      rw [u.1.ofFn_split_snd, ← maskSubword_shuffleTags, ← htags,
        maskSubword_true_lastRedMask_cut _ hu hz P _ hr]
  · by_cases hr : cutRedsRight (b + 1) w.unitBlacks (true :: List.ofFn c) = true
    · simp only [cutTerm, hr, ↓reduceIte]
      rw [LinearMap.map_smul, factorTensorTest_tmul, smul_eq_mul]
      by_cases hl : (maskSubword false (lastRedMask P redCut z c) : Multiset _) = α
      · rw [hY0, mul_zero, mul_zero]
        intro hc'
        apply hc ⟨hl, ?_⟩
        rw [maskSubword_true_lastRedMask_cut _ hu hz P _ hr]
        exact coe_expandDiv_natAdd β _ hc'
      · rw [hX0, zero_mul, mul_zero]
        intro hc'
        apply hl
        rw [maskSubword_false_lastRedMask_cut _ hu hz _ hr]
        exact coe_expandDiv_castAdd θ _ hc'
    · simp [cutTerm, hr]

/-- **Word character of a partial standardization at a cut** for Webster's grading `G`
(`cutStandardization_word_eq_factorTensorTest_of_degΨ_eq`; Webster, arXiv:1309.3796v3, §5.1
and §4.7, (5.10)). -/
theorem cutStandardization_word_eq_factorTensorTest
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ G) θ))
    (Y : GFin (tensorProductGrade (cutSuffixGrading Λ G) β))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (f : TensorSpace wtL →ₗ[L] L) (g : TensorSpace wtR →ₗ[L] L)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        f (barOrdinaryWord p wtL))
    (hY : ∀ (q : TensorWord I (b + 1)) (t : Seq δ),
      List.ofFn t.1 = (expandDiv q.blocks).map (Sum.map id (Fin.natAdd a)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading (cutSuffixProjection Q Λ β (e t)))) =
        g (barOrdinaryWord q wtR))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ → f (barOrdinaryWord p wtL) = 0)
    (hY0 : ∀ q : TensorWord I (b + 1), q.content.toMultiset ≠ β → g (barOrdinaryWord q wtR) = 0)
    (w : TensorWord I (a + (b + 1))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (cutStandardGFin Λ G θ β (symmQ C hQ) (X.extTensor Y)).grading
      (TensorProductAlgebra.mk Q Λ (θ + β) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ β) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      factorTensorTest (fun _ : Unit => f) (fun _ : Unit => g) () ()
        (tensorSplit wt (barOrdinaryWord w wt)) :=
  cutStandardization_word_eq_factorTensorTest_of_degΨ_eq Λ C hQ θ β wt (G) (fun _ _ => rfl) X Y
    highest f g hX hY hX0 hY0 w s ho hw

/-- **The class of a partial standardization at a cut on word loadings** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.20, with §4.7): if the word characters of `X`
and `Y` are the componentwise forms against vectors `x` and `y` (each vanishing on words of
other black content), then the word character of `𝕊(X ⊠ Y)` is the componentwise form against
`tensorSplit⁻¹ (x ⊗ y)`. Here `G'` is any grading datum with Webster's degrees for crossings
with a black strand. -/
theorem cutStandardization_word_eq_orderedFactorwise_of_degΨ_eq [Finite I] (hR : R.IsXRegular)
    (G' : GradingDatum (stendhalQ Q Λ))
    (hG : ∀ (i : I) (x : I ⊕ Fin (a + (b + 1))), G'.degΨ (.inl i) x = (G).degΨ (.inl i) x)
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ G') θ))
    (Y : GFin (tensorProductGrade (cutSuffixGrading Λ G') β))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtL) (y : TensorSpace wtR)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtL x (barOrdinaryWord p wtL))
    (hY : ∀ (q : TensorWord I (b + 1)) (t : Seq δ),
      List.ofFn t.1 = (expandDiv q.blocks).map (Sum.map id (Fin.natAdd a)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading (cutSuffixProjection Q Λ β (e t)))) =
        TensorPairing.orderedFactorwise hR wtR y (barOrdinaryWord q wtR))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtL x (barOrdinaryWord p wtL) = 0)
    (hY0 : ∀ q : TensorWord I (b + 1), q.content.toMultiset ≠ β →
      TensorPairing.orderedFactorwise hR wtR y (barOrdinaryWord q wtR) = 0)
    (w : TensorWord I (a + (b + 1))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (cutStandardGFin Λ G' θ β (symmQ C hQ) (X.extTensor Y)).grading
      (TensorProductAlgebra.mk Q Λ (θ + β) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ β) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wt ((tensorSplit wt).symm (x ⊗ₜ y))
        (barOrdinaryWord w wt) :=
  (cutStandardization_word_eq_factorTensorTest_of_degΨ_eq Λ C hQ θ β wt G' hG X Y highest _ _
    hX hY hX0 hY0 w s ho hw).trans
      (TensorPairing.orderedFactorwise_tensorSplit_symm hR wt x y _).symm

/-- **The class of a partial standardization at a cut on word loadings** for Webster's
grading `G` (`cutStandardization_word_eq_orderedFactorwise_of_degΨ_eq`; Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.20). -/
theorem cutStandardization_word_eq_orderedFactorwise [Finite I] (hR : R.IsXRegular)
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ G) θ))
    (Y : GFin (tensorProductGrade (cutSuffixGrading Λ G) β))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtL) (y : TensorSpace wtR)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtL x (barOrdinaryWord p wtL))
    (hY : ∀ (q : TensorWord I (b + 1)) (t : Seq δ),
      List.ofFn t.1 = (expandDiv q.blocks).map (Sum.map id (Fin.natAdd a)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading (cutSuffixProjection Q Λ β (e t)))) =
        TensorPairing.orderedFactorwise hR wtR y (barOrdinaryWord q wtR))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtL x (barOrdinaryWord p wtL) = 0)
    (hY0 : ∀ q : TensorWord I (b + 1), q.content.toMultiset ≠ β →
      TensorPairing.orderedFactorwise hR wtR y (barOrdinaryWord q wtR) = 0)
    (w : TensorWord I (a + (b + 1))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (cutStandardGFin Λ G θ β (symmQ C hQ) (X.extTensor Y)).grading
      (TensorProductAlgebra.mk Q Λ (θ + β) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ β) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wt ((tensorSplit wt).symm (x ⊗ₜ y))
        (barOrdinaryWord w wt) :=
  cutStandardization_word_eq_orderedFactorwise_of_degΨ_eq Λ C hQ θ β wt hR (G) (fun _ _ => rfl)
    X Y highest x y hX hY hX0 hY0 w s ho hw

end Character

end Standard

end Categorification.Stendhal.FirstWeight
