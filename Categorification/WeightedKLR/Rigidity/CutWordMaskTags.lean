/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CutOrdinaryWord
import Categorification.WeightedKLR.RedStrands.LastRedShuffleDegree

/-!
# Tagged labels of the masks of a cut word

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.7 and
§5.1. The masks of `CutOrdinaryWord` are compared with the shuffles of the partial
standardization through the tagged list `cutTags b w bs` of the labels of the second block of
`w` with their bits. On a mask with every red strand of the second block marked `true`
(`cutRedsRight_iff`):

* the letters marked `false` are the black letters `cutLeft` sent to the first block
  (`cutLeft_map_inl`);
* the letters marked `true` are the labels of the loading of `cutRight` (`cutRight_labels`);
* the exponent `cutExponent` is the crossing sum `shuffleCrossingSum` of the tagged list for
  the crossing degrees `labelCrossing` (a later black letter sent to the first block past an
  earlier strand of the second block), `cutExponent_eq_shuffleCrossingSum`.

The labels of the second block start with the red strand `a + 1`, and all later red labels are
larger (`cutSuffix_succ_eq_cons`).
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop KLR KLRAlgebra

section Lists

variable {J K : Type*}

theorem maskSubword_append (c : Bool) (t t' : List (J × Bool)) :
    maskSubword c (t ++ t') = maskSubword c t ++ maskSubword c t' :=
  List.filterMap_append

theorem maskSubword_singleton (c : Bool) (j : J) (d : Bool) :
    maskSubword c [(j, d)] = if d = c then [j] else [] := by
  by_cases h : d = c <;> simp [maskSubword, h]

theorem maskSubword_map_fst (c : Bool) (f : J → K) (t : List (J × Bool)) :
    maskSubword c (t.map (Prod.map f id)) = (maskSubword c t).map f := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨j, d⟩ := z
    by_cases h : d = c <;> simp_all [maskSubword]

theorem maskSubword_true_eq (t : List (J × Bool)) :
    maskSubword true t = (t.filter Prod.snd).map Prod.fst := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨j, d⟩ := z
    cases d <;> simp_all [maskSubword]

theorem shuffleCrossingSum_map (f : K → K → ℤ) (g : J → K) (t : List (J × Bool)) :
    shuffleCrossingSum f (t.map (Prod.map g id)) =
      shuffleCrossingSum (fun x y => f (g x) (g y)) t := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨j, d⟩ := z
    simp only [List.map_cons, Prod.map_apply, id_eq, shuffleCrossingSum, ih, List.map_map]
    rfl

theorem exists_eq_concat_of_length {l : List J} {n : ℕ} (h : l.length = n + 1) :
    ∃ l' x, l = l' ++ [x] ∧ l'.length = n := by
  obtain ⟨x, hx⟩ : ∃ x, l.getLast? = some x := by
    cases hl : l.getLast? with
    | none => simp_all
    | some x => exact ⟨x, rfl⟩
  refine ⟨l.dropLast, x, (List.dropLast_append_getLast? x hx).symm, ?_⟩
  simp [h]

end Lists

section Words

variable {I : Type*} {a : ℕ}

/-- The labels of the second block of `w` with their bits. -/
def cutTags (b : ℕ) (w : TensorWord I (a + b)) (bs : List Bool) :
    List ((I ⊕ Fin (a + b)) × Bool) :=
  (cutSuffix b w).zip bs

variable {b : ℕ}

theorem cutSuffix_length_red (w : TensorWord I (a + b)) :
    (cutSuffix (b + 1) w.red).length = (cutSuffix b w).length + 1 := by
  simp [cutSuffix]

theorem cutSuffix_length_black (w : TensorWord I (a + (b + 1))) (i : I) :
    (cutSuffix (b + 1) (w.black i 1)).length = (cutSuffix (b + 1) w).length + 1 := by
  simp [cutSuffix]

theorem cutTags_red (w : TensorWord I (a + b)) (l : List Bool) (x : Bool)
    (hl : l.length = (cutSuffix b w).length) :
    cutTags (b + 1) w.red (l ++ [x]) =
      (cutTags b w l).map (Prod.map (addRedColor (a + b)) id) ++
        [(.inr (Fin.last (a + b)), x)] := by
  rw [cutTags, cutSuffix, List.zip_append (by simp [hl]), cutTags, List.zip_map_left]
  rfl

theorem cutTags_black (w : TensorWord I (a + (b + 1))) (i : I) (l : List Bool) (x : Bool)
    (hl : l.length = (cutSuffix (b + 1) w).length) :
    cutTags (b + 1) (w.black i 1) (l ++ [x]) = cutTags (b + 1) w l ++ [(.inl i, x)] := by
  rw [cutTags, cutSuffix, List.zip_append (by simp [hl])]
  rfl

theorem cutTags_zero (w : TensorWord I (a + 0)) (bs : List Bool) : cutTags 0 w bs = [] := by
  rw [cutTags, cutSuffix, List.zip_nil_left]

/-- **Red strands on the masks**: every red strand of the second block is marked `true`
exactly when all letters marked `false` are black. -/
theorem cutRedsRight_iff : ∀ (b : ℕ) (w : TensorWord I (a + b)), w.HasUnitBlacks →
    ∀ bs : List Bool, bs.length = (cutSuffix b w).length →
      (cutRedsRight b w bs = true ↔ ∀ x ∈ maskSubword false (cutTags b w bs), x.isLeft)
  | 0, w, _, bs, _ => by simp [cutRedsRight, cutTags_zero, maskSubword]
  | b + 1, .red w, hw, bs, hbs => by
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_red w))
    rw [cutRedsRight_red, cutTags_red w l x hl, maskSubword_append, maskSubword_map_fst,
      maskSubword_singleton, Bool.and_eq_true, cutRedsRight_iff b w hw l hl]
    cases x
    · refine ⟨fun h => absurd h.1 (by simp), fun h => absurd (h (.inr (Fin.last _)) ?_) (by simp)⟩
      simp
    · simp
  | b + 1, .black w i n, hw, bs, hbs => by
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_black w i))
    rw [cutRedsRight_black, cutTags_black w i l x hl, maskSubword_append,
      maskSubword_singleton, cutRedsRight_iff (b + 1) w hw l hl]
    cases x <;> simp

/-- The letters of a mask marked `false` are the black letters `cutLeft`. -/
theorem cutLeft_map_inl : ∀ (b : ℕ) (w : TensorWord I (a + b)), w.HasUnitBlacks →
    ∀ bs : List Bool, bs.length = (cutSuffix b w).length → cutRedsRight b w bs = true →
      (cutLeft b w bs).map Sum.inl = maskSubword false (cutTags b w bs)
  | 0, w, _, bs, _, _ => by simp [cutLeft, cutTags_zero, maskSubword]
  | b + 1, .red w, hw, bs, hbs, hr => by
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_red w))
    rw [cutRedsRight_red, Bool.and_eq_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    rw [cutLeft_red, cutTags_red w l true hl, maskSubword_append, maskSubword_map_fst,
      maskSubword_singleton, ← cutLeft_map_inl b w hw l hl hr]
    simp [Function.comp_def]
  | b + 1, .black w i n, hw, bs, hbs, hr => by
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_black w i))
    rw [cutRedsRight_black] at hr
    rw [cutTags_black w i l x hl, maskSubword_append, maskSubword_singleton,
      ← cutLeft_map_inl (b + 1) w hw l hl hr]
    cases x
    · rw [cutLeft_black_false]; simp
    · rw [cutLeft_black_true]; simp

theorem expandDiv_blocks_red_natAdd (q : TensorWord I b) :
    (expandDiv q.red.blocks).map (Sum.map id (Fin.natAdd a)) =
      ((expandDiv q.blocks).map (Sum.map id (Fin.natAdd a))).map (addRedColor (a + b)) ++
        [.inr (Fin.last (a + b))] := by
  rw [TensorWord.expandDiv_blocks_red, List.map_append, List.map_map, List.map_map]
  congr 1
  congr 1
  funext z
  cases z <;> rfl

/-- The letters of a mask marked `true` are the labels of the loading of `cutRight`. -/
theorem cutRight_labels : ∀ (b : ℕ) (w : TensorWord I (a + b)), w.HasUnitBlacks →
    ∀ bs : List Bool, bs.length = (cutSuffix b w).length → cutRedsRight b w bs = true →
      (expandDiv (cutRight b w bs).blocks).map (Sum.map id (Fin.natAdd a)) =
        maskSubword true (cutTags b w bs)
  | 0, w, _, bs, _, _ => by simp [cutRight, cutTags_zero, maskSubword, TensorWord.blocks, expandDiv]
  | b + 1, .red w, hw, bs, hbs, hr => by
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_red w))
    rw [cutRedsRight_red, Bool.and_eq_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    rw [cutRight_red, cutTags_red w l true hl, maskSubword_append, maskSubword_map_fst,
      maskSubword_singleton, ← cutRight_labels b w hw l hl hr, expandDiv_blocks_red_natAdd]
    rfl
  | b + 1, .black w i n, hw, bs, hbs, hr => by
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_black w i))
    rw [cutRedsRight_black] at hr
    rw [cutTags_black w i l x hl, maskSubword_append, maskSubword_singleton,
      ← cutRight_labels (b + 1) w hw l hl hr]
    cases x
    · rw [cutRight_black_false]; simp
    · rw [cutRight_black_true, TensorWord.expandDiv_blocks_black]; simp

/-- The labels of the second block start with the red strand `a + 1`; every later red label
is larger. -/
theorem cutSuffix_succ_eq_cons : ∀ (b : ℕ) (w : TensorWord I (a + (b + 1))),
    ∃ z, cutSuffix (b + 1) w = .inr ⟨a, by omega⟩ :: z ∧
      ∀ j : Fin (a + (b + 1)), (.inr j : I ⊕ Fin (a + (b + 1))) ∈ z → a < j.val
  | 0, .red w => ⟨[], by rw [cutSuffix, cutSuffix]; rfl, by simp⟩
  | b + 1, .red w => by
    obtain ⟨z, hz, hz'⟩ := cutSuffix_succ_eq_cons b w
    refine ⟨z.map (addRedColor _) ++ [.inr (Fin.last _)], ?_, ?_⟩
    · rw [cutSuffix, hz]
      rfl
    · intro j hj
      simp only [List.mem_append, List.mem_map, List.mem_singleton, Sum.inr.injEq] at hj
      rcases hj with ⟨y, hy, he⟩ | rfl
      · cases y with
        | inl => cases he
        | inr y =>
          have := hz' y hy
          simp only [addRedColor, Sum.map_inr, Sum.inr.injEq] at he
          rw [← he]
          exact this
      · simp
  | b, .black w i n => by
    obtain ⟨z, hz, hz'⟩ := cutSuffix_succ_eq_cons b w
    refine ⟨z ++ List.replicate n (.inl i), ?_, ?_⟩
    · rw [cutSuffix, hz]
      rfl
    · intro j hj
      simp only [List.mem_append, List.mem_replicate] at hj
      rcases hj with hj | ⟨_, h⟩
      · exact hz' j hj
      · cases h

end Words

section Weights

variable {I Y : Type*} [AddCommGroup Y] {D : LusztigCartanDatum I} {R : D.RootDatum Y} {a : ℕ}

/-- The weight carried by a label of the second block: `λ_r` for a red strand, `−α_j` for a
black strand of colour `j`. -/
def labelWeight {n : ℕ} (wt : Fin n → Dom R) : I ⊕ Fin n → (Y →+ ℤ)
  | .inl j => -R.root j
  | .inr r => (wt r).1

/-- The crossing degree of an earlier strand `x` of the second block with a later black strand
`i` of the first block: the weight of `x` at `k̃_i`. -/
def labelCrossing {n : ℕ} (wt : Fin n → Dom R) (x : I ⊕ Fin n) : I ⊕ Fin n → ℤ
  | .inl i => labelWeight wt x (ktilde R i)
  | .inr _ => 0

theorem labelWeight_addRedColor {n : ℕ} (wt : Fin (n + 1) → Dom R) (x : I ⊕ Fin n) :
    labelWeight wt (addRedColor n x) = labelWeight (fun j => wt j.castSucc) x := by
  cases x <;> rfl

theorem labelCrossing_addRedColor {n : ℕ} (wt : Fin (n + 1) → Dom R) :
    (fun x y => labelCrossing wt (addRedColor n x) (addRedColor n y)) =
      labelCrossing (fun j => wt j.castSucc) := by
  funext x y
  cases y <;> simp [labelCrossing, labelWeight_addRedColor]

/-- The weight of `cutRight` is the sum of the weights of the letters marked `true`. -/
theorem tensorWordWeight_cutRight : ∀ (b : ℕ) (w : TensorWord I (a + b)), w.HasUnitBlacks →
    ∀ (wt : Fin (a + b) → Dom R) (bs : List Bool), bs.length = (cutSuffix b w).length →
      cutRedsRight b w bs = true →
        tensorWordWeight (fun j => wt (Fin.natAdd a j)) (cutRight b w bs) =
          ((maskSubword true (cutTags b w bs)).map (labelWeight wt)).sum
  | 0, w, _, wt, bs, _, _ => by
    simp [cutRight, cutTags_zero, maskSubword, tensorWordWeight, TensorWord.content]
  | b + 1, .red w, hw, wt, bs, hbs, hr => by
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_red w))
    rw [cutRedsRight_red, Bool.and_eq_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    rw [cutRight_red, cutTags_red w l true hl, maskSubword_append, maskSubword_map_fst,
      maskSubword_singleton]
    have ih := tensorWordWeight_cutRight b w hw (fun j => wt j.castSucc) l hl hr
    simp only [↓reduceIte, List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    have hc : labelWeight wt ∘ addRedColor (a + b) = labelWeight (fun j => wt j.castSucc) :=
      funext (labelWeight_addRedColor wt)
    rw [hc]
    refine Eq.trans ?_ (congrArg (· + labelWeight wt (Sum.inr (Fin.last (a + b)))) ih)
    rw [tensorWordWeight, tensorWordWeight, Fin.sum_univ_castSucc, TensorWord.content]
    simp only [labelWeight]
    have e1 : (∑ j : Fin b, (wt (Fin.natAdd a j).castSucc).1) =
        ∑ j : Fin b, (wt (Fin.natAdd a j.castSucc)).1 := rfl
    have e2 : (wt (Fin.last (a + b))).1 = (wt (Fin.natAdd a (Fin.last b))).1 := rfl
    rw [e1, e2]
    abel
  | b + 1, .black w i n, hw, wt, bs, hbs, hr => by
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_black w i))
    rw [cutRedsRight_black] at hr
    have ih := tensorWordWeight_cutRight (b + 1) w hw wt l hl hr
    rw [cutTags_black w i l x hl, maskSubword_append, maskSubword_singleton]
    cases x
    · rw [cutRight_black_false, ih]; simp
    · simp only [↓reduceIte, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [cutRight_black_true, ← ih]
      simp [tensorWordWeight, TensorWord.content, R.rootSum_add, labelWeight, sub_add_eq_sub_sub]
      abel

/-- **The exponent of a mask is a crossing sum** of its tagged labels. -/
theorem cutExponent_eq_shuffleCrossingSum : ∀ (b : ℕ) (w : TensorWord I (a + b)),
    w.HasUnitBlacks → ∀ (wt : Fin (a + b) → Dom R) (bs : List Bool),
      bs.length = (cutSuffix b w).length → cutRedsRight b w bs = true →
        cutExponent b w wt bs = shuffleCrossingSum (labelCrossing wt) (cutTags b w bs)
  | 0, w, _, wt, bs, _, _ => by simp [cutExponent, cutTags_zero, shuffleCrossingSum]
  | b + 1, .red w, hw, wt, bs, hbs, hr => by
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_red w))
    rw [cutRedsRight_red, Bool.and_eq_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    rw [cutExponent_red, cutTags_red w l true hl, shuffleCrossingSum_snoc]
    simp only [↓reduceIte, add_zero]
    rw [shuffleCrossingSum_map, labelCrossing_addRedColor]
    exact cutExponent_eq_shuffleCrossingSum b w hw _ l hl hr
  | b + 1, .black w i n, hw, wt, bs, hbs, hr => by
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨l, x, rfl, hl⟩ := exists_eq_concat_of_length (hbs.trans (cutSuffix_length_black w i))
    rw [cutRedsRight_black] at hr
    have ih := cutExponent_eq_shuffleCrossingSum (b + 1) w hw wt l hl hr
    rw [cutTags_black w i l x hl, shuffleCrossingSum_snoc]
    cases x
    · rw [cutExponent_black_false, ih, tensorWordWeight_cutRight (b + 1) w hw wt l hl hr,
        maskSubword_true_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_map]
      congr 1
      generalize List.filter Prod.snd (cutTags (b + 1) w l) = t
      induction t with
      | nil => rfl
      | cons x t ih => simp [ih, labelCrossing]
    · rw [cutExponent_black_true, ih]; simp

end Weights

end Categorification.Stendhal.FirstWeight
