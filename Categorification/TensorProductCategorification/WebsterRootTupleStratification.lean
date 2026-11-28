/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.Definition
import Categorification.TensorProductCategorification.StratificationRelabel
import Categorification.TensorProductCategorification.WebsterFiniteStratification
import Categorification.WeightedKLR.RedStrands.TwoPieceLoading

/-!
# The standard stratification of `T^λ_ν`-modules labelled by root tuples

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 and the
proof of Corollary 5.27 (TPC1), with the poset of I. Losev, B. Webster, arXiv:1303.1336v3, §3.2
(TPC1).

Webster's preorder on red-ordered loadings `s` compares, for each red strand `λ_r`, the numbers
`blackCount s r i` of black `i`-strands to its left (`stendhalLE_iff`). For a loading that is not
violated there are no black strands left of `λ_1`, and the loading has the root tuple
`α = (α_1, …, α_ℓ)` with `α_r` the black strands between `λ_r` and `λ_{r+1}` (right of `λ_ℓ` for
`r = ℓ`): its partial sums `α_1 + ⋯ + α_r` are the black counts at `λ_{r+1}`, and its total is
`ν`. On such loadings Webster's order is the order of `RootTuple I ℓ` (TPC1): `countTuple_le_iff`.

A violated loading (a black strand left of `λ_1`) has idempotent zero in `T^λ_ν`
(`loadingIdem_eq_zero_of_isViolated`), so the labels of the simple modules come from loadings
that are not violated (`websterFGLabelling_rho_eq_zero`). The labelling of finitely generated
`T^λ_ν`-modules is therefore relabelled along `countTuple`, an order embedding on these labels
(`StandardStratification.relabel`).

## Main definitions and results

* `RootTuple.finite_gt`, `RootTuple.finite_lt`: the intervals of `RootTuple I n` are finite.
* `countTuple ν P`: the root tuple with partial sums `P` at the red strands `λ_2, …, λ_ℓ` and
  total `ν`.
* `countTuple_le_iff`: on black counts of loadings that are not violated, `countTuple` is an
  order embedding.
* `websterTupleLabelling`, `websterTupleStratification`: the labelling of the simple
  finitely generated `T^λ_ν`-modules by `RootTuple I ℓ` and its standard stratification.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Stendhal StendhalAlgebra KLR

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-! ### Intervals of root tuples -/

namespace RootTuple

variable {I : Type*} {n : ℕ}

/-- The last partial sum is the total. -/
theorem partialSums_last (α : RootTuple I n) : partialSums α (Fin.last n) = ∑ j, α j := by
  rw [partialSums, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
    List.sum_ofFn]

/-- Each entry of a root tuple is at most its total. -/
theorem le_partialSums_last (α : RootTuple I n) (j : Fin n) :
    α j ≤ partialSums α (Fin.last n) := by
  rw [partialSums_last]
  exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => zero_le) (Finset.mem_univ j)

/-- The tuples with entries at most `T` form a finite set. -/
theorem finite_le_total (T : I →₀ ℕ) : {β : RootTuple I n | ∀ j, β j ≤ T}.Finite := by
  classical
  exact (Set.Finite.pi (t := fun _ : Fin n => Set.Iic T) fun _ => Set.finite_Iic T).subset
    fun β hβ j _ => hβ j

/-- **The upper intervals of `RootTuple I n` are finite**: comparable tuples have the same total,
which bounds every entry. -/
theorem finite_gt (α : RootTuple I n) : {β | α < β}.Finite :=
  (finite_le_total (partialSums α (Fin.last n))).subset fun β (hβ : α < β) j => by
    rw [(le_iff.1 hβ.le).2]
    exact le_partialSums_last β j

/-- **The lower intervals of `RootTuple I n` are finite.** -/
theorem finite_lt (α : RootTuple I n) : {β | β < α}.Finite :=
  (finite_le_total (partialSums α (Fin.last n))).subset fun β (hβ : β < α) j => by
    rw [← (le_iff.1 hβ.le).2]
    exact le_partialSums_last β j

end RootTuple

/-! ### Black counts of red-ordered loadings -/

section Counts

variable {I : Type} [DecidableEq I] {ℓ : ℕ} {ν : Multiset I}

local notation "μ" => stendhalWeight ℓ ν

/-- The black counts of a red-ordered loading increase from left to right. -/
theorem blackCount_le_of_le {s : Seq μ} (hs : IsRedOrdered s) {r r' : Fin ℓ} (h : r ≤ r')
    (i : I) : blackCount s r i ≤ blackCount s r' i := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  unfold blackCount
  refine Finset.card_le_card fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  refine ⟨ha.1, fun b' hb' => ?_⟩
  obtain ⟨b, hb⟩ := exists_lbl_eq_inr s r
  refine (ha.2 b hb).trans ?_
  rcases lt_trichotomy b b' with hbb | rfl | hbb
  · exact hbb
  · rw [hb] at hb'
    exact absurd (Sum.inr_injective hb') h.ne
  · exact absurd (hs b' b r' r hbb hb' hb) (not_lt.2 h.le)

/-- A black count is at most the multiplicity in `ν`. -/
theorem blackCount_le_count (s : Seq μ) (r : Fin ℓ) (i : I) : blackCount s r i ≤ ν.count i := by
  unfold blackCount
  calc _ ≤ (Finset.univ.filter fun a => s.lbl a = .inl i).card :=
        Finset.card_le_card fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ha.1
    _ = ν.count i := by
        rw [card_filter_lbl_eq]
        simp [stendhalWeight, Multiset.count_map_eq_count' _ _ Sum.inl_injective]

/-- A red-ordered loading that is not violated has no black strand left of `λ_1`. -/
theorem blackCount_eq_zero_of_not_isViolated {s : Seq μ} (hs : IsRedOrdered s)
    (hv : ¬ IsViolated s) (r : Fin ℓ) (hr : r.val = 0) (i : I) : blackCount s r i = 0 := by
  obtain ⟨b, hb⟩ := exists_lbl_eq_inr s r
  have h0 : 0 < Multiset.card μ := lt_of_le_of_lt (Nat.zero_le _) b.2
  obtain ⟨r₀, h₀⟩ : ∃ r₀, s.lbl ⟨0, h0⟩ = .inr r₀ := by
    rcases h : s.lbl ⟨0, h0⟩ with j | r₀
    · exact absurd ⟨h0, by simp [h]⟩ hv
    · exact ⟨r₀, rfl⟩
  have hb0 : b = ⟨0, h0⟩ := by
    by_contra hne
    have hlt : (⟨0, h0⟩ : Fin (Multiset.card μ)) < b :=
      lt_of_le_of_ne (Fin.mk_le_mk.2 (Nat.zero_le _)) (Ne.symm hne)
    have := hs _ _ r₀ r hlt h₀ hb
    rw [Fin.lt_def] at this
    omega
  unfold blackCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro a - ⟨-, ha⟩
  have := ha b hb
  rw [hb0, Fin.lt_def] at this
  exact Nat.not_lt_zero _ this

end Counts

/-! ### Root tuples of black counts -/

section Tuples

variable {I : Type} [DecidableEq I] {ℓ : ℕ} (ν : Multiset I)

/-- The partial sums of the root tuple of black counts `P`: `0`, the black counts
`P_2, …, P_ℓ` at the red strands `λ_2, …, λ_ℓ`, and the total `ν`. -/
def blackPartialCount (P : Fin ℓ → I → ℕ) (k : Fin (ℓ + 1)) (i : I) : ℕ :=
  if k.val = 0 then 0 else if h : k.val < ℓ then P ⟨k, h⟩ i else ν.count i

/-- **The root tuple of black counts** `P`: the tuple with partial sums `blackPartialCount ν P`,
`α_r = P_{r+1} - P_r` (black strands between `λ_r` and `λ_{r+1}`) and total `ν`. -/
def countTuple (P : Fin ℓ → I → ℕ) : RootTuple I ℓ := fun j =>
  Finsupp.onFinset ν.toFinset
    (fun i => if i ∈ ν.toFinset then
      blackPartialCount ν P j.succ i - blackPartialCount ν P j.castSucc i else 0)
    (fun i hi => by by_contra h; simp [h] at hi)

/-- Black counts of a red-ordered loading: increasing in the red strand and at most `ν`. -/
structure IsCountLabel (P : Fin ℓ → I → ℕ) : Prop where
  mono : ∀ r r' i, r ≤ r' → P r i ≤ P r' i
  le_count : ∀ r i, P r i ≤ ν.count i

variable {ν} {P P' : Fin ℓ → I → ℕ}

/-- The black counts of a red-ordered loading satisfy `IsCountLabel`. -/
theorem isCountLabel_blackCount {s : Seq (stendhalWeight ℓ ν)} (hs : IsRedOrdered s) :
    IsCountLabel ν (blackCount s) :=
  ⟨fun _ _ i h => blackCount_le_of_le hs h i, fun r i => blackCount_le_count s r i⟩

/-- The partial sums of black counts increase. -/
theorem blackPartialCount_mono (hP : IsCountLabel ν P) {k k' : Fin (ℓ + 1)} (h : k ≤ k')
    (i : I) : blackPartialCount ν P k i ≤ blackPartialCount ν P k' i := by
  have h' := Fin.le_def.1 h
  unfold blackPartialCount
  split_ifs <;> first
    | exact le_rfl
    | exact Nat.zero_le _
    | exact hP.mono _ _ _ (Fin.mk_le_mk.2 (by omega))
    | exact hP.le_count _ _
    | (exfalso; omega)

/-- The partial sums of black counts vanish at colours not in `ν`. -/
theorem blackPartialCount_eq_zero (hP : IsCountLabel ν P) {i : I} (hi : i ∉ ν.toFinset)
    (k : Fin (ℓ + 1)) : blackPartialCount ν P k i = 0 := by
  have hc : ν.count i = 0 := Multiset.count_eq_zero.2 (by simpa using hi)
  unfold blackPartialCount
  split_ifs
  · rfl
  · exact Nat.le_zero.1 (hc ▸ hP.le_count _ _)
  · exact hc

/-- The partial sums of `countTuple ν P` are `blackPartialCount ν P`. -/
theorem partialSums_countTuple_apply (hP : IsCountLabel ν P) (k : Fin (ℓ + 1)) (i : I) :
    RootTuple.partialSums (countTuple ν P) k i = blackPartialCount ν P k i := by
  induction k using Fin.induction with
  | zero => simp [RootTuple.partialSums, blackPartialCount]
  | succ j ih =>
    rw [RootTuple.partialSums, Fin.partialSum_succ, Finsupp.add_apply, ← RootTuple.partialSums,
      ih]
    simp only [countTuple, Finsupp.onFinset_apply]
    split_ifs with hi
    · exact Nat.add_sub_cancel' (blackPartialCount_mono hP Fin.castSucc_lt_succ.le i)
    · rw [blackPartialCount_eq_zero hP hi, blackPartialCount_eq_zero hP hi]

/-- The order of root tuples on `countTuple`: comparison of all partial sums. -/
theorem countTuple_le_countTuple_iff (hP : IsCountLabel ν P) (hP' : IsCountLabel ν P') :
    countTuple ν P ≤ countTuple ν P' ↔
      ∀ k i, blackPartialCount ν P k i ≤ blackPartialCount ν P' k i := by
  rw [RootTuple.le_iff]
  constructor
  · rintro ⟨h, -⟩ k i
    rw [← partialSums_countTuple_apply hP, ← partialSums_countTuple_apply hP']
    exact Finsupp.le_def.1 (h k) i
  · intro h
    refine ⟨fun k => Finsupp.le_def.2 fun i => ?_, Finsupp.ext fun i => ?_⟩
    · rw [partialSums_countTuple_apply hP, partialSums_countTuple_apply hP']
      exact h k i
    · rw [partialSums_countTuple_apply hP, partialSums_countTuple_apply hP']
      simp [blackPartialCount]

/-- `countTuple` is monotone. -/
theorem countTuple_le_of_le (hP : IsCountLabel ν P) (hP' : IsCountLabel ν P') (h : P ≤ P') :
    countTuple ν P ≤ countTuple ν P' := by
  rw [countTuple_le_countTuple_iff hP hP']
  intro k i
  unfold blackPartialCount
  split_ifs
  · exact le_rfl
  · exact h _ i
  · exact le_rfl

/-- **Webster's order is the order of root tuples** (Webster, arXiv:1309.3796v3, proof of
Corollary 5.27, TPC1): for black counts `P` with no black strand left of `λ_1`, `countTuple`
reflects the order. -/
theorem countTuple_le_iff (hP : IsCountLabel ν P) (hP' : IsCountLabel ν P')
    (h0 : ∀ r : Fin ℓ, r.val = 0 → ∀ i, P r i = 0) :
    countTuple ν P ≤ countTuple ν P' ↔ P ≤ P' := by
  refine ⟨fun h r i => ?_, countTuple_le_of_le hP hP'⟩
  by_cases hr : r.val = 0
  · rw [h0 r hr i]
    exact Nat.zero_le _
  · have := (countTuple_le_countTuple_iff hP hP').1 h ⟨r.val, by omega⟩ i
    simpa [blackPartialCount, hr, r.2] using this

end Tuples

/-! ### The labelling by root tuples -/

section Labelling

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {ν : Multiset I}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  {C : QuantumGroup.CartanDatum I} (hR : IsRouquierQ C Q)

local notation "A" => TensorProductAlgebra k Q Λ ν

/-- **The idempotent of a violated loading is zero** in `T^λ_ν`. -/
theorem loadingIdem_eq_zero_of_isViolated
    (s : {s : Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) (hv : IsViolated s.1) :
    loadingIdem Q Λ s = 0 := by
  change (StendhalAlgebra.violatedIdeal k Q Λ ν).ringCon.mk' _ = 0
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
  exact TwoSidedIdeal.subset_span ⟨s.1, s.2, hv, rfl⟩

/-- The root tuple of a label. -/
abbrev websterTupleMap (ξ : Set.range (loadingCount (ℓ := ℓ) (ν := ν))) : RootTuple I ℓ :=
  countTuple ν ξ.1

/-- Labels in the range of `loadingCount` satisfy `IsCountLabel`. -/
theorem isCountLabel_of_mem_range (ξ : Set.range (loadingCount (ℓ := ℓ) (ν := ν))) :
    IsCountLabel ν ξ.1 := by
  obtain ⟨_, s, rfl⟩ := ξ
  exact isCountLabel_blackCount s.2

/-- `websterTupleMap` is monotone. -/
theorem websterTupleMap_mono {ξ ξ' : Set.range (loadingCount (ℓ := ℓ) (ν := ν))}
    (h : ξ ≤ ξ') : websterTupleMap ξ ≤ websterTupleMap ξ' :=
  countTuple_le_of_le (isCountLabel_of_mem_range ξ) (isCountLabel_of_mem_range ξ') h

/-- **The label of a simple `T^λ_ν`-module has no black strand left of `λ_1`**: it is the
black count of a loading `t` with `e(t) L ≠ 0`, and `e(t) = 0` for violated `t`. -/
theorem websterFGLabelling_rho_eq_zero
    (l : haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
      (websterFGLabelling (ν := ν) Q Λ hR).Λ) (r : Fin ℓ) (hr : r.val = 0) (i : I) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    ((websterFGLabelling (ν := ν) Q Λ hR).ρ l).1 r i = 0 := by
  have := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  obtain ⟨t, ht, m, hm⟩ := (isGreatest_simpleLabelling (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct Q Λ hR) l).1
  have hv : ¬ IsViolated t.1 := fun hv =>
    hm (by rw [loadingIdem_eq_zero_of_isViolated Q Λ t hv, zero_smul])
  change ((simpleLabelling (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR)).ρ l).1 r i = 0
  rw [← ht]
  exact blackCount_eq_zero_of_not_isViolated t.2 hv r hr i

/-- On the labels of simple modules, `websterTupleMap` is an order embedding. -/
theorem websterTupleMap_le_iff
    (l l' : haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
      (websterFGLabelling (ν := ν) Q Λ hR).Λ) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    websterTupleMap ((websterFGLabelling (ν := ν) Q Λ hR).ρ l) ≤
        websterTupleMap ((websterFGLabelling (ν := ν) Q Λ hR).ρ l') ↔
      (websterFGLabelling (ν := ν) Q Λ hR).ρ l ≤ (websterFGLabelling (ν := ν) Q Λ hR).ρ l' :=
  countTuple_le_iff (isCountLabel_of_mem_range _) (isCountLabel_of_mem_range _)
    (websterFGLabelling_rho_eq_zero Q Λ hR l)

/-- **The labelling of the simple finitely generated `T^λ_ν`-modules by root tuples**
(Losev–Webster, arXiv:1303.1336v3, TPC1): `websterFGLabelling` relabelled along
`websterTupleMap`. -/
abbrev websterTupleLabelling :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    SimpleLabelling (FGModuleCat A) (RootTuple I ℓ) :=
  haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  (websterFGLabelling (ν := ν) Q Λ hR).relabel websterTupleMap (websterTupleMap_le_iff Q Λ hR)
    RootTuple.finite_gt RootTuple.finite_lt

/-- `C_{≤α}` of `websterTupleLabelling` is a Serre class. -/
theorem isSerreClass_websterTupleLabelling_le (α : RootTuple I ℓ) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    ((websterTupleLabelling (ν := ν) Q Λ hR).le α).IsSerreClass :=
  haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  isSerreClass_fgLabelling_spannedBy (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ)
    (U := {ξ | websterTupleMap ξ ≤ α}) fun _ _ hba ha => (websterTupleMap_mono hba).trans ha

/-- `C_{<α}` of `websterTupleLabelling` is a Serre class inside `C_{≤α}`. -/
theorem isSerreClass_websterTupleLabelling_ltIn (α : RootTuple I ℓ) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_le (ν := ν) Q Λ hR α
    ((websterTupleLabelling (ν := ν) Q Λ hR).ltIn α).IsSerreClass := by
  have := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  have := isSerreClass_websterTupleLabelling_le (ν := ν) Q Λ hR α
  have : ((websterTupleLabelling (ν := ν) Q Λ hR).lt α).IsSerreClass :=
    isSerreClass_fgLabelling_spannedBy (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) (U := {ξ | websterTupleMap ξ < α})
      fun _ _ hba ha => (websterTupleMap_mono hba).trans_lt ha
  exact isSerreClass_inverseImage_ι _ _

/-- **The standard stratification of finitely generated `T^λ_ν`-modules labelled by root
tuples** (Webster, arXiv:1309.3796v3, Corollary 5.22; Losev–Webster, arXiv:1303.1336v3,
Definition 2.1 with the poset of TPC1), for Rouquier parameters `Q` with `KLRSymm Q`:
`websterFGStandardStratification` relabelled along `websterTupleMap`. The stratum of a root
tuple that is the label of no simple module is zero. -/
def websterTupleStratification (hQ : KLRSymm Q) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_le (ν := ν) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn (ν := ν) Q Λ hR
    StandardStratification (websterTupleLabelling (ν := ν) Q Λ hR) :=
  haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  haveI := fun ξ => isSerreClass_fgLabelling_le (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ) ξ
  haveI := fun ξ => isSerreClass_fgLabelling_ltIn (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ) ξ
  haveI := isSerreClass_websterTupleLabelling_le (ν := ν) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_ltIn (ν := ν) Q Λ hR
  (websterFGStandardStratification (ν := ν) Q Λ hR hQ).relabel websterTupleMap
    (websterTupleMap_le_iff Q Λ hR) RootTuple.finite_gt RootTuple.finite_lt

end Labelling

end Categorification.TensorProductCategorification
