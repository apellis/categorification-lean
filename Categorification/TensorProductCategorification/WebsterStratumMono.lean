/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratumExact

/-!
# `Δ_ξ` preserves monomorphisms for every stratum of `T^λ_ν`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Corollary 5.27: the field `preservesMono` of the standard stratification of `T^λ_ν` by the
black counts of red-ordered loadings. For a stratum `ξ` of `T^λ_ν` there are two cases.

* Some red-ordered loading `s` with black count `ξ` is not violated. Reading off the black
  labels between consecutive red strands of `s` gives blocks `b` with `b_0 = 0`,
  `b_0 + ⋯ + b_ℓ = ν` and `blockRoot b = ξ` (`exists_blocks_of_not_isViolated`), and
  `preservesMonomorphisms_stratumStandardization` applies.
* Every red-ordered loading with black count `ξ` is violated. Then `e_ξ = 0` in `T^λ_ν`, the
  corner `Ā_ξ ē_ξ` is zero and `Δ_ξ` takes values in zero modules
  (`subsingleton_stratumInduction_of_isViolated`).

Main result: `preservesMonomorphisms_standardizationOfStratum`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR MulOpposite InductionAlong CategoryTheory

/-! ### Blocks of a loading -/

section Blocks

variable {I : Type} [DecidableEq I] {ℓ : ℕ} {ν : Multiset I}

local notation "μ" => stendhalWeight ℓ ν
local notation "m" => Multiset.card μ

theorem countBefore_mono (s : Seq μ) (x : I ⊕ Fin ℓ) {p p' : ℕ} (h : p ≤ p') :
    countBefore s x p ≤ countBefore s x p' :=
  Finset.sum_le_sum fun a _ => by
    split_ifs with h1 h2 <;> try omega
    exact absurd ⟨lt_of_lt_of_le h1.1 h, h1.2⟩ h2

theorem count_inl_stendhalWeight (i : I) :
    (μ).count (Sum.inl i) = ν.count i := by
  have h0 : (Finset.univ.val.map (Sum.inr : Fin ℓ → I ⊕ Fin ℓ)).count (Sum.inl i) = 0 :=
    Multiset.count_eq_zero.2 (by simp)
  rw [stendhalWeight, Multiset.count_add, h0, add_zero,
    Multiset.count_map_eq_count' _ _ Sum.inl_injective]

theorem countBefore_le_count (s : Seq μ) (x : I ⊕ Fin ℓ) (p : ℕ) :
    countBefore s x p ≤ (μ).count x := by
  rw [← countBefore_card s x]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h1 h2 <;> try omega
  exact absurd ⟨a.2, h1.2⟩ h2

/-- The black labels of `s` at the positions before `p`. -/
def blackBefore (s : Seq μ) (p : ℕ) : Multiset I :=
  ∑ i ∈ ν.toFinset, Multiset.replicate (countBefore s (.inl i) p) i

theorem count_blackBefore (s : Seq μ) (p : ℕ) (i : I) :
    (blackBefore s p).count i = countBefore s (.inl i) p := by
  rw [blackBefore, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have := countBefore_le_count s (.inl i) p
    rw [count_inl_stendhalWeight, Multiset.count_eq_zero.2 (fun h' => h
      (Multiset.mem_toFinset.2 h'))] at this
    omega

theorem blackBefore_mono (s : Seq μ) {p p' : ℕ} (h : p ≤ p') :
    blackBefore s p ≤ blackBefore s p' :=
  Multiset.le_iff_count.2 fun i => by
    rw [count_blackBefore, count_blackBefore]
    exact countBefore_mono s _ h

theorem blackBefore_zero (s : Seq μ) : blackBefore s 0 = 0 :=
  Multiset.ext.2 fun i => by rw [count_blackBefore, countBefore_zero, Multiset.count_zero]

theorem blackBefore_card (s : Seq μ) : blackBefore s m = ν :=
  Multiset.ext.2 fun i => by rw [count_blackBefore, countBefore_card, count_inl_stendhalWeight]

/-- The position of the red strand `λ_{j+1}` (the end of the `j`-th block), or the length of the
loading when `j = ℓ`; `0` for `j = 0`. -/
def blockBoundary (s : Seq μ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if h : j < ℓ then (redPos s ⟨j, h⟩).val else m

omit [DecidableEq I] in
theorem blockBoundary_le_succ {s : Seq μ} (hs : IsRedOrdered s) :
    ∀ j, blockBoundary s j ≤ blockBoundary s (j + 1)
  | 0 => Nat.zero_le _
  | j + 1 => by
    simp only [blockBoundary]
    by_cases h1 : j + 1 < ℓ
    · simp only [h1, (by omega : j < ℓ), ↓reduceDIte]
      exact le_of_lt ((redPos_lt_iff hs (r := ⟨j + 1, h1⟩) (r' := ⟨j, by omega⟩)).2
        (Fin.mk_lt_mk.2 (by omega)))
    · simp only [h1, ↓reduceDIte]
      split_ifs
      · exact le_of_lt (Fin.is_lt _)
      · exact le_rfl

/-- The blocks of a loading: the black labels between consecutive red strands. -/
def loadingBlocks (s : Seq μ) (j : Fin (ℓ + 1)) : Multiset I :=
  blackBefore s (blockBoundary s (j + 1)) - blackBefore s (blockBoundary s j)

theorem blockPrefix_loadingBlocks {s : Seq μ} (hs : IsRedOrdered s) :
    ∀ n, n ≤ ℓ + 1 → blockPrefix (loadingBlocks s) n = blackBefore s (blockBoundary s n)
  | 0, _ => by rw [blockPrefix_zero, blockBoundary, blackBefore_zero]
  | n + 1, h => by
    rw [blockPrefix_succ _ (by omega : n < ℓ + 1), blockPrefix_loadingBlocks hs n (by omega),
      loadingBlocks]
    exact add_tsub_cancel_of_le (blackBefore_mono s (blockBoundary_le_succ hs n))

theorem blockBoundary_one_of_not_isViolated {s : Seq μ} (hs : IsRedOrdered s)
    (hv : ¬ IsViolated s) : blockBoundary s 1 = 0 := by
  by_cases hm : 0 < m
  · have hl : ¬ (s.lbl ⟨0, hm⟩).isLeft := fun h => hv ⟨hm, h⟩
    obtain ⟨r, hr⟩ : ∃ r, s.lbl ⟨0, hm⟩ = .inr r := by
      cases hc : s.lbl ⟨0, hm⟩ with
      | inl i => rw [hc] at hl; exact absurd rfl hl
      | inr r => exact ⟨r, rfl⟩
    have h0 : (⟨0, hm⟩ : Fin m) = redPos s r := eq_redPos hr
    have hℓ : 0 < ℓ := Fin.pos r
    simp only [blockBoundary, hℓ, ↓reduceDIte]
    by_contra hne
    have hlt : (⟨0, hm⟩ : Fin m) < redPos s ⟨0, hℓ⟩ := Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero hne)
    rw [h0, redPos_lt_iff hs] at hlt
    exact absurd hlt (Nat.not_lt_zero _)
  · simp only [blockBoundary]
    split_ifs
    · exact absurd (Fin.pos (redPos s ⟨0, ‹_›⟩)) hm
    · omega

/-- **The blocks of a non-violated loading** (Webster, arXiv:1309.3796v3, §5.2): for a
red-ordered loading `s` of `T^λ_ν` that is not violated there are blocks `b` with `b_0 = 0`,
`b_0 + ⋯ + b_ℓ = ν` whose root function is the black count of `s`. -/
theorem exists_blocks_of_not_isViolated {s : Seq μ} (hs : IsRedOrdered s)
    (hv : ¬ IsViolated s) :
    ∃ b : Fin (ℓ + 1) → Multiset I,
      b 0 = 0 ∧ blockPrefix b (ℓ + 1) = ν ∧ blockRoot b = blackCount s := by
  refine ⟨loadingBlocks s, ?_, ?_, ?_⟩
  · have h1 := blockPrefix_loadingBlocks hs 1 (by omega)
    rw [blockPrefix_succ _ (by omega : 0 < ℓ + 1), blockPrefix_zero, zero_add,
      blockBoundary_one_of_not_isViolated hs hv, blackBefore_zero] at h1
    exact h1
  · rw [blockPrefix_loadingBlocks hs _ le_rfl]
    simp only [blockBoundary, lt_irrefl ℓ, ↓reduceDIte]
    exact blackBefore_card s
  · funext r i
    rw [blockRoot, blockPrefix_loadingBlocks hs _ (by omega), count_blackBefore,
      blackCount_eq_countBefore]
    simp only [blockBoundary, r.2, ↓reduceDIte]

end Blocks

/-! ### The strata -/

section Mono

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {ν : Multiset I}

/-- The idempotent of a violated red-ordered loading vanishes in `T^λ_ν`. -/
theorem seqIdem_eq_zero_of_isViolated {s : Seq (stendhalWeight ℓ ν)} (hs : IsRedOrdered s)
    (hv : IsViolated s) : seqIdem Q Λ s hs = 0 := by
  change (StendhalAlgebra.violatedIdeal k Q Λ ν).ringCon.mk' (StendhalAlgebra.e s hs) = 0
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
  exact TwoSidedIdeal.subset_span ⟨s, hs, hv, rfl⟩

variable (Q Λ) in
/-- When every red-ordered loading with black count `ξ` is violated, `e_ξ = 0` in `T^λ_ν`. -/
theorem stratumIdempotent_eq_zero_of_isViolated (ξ : Fin ℓ → I → ℕ)
    (h : ∀ t : {s : Seq (stendhalWeight ℓ ν) // IsRedOrdered s},
      loadingCount t = ξ → IsViolated t.1) :
    stratumIdempotent (loadingIdem Q Λ (ν := ν)) loadingCount ξ = 0 :=
  Finset.sum_eq_zero fun t ht =>
    seqIdem_eq_zero_of_isViolated t.2
      (h t ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 ht).2)

/-- When every red-ordered loading with black count `ξ` is violated, induction along the corner
of the stratum `ξ` gives zero modules: the corner `Ā_ξ ē_ξ` is zero since `ē_ξ = 0`. -/
theorem subsingleton_stratumInduction_of_isViolated (ξ : Fin ℓ → I → ℕ)
    (h : ∀ t : {s : Seq (stendhalWeight ℓ ν) // IsRedOrdered s},
      loadingCount t = ξ → IsViolated t.1)
    (N : Type) [AddCommGroup N]
    [Module (StratumCorner (loadingCount (ν := ν)) ξ (orthogonalIdempotents_loadingIdem Q Λ)) N] :
    Subsingleton (Ind N (stratumCornerIncl (loadingCount (ν := ν)) ξ
      (orthogonalIdempotents_loadingIdem Q Λ))) := by
  have h1 : stratumCornerIncl (loadingCount (ν := ν)) ξ (orthogonalIdempotents_loadingIdem Q Λ) 1
      = 0 := by
    change Ideal.Quotient.mk _ (stratumIdempotent (loadingIdem Q Λ (ν := ν)) loadingCount ξ) = 0
    rw [stratumIdempotent_eq_zero_of_isViolated Q Λ ξ h, map_zero]
  have hz : ∀ z : Corner (stratumCornerIncl (loadingCount (ν := ν)) ξ
      (orthogonalIdempotents_loadingIdem Q Λ)), z = 0 := fun ⟨w, hw⟩ => by
    have hw' : w * stratumCornerIncl (loadingCount (ν := ν)) ξ
        (orthogonalIdempotents_loadingIdem Q Λ) 1 = w := hw
    rw [h1, mul_zero] at hw'
    exact Subtype.ext hw'.symm
  have ht : ∀ t : Ind N (stratumCornerIncl (loadingCount (ν := ν)) ξ
      (orthogonalIdempotents_loadingIdem Q Λ)), t = 0 := fun t => by
    induction t using Ind.induction_on with
    | zero => rfl
    | tmul z n => rw [hz z, Ind.zero_tmul]
    | add s t hs ht => rw [hs, ht, add_zero]
  exact ⟨fun x y => (ht x).trans (ht y).symm⟩

variable (Λ) in
/-- **`Δ_ξ` preserves monomorphisms** for every stratum `ξ` of `T^λ_ν` (Webster,
arXiv:1309.3796v3, proof of Corollary 5.27; the field `preservesMono` of Definition 2.1): the
left adjoint `Δ_ξ = Ā_ξ ē_ξ ⊗_{E_ξ} -` of `π_ξ` preserves monomorphisms. If some red-ordered
loading with black count `ξ` is not violated, its blocks reduce this to
`preservesMonomorphisms_stratumStandardization` (Proposition 5.7); otherwise `Δ_ξ` is zero. -/
theorem preservesMonomorphisms_standardizationOfStratum (hQ : KLRSymm Q) (ν : Multiset I)
    (ξ : Fin ℓ → I → ℕ) :
    (InductionAlong.functor.{0, 0} (stratumCornerIncl (loadingCount (ν := ν)) ξ
      (orthogonalIdempotents_loadingIdem Q Λ)) ⋙
      (stratumEquivalence (loadingIdem Q Λ (ν := ν)) loadingCount ξ).functor).PreservesMonomorphisms
    := by
  by_cases h : ∀ t : {s : Seq (stendhalWeight ℓ ν) // IsRedOrdered s},
      loadingCount t = ξ → IsViolated t.1
  · have : (InductionAlong.functor.{0, 0} (stratumCornerIncl (loadingCount (ν := ν)) ξ
        (orthogonalIdempotents_loadingIdem Q Λ))).PreservesMonomorphisms :=
      ⟨fun {X _} _ _ => by
        rw [ModuleCat.mono_iff_injective]
        exact fun x y _ => (subsingleton_stratumInduction_of_isViolated ξ h X).elim x y⟩
    infer_instance
  · simp only [not_forall] at h
    obtain ⟨t, ht, hv⟩ := h
    obtain ⟨b, hb0, hb, hξ⟩ := exists_blocks_of_not_isViolated t.2 hv
    have hξ' : blockRoot b = ξ := hξ.trans ht
    clear hξ ht hv t
    subst hξ' hb
    exact preservesMonomorphisms_stratumStandardization hQ b hb0 _

end Mono

end Categorification.TensorProductCategorification
