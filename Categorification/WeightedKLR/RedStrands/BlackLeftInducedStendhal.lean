/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.StendhalQuotientRightOrthogonal
import Categorification.KLR.Crystal.IndDecomp
import Categorification.KLR.ConcatAssoc
import Categorification.KLR.Mackey

/-!
# Modules induced from a black block act through Webster's algebra

Let `R = R(ν + ν')` be the KLR algebra of black and red labels (`stendhalQ Q Λ`), with `ν`
black, and `N` an `R(ν) ⊗ R(ν')`-module on which `R(ν')` acts through Webster's algebra
`T̃` of its red strands: `1 ⊗ e(j)` kills `N` when the red strands of `j` are out of order, and
`1 ⊗ (the dot on a red strand)` kills `N`. Then the induced module
`Ind N = R 1_{ν,ν'} ⊗_{R(ν) ⊗ R(ν')} N` has the same two properties over `R`:

* `e(s) Ind N = 0` when the red strands of `s` are out of order
  (`e_smul_ind_eq_zero_of_not_isRedOrdered`): in the shuffle coordinates of `Ind N`
  (`indDecomp`), `e(s)` acts on the summand of a shuffle `u` through `1_{u s}`, and `u s = i j`
  forces the red strands of `j` out of order, since a shuffle keeps the order of the strands of
  each block and the strands of `ν` are black (`not_isRedOrdered_of_shuffle_append`);
* the dot on a red strand kills `Ind N` (`klrRedDotSum_smul_ind_eq_zero`): it is central
  (`commute_klrRedDotSum`) and `1_{ν,ν'} z = ι(1 ⊗ z')` with `z'` the dot on that strand in
  `R(ν')` (`oneConcat_mul_klrRedDotSum`).

When `ν + ν'` is a weight of Stendhal diagrams, the kernel of `R → T̃` therefore kills `Ind N`
(`stendhalOfKLR_ker_smul_ind`). This is the input of the base change (B-e) of Claim B in the
trace half of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, proof of Lemma 7.19: a layer induced over the KLR algebra of the window from a
black block is a `T̃`-module. Webster's proof does not spell this out. Symmetric `Q`.

## Main definitions

* `Stendhal.klrRedDots`, `Stendhal.klrRedDotSum`, `Stendhal.indCastModule`.

## Main results

* `Stendhal.not_isRedOrdered_of_shuffle_append`,
  `Stendhal.e_smul_ind_eq_zero_of_not_isRedOrdered`, `Stendhal.oneConcat_mul_klrRedDotSum`,
  `Stendhal.commute_klrRedDotSum`, `Stendhal.klrRedDotSum_smul_ind_eq_zero`,
  `Stendhal.stendhalOfKLR_ker_smul_ind`.
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA Equiv MulOpposite
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}

set_option hygiene false in
local notation "S" => stendhalQ Q Λ

/-! ### Idempotents -/

section Idem

variable {ν ν' : Multiset (I ⊕ Fin ℓ)}

omit [DecidableEq I] in
/-- **A shuffle keeps the red strands of the second block in order**: if the strands of `ν` are
black, `u` is a shuffle of `(ν, ν')` and `u s = i j`, then the red strands of `j` are out of
order whenever those of `s` are. -/
theorem not_isRedOrdered_of_shuffle_append (hν : ∀ x ∈ ν, x.isLeft)
    (u : Shuffle (Seq.card_add' ν ν')) {s : Seq (ν + ν')} (hs : ¬ IsRedOrdered s)
    {i : Seq ν} {j : Seq ν'} (h : i.append j = u.1 • s) : ¬ IsRedOrdered j := by
  intro hj
  apply hs
  intro a b r r' hab ha hb
  have hlbl : ∀ c : Fin (Multiset.card (ν + ν')), ∀ r₀ : Fin ℓ, s.lbl c = .inr r₀ →
      ∃ y : Fin (Multiset.card ν'),
        blockEquiv (Seq.card_add' ν ν') (Sum.inr y) = u.1 c ∧ j.lbl y = .inr r₀ := by
    intro c r₀ hc
    have hu : (i.append j).1 (u.1 c) = .inr r₀ := by
      rw [h, Seq.smul_apply, Equiv.symm_apply_apply]; exact hc
    by_cases hlt : (u.1 c).val < Multiset.card ν
    · rw [Seq.append_apply_lt _ _ _ hlt] at hu
      have := hν _ (i.mem ⟨(u.1 c).val, hlt⟩)
      rw [hu] at this
      exact absurd this (by simp)
    · refine ⟨⟨(u.1 c).val - Multiset.card ν, ?_⟩, ?_, ?_⟩
      · have := (u.1 c).2; simp only [Multiset.card_add] at this; omega
      · ext; simp only [blockEquiv_inr_val]; omega
      · rw [Seq.append_apply_ge _ _ _ (by omega)] at hu
        exact hu
  obtain ⟨ya, hya, hja⟩ := hlbl a r ha
  obtain ⟨yb, hyb, hjb⟩ := hlbl b r' hb
  refine hj ya yb r r' ?_ hja hjb
  have hmono := u.2.2
  rw [← hmono.lt_iff_lt]
  change u.1⁻¹ _ < u.1⁻¹ _
  rw [hya, hyb]
  simpa using hab

variable (hsym : KLRSymm S) {N : Type} [AddCommGroup N] [Module k N]
  [Module (TensorKLR S ν ν') N] [IsScalarTower k (TensorKLR S ν ν') N]

include hsym in
/-- **Idempotents with the red strands out of order kill a module induced from a black
block**, if those of the second block kill `N`. -/
theorem e_smul_ind_eq_zero_of_not_isRedOrdered (hν : ∀ x ∈ ν, x.isLeft)
    (hN : ∀ (i : Seq ν) (j : Seq ν'), ¬ IsRedOrdered j → ∀ n : N,
      ((e i ⊗ₜ e j : TensorKLR S ν ν') • n) = 0)
    {s : Seq (ν + ν')} (hs : ¬ IsRedOrdered s) (y : Ind S ν ν' N) :
    (e s : KLRAlgebra k S (ν + ν')) • y = 0 := by
  apply (indDecomp hsym N).injective
  funext u
  rw [indDecomp_e_smul, map_zero, Pi.zero_apply, concatIdem, Finset.sum_smul]
  refine Finset.sum_eq_zero fun p hp => hN p.1 p.2 ?_ _
  exact not_isRedOrdered_of_shuffle_append hν u hs (Finset.mem_filter.1 hp).2

end Idem

/-! ### The dot on a red strand -/

section Dots

variable {μ : Multiset (I ⊕ Fin ℓ)}

/-- The sum of the dots on the strands of `i` labelled `λ_r`, for any weight. -/
def klrRedDots (r : Fin ℓ) (i : Seq μ) : KLRAlgebra k S μ :=
  ∑ b : Fin (Multiset.card μ), if i.lbl b = .inr r then x b else 0

variable (Q Λ μ) in
/-- **The dot on the red strand `λ_r`** in `R(μ)`, for any weight `μ`:
`∑_i (∑_{i_b = λ_r} x_b) e(i)`. -/
def klrRedDotSum (r : Fin ℓ) : KLRAlgebra k S μ :=
  ∑ i : Seq μ, klrRedDots r i * e i

theorem klrRedDotSum_stendhalWeight (ν : Multiset I) (r : Fin ℓ) :
    klrRedDotSum Q Λ (stendhalWeight ℓ ν) r = redDotSum Q Λ ν r := rfl

theorem castAlg_klrRedDotSum {μ₁ μ₂ : Multiset (I ⊕ Fin ℓ)} (h : μ₁ = μ₂) (r : Fin ℓ) :
    castAlg S h (klrRedDotSum Q Λ μ₁ r) = klrRedDotSum Q Λ μ₂ r := by
  subst h; rfl

/-- **The dot on a red strand is central**, for a weight of Stendhal diagrams. -/
theorem commute_klrRedDotSum {η : Multiset I} (h : μ = stendhalWeight ℓ η) (r : Fin ℓ)
    (y : KLRAlgebra k S μ) : Commute (klrRedDotSum Q Λ μ r) y := by
  apply (castAlg S h).injective
  rw [map_mul, map_mul, castAlg_klrRedDotSum, klrRedDotSum_stendhalWeight]
  exact redDotSum_commute r _

theorem e_mul_klrRedDotSum (r : Fin ℓ) (s : Seq μ) :
    (e s * klrRedDotSum Q Λ μ r : KLRAlgebra k S μ) = klrRedDots r s * e s := by
  have hc : ∀ i : Seq μ, Commute (e s : KLRAlgebra k S μ) (klrRedDots r i) := fun i =>
    Commute.sum_right _ _ _ fun c _ => by
      split_ifs
      exacts [(x_mul_e c s).symm, Commute.zero_right _]
  rw [klrRedDotSum, Finset.mul_sum]
  simp_rw [← mul_assoc, (hc _).eq, mul_assoc, e_mul_e, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

variable {ν ν' : Multiset (I ⊕ Fin ℓ)}

/-- The red dots of a concatenation with a black first block are those of the second block. -/
theorem klrRedDots_append (hν : ∀ x ∈ ν, x.isLeft) (r : Fin ℓ) (i : Seq ν) (j : Seq ν') :
    (klrRedDots r (i.append j) : KLRAlgebra k S (ν + ν')) =
      ∑ b : Fin (Multiset.card ν'), if j.lbl b = .inr r then x (Seq.posR ν b) else 0 := by
  rw [klrRedDots, ← (blockEquiv (Seq.card_add' ν ν')).sum_comp, Fintype.sum_sum_type]
  have h0 : ∀ a : Fin (Multiset.card ν),
      (if (i.append j).lbl (blockEquiv (Seq.card_add' ν ν') (Sum.inl a)) = .inr r then
        (x (blockEquiv (Seq.card_add' ν ν') (Sum.inl a)) : KLRAlgebra k S (ν + ν')) else 0) =
        0 := by
    intro a
    rw [ite_eq_right_iff]
    intro ha
    have hm := hν _ (i.mem a)
    have : (i.append j).lbl (blockEquiv (Seq.card_add' ν ν') (Sum.inl a)) = i.1 a :=
      Seq.append_posL i j a
    rw [this] at ha
    rw [ha] at hm
    exact absurd hm (by simp)
  rw [Finset.sum_eq_zero fun a _ => h0 a, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : (i.append j).lbl (blockEquiv (Seq.card_add' ν ν') (Sum.inr b)) = j.1 b :=
    Seq.append_posR i j b
  rw [this]
  rfl

theorem concat_one_tmul_klrRedDotSum (r : Fin ℓ) :
    concat S ν ν' (1 ⊗ₜ klrRedDotSum Q Λ ν' r) =
      ∑ j : Seq ν', ∑ b : Fin (Multiset.card ν'),
        if j.lbl b = .inr r then x (Seq.posR ν b) * concat S ν ν' (1 ⊗ₜ e j) else 0 := by
  rw [klrRedDotSum, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [klrRedDots, Finset.sum_mul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← one_mul (1 : KLRAlgebra k S ν), ← Algebra.TensorProduct.tmul_mul_tmul, concat_mul,
      concat_one_tmul_x, mul_assoc, oneConcat_mul_concat, one_mul]
  · rw [zero_mul, TensorProduct.tmul_zero, map_zero]

/-- **`1_{ν,ν'} z = ι(1 ⊗ z')`** for the dot `z` on a red strand, when `ν` is black. -/
theorem oneConcat_mul_klrRedDotSum (hν : ∀ x ∈ ν, x.isLeft) (r : Fin ℓ) :
    (oneConcat S ν ν' * klrRedDotSum Q Λ (ν + ν') r : KLRAlgebra k S (ν + ν')) =
      concat S ν ν' (1 ⊗ₜ klrRedDotSum Q Λ ν' r) := by
  simp_rw [oneConcat_eq', Finset.sum_mul, e_mul_klrRedDotSum, klrRedDots_append hν,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [concat_one_tmul_klrRedDotSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [concat_one_tmul_e, Finset.mul_sum]
  · simp

variable {N : Type} [AddCommGroup N] [Module k N]
  [Module (TensorKLR S ν ν') N] [IsScalarTower k (TensorKLR S ν ν') N]

omit [IsScalarTower k (TensorKLR S ν ν') N] in
/-- **The dot on a red strand kills a module induced from a black block**, if the dot on that
strand in the second block kills `N`. -/
theorem klrRedDotSum_smul_ind_eq_zero (hν : ∀ x ∈ ν, x.isLeft) {η : Multiset I}
    (hη : ν + ν' = stendhalWeight ℓ η) (r : Fin ℓ)
    (hN : ∀ n : N, ((1 ⊗ₜ klrRedDotSum Q Λ ν' r : TensorKLR S ν ν') • n) = 0)
    (y : Ind S ν ν' N) : (klrRedDotSum Q Λ (ν + ν') r : KLRAlgebra k S (ν + ν')) • y = 0 := by
  induction y using BalancedTensor.induction_on with
  | zero => rw [smul_zero]
  | tmul m n =>
    rw [BalancedTensor.smul_tmul']
    have hm : (klrRedDotSum Q Λ (ν + ν') r • m : IndBimod S ν ν') =
        op (1 ⊗ₜ klrRedDotSum Q Λ ν' r : TensorKLR S ν ν') • m := by
      apply Subtype.ext
      rw [coe_op_smul, unop_op, Submodule.coe_smul, smul_eq_mul,
        (commute_klrRedDotSum hη r m.1).eq, ← oneConcat_mul_klrRedDotSum hν, ← mul_assoc,
        show (m.1 * oneConcat S ν ν' : KLRAlgebra k S (ν + ν')) = m.1 from m.2]
    rw [hm, BalancedTensor.op_smul_tmul, hN, BalancedTensor.tmul_zero]
  | add y y' hy hy' => rw [smul_add, hy, hy', add_zero]

end Dots

/-! ### The kernel of `R → T̃` -/

theorem castAlg_symm_apply' {μ₁ μ₂ : Multiset (I ⊕ Fin ℓ)} (h : μ₁ = μ₂)
    (a : KLRAlgebra k S μ₂) : (castAlg S h).symm a = castAlg S h.symm a := by
  subst h; rfl

omit [DecidableEq I] in
theorem isRedOrdered_seqCast_of_eq {μ₁ μ₂ : Multiset (I ⊕ Fin ℓ)} (h : μ₁ = μ₂) (s : Seq μ₁) :
    IsRedOrdered (seqCast h s) ↔ IsRedOrdered s := by
  subst h; rfl

section Kernel

variable {ν ν' : Multiset (I ⊕ Fin ℓ)} {η : Multiset I} (hη : ν + ν' = stendhalWeight ℓ η)
  (hsym : KLRSymm S) (N : Type) [AddCommGroup N] [Module k N]
  [Module (TensorKLR S ν ν') N] [IsScalarTower k (TensorKLR S ν ν') N]

/-- `Ind N` as a module over `R(stendhalWeight ℓ η)`, through `ν + ν' = stendhalWeight ℓ η`. -/
abbrev indCastModule : Module (KLRAlgebra k S (stendhalWeight ℓ η)) (Ind S ν ν' N) :=
  Module.compHom _ (castAlg S hη).symm.toRingHom

omit [IsScalarTower k (TensorKLR S ν ν') N] in
theorem indCastModule_smul (a : KLRAlgebra k S (stendhalWeight ℓ η)) (y : Ind S ν ν' N) :
    letI := indCastModule (Q := Q) (Λ := Λ) hη N
    a • y = (castAlg S hη).symm a • y := rfl

include hsym in
/-- **The kernel of `R → T̃^λ` kills a module induced from a black block** on which the second
block acts through `T̃` (Webster v3, proof of Lemma 7.19, trace half, Claim B (B-e)). -/
theorem stendhalOfKLR_ker_smul_ind (hν : ∀ x ∈ ν, x.isLeft)
    (hNe : ∀ (i : Seq ν) (j : Seq ν'), ¬ IsRedOrdered j → ∀ n : N,
      ((e i ⊗ₜ e j : TensorKLR S ν ν') • n) = 0)
    (hNd : ∀ (r : Fin ℓ) (n : N), ((1 ⊗ₜ klrRedDotSum Q Λ ν' r : TensorKLR S ν ν') • n) = 0)
    (a : KLRAlgebra k S (stendhalWeight ℓ η)) (ha : stendhalOfKLR Q Λ η a = 0)
    (y : Ind S ν ν' N) :
    letI := indCastModule (Q := Q) (Λ := Λ) hη N
    a • y = 0 := by
  letI := indCastModule (Q := Q) (Λ := Λ) hη N
  refine smul_eq_zero_of_stendhalOfKLR_eq_zero (M := Ind S ν ν' N) (fun s hs z => ?_)
    (fun r z => ?_) a ha y
  · rw [indCastModule_smul, castAlg_symm_apply', castAlg_e]
    exact e_smul_ind_eq_zero_of_not_isRedOrdered hsym hν hNe
      (fun ho => hs ((isRedOrdered_seqCast_of_eq _ s).1 ho)) z
  · rw [indCastModule_smul, castAlg_symm_apply', ← klrRedDotSum_stendhalWeight,
      castAlg_klrRedDotSum]
    exact klrRedDotSum_smul_ind_eq_zero hν hη r (hNd r) z

end Kernel

end Categorification.Stendhal
