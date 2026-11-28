/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicAction.Global
import Categorification.TensorProductCategorification.Definition

/-!
# Blocks of the cyclotomic action of `g^{⊕n}` and tuples of roots

Webster, arXiv:1309.3796v3, Corollary 5.27; Losev–Webster, arXiv:1303.1336v3, §3.2, TPC1 and
TPC2. A block of the cyclotomic action of `g^{⊕n}` (`powerCyclotomicAction`) is a multiset `β`
of colours `Fin n × I`. Its parts in the copies give a tuple of roots `copyCounts β`, an element
of the poset `RootTuple I n` of TPC1, and the weight of the block is the weight of that tuple
for the highest weights `ν = -Λ` (`blockWeight_power`). A block is determined by its tuple
(`copyCounts_injective`), and every tuple arises (`copyCounts_ofRootTuple`).

## Main definitions

* `copyCounts β`: the tuple of roots `(β_j)_j` of a multiset of colours of `g^{⊕n}`.
* `ofRootTuple α`: the multiset of colours with tuple `α`.

## Main results

* `blockWeight_power`: `Σ_{c ∈ β} c_X - Λ = RootTuple.weight RD (-Λ) (copyCounts β)`.
* `copyCounts_injective`, `copyCounts_ofRootTuple`.
* `block_eq_of_blockWeight_eq`: with linearly independent simple roots, each weight space of
  `g^{⊕n}` has at most one block (the reading of TPC2 used for `grEquiv`).
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup KLR.CyclotomicAction

variable {I : Type*} [DecidableEq I] {n : ℕ}

/-- The tuple of roots `(β_j)_j` of a multiset `β` of colours of `g^{⊕n}`: `β_j(i)` counts the
colour `(j, i)`. -/
noncomputable def copyCounts (β : Multiset (Fin n × I)) : Fin n → I →₀ ℕ := fun j =>
  Multiset.toFinsupp ((β.filter fun c => c.1 = j).map Prod.snd)

@[simp] theorem copyCounts_zero :
    copyCounts (0 : Multiset (Fin n × I)) = (0 : Fin n → I →₀ ℕ) := by
  funext j
  simp [copyCounts]

theorem copyCounts_cons (c : Fin n × I) (β : Multiset (Fin n × I)) :
    copyCounts (c ::ₘ β) = RootTuple.bump (copyCounts β) c.1 c.2 := by
  funext j
  simp only [RootTuple.bump, copyCounts, Multiset.filter_cons]
  by_cases h : j = c.1
  · subst h
    simp only [Function.update_self, ite_true, Multiset.singleton_add, Multiset.map_cons]
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      add_comm]
  · simp only [Function.update_of_ne h, Ne.symm h, ite_false, zero_add]
    rfl

/-- The number of occurrences of the colour `(j, i)` in `β` is `β_j(i)`. -/
theorem copyCounts_apply (β : Multiset (Fin n × I)) (j : Fin n) (i : I) :
    copyCounts β j i = β.count (j, i) := by
  induction β using Multiset.induction_on with
  | empty => simp
  | cons c β ih =>
    rw [copyCounts_cons, Multiset.count_cons, ← ih]
    simp only [RootTuple.bump]
    by_cases hj : j = c.1
    · subst hj
      simp [Finsupp.single_apply, Prod.ext_iff, eq_comm]
    · simp [Prod.ext_iff, hj]

/-- **A block of `g^{⊕n}` is determined by its tuple of roots.** -/
theorem copyCounts_injective : Function.Injective (copyCounts (I := I) (n := n)) := by
  intro β β' h
  ext c
  rw [← copyCounts_apply, ← copyCounts_apply, h]

/-- The multiset of colours of `g^{⊕n}` with tuple of roots `α`. -/
noncomputable def ofRootTuple (α : RootTuple I n) : Multiset (Fin n × I) :=
  ∑ j, ((α j).toMultiset.map fun i => (j, i))

/-- **Every tuple of roots is the tuple of a block.** -/
theorem copyCounts_ofRootTuple (α : RootTuple I n) : copyCounts (ofRootTuple α) = α := by
  funext j
  ext i
  rw [copyCounts_apply, ofRootTuple, Multiset.count_sum']
  rw [Finset.sum_eq_single j]
  · rw [Multiset.count_map_eq_count' _ _ (fun a b h => (Prod.ext_iff.1 h).2),
      Finsupp.count_toMultiset]
  · intro j' _ hj'
    rw [Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨_, _, h⟩
    exact hj' (Prod.ext_iff.1 h).1
  · intro h; exact absurd (Finset.mem_univ j) h

universe u₁

variable {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]

/-- **The weight of a block of `g^{⊕n}`**: for highest weights `Λ = (Λ_j)_j`, the weight
`Σ_{c ∈ β} c_X - Λ` of the block `β` is the weight `RootTuple.weight RD (-Λ) (copyCounts β)` of
its tuple of roots, i.e. `-Λ_j + Σ_i β_j(i) i_X` in copy `j`. -/
theorem blockWeight_power (RD : UDot.WeightDatum C X Y) (Λ : Fin n → X)
    (β : Multiset (Fin n × I)) :
    blockWeight (RD.power n) Λ β = RootTuple.weight RD (-Λ) (copyCounts β) := by
  induction β using Multiset.induction_on with
  | empty =>
    funext j
    simp [blockWeight, RootTuple.weight]
  | cons c β ih =>
    rw [← Multiset.singleton_add, blockWeight_cons, Multiset.singleton_add, copyCounts_cons,
      RootTuple.weight_bump, ih]

/-- The highest-weight block `β = 0` has weight `-Λ`. -/
theorem blockWeight_power_zero (RD : UDot.WeightDatum C X Y) (Λ : Fin n → X) :
    blockWeight (RD.power n) Λ (0 : Multiset (Fin n × I)) =
      RootTuple.weight RD (-Λ) (0 : Fin n → I →₀ ℕ) := by
  rw [blockWeight_power, copyCounts_zero]

omit [DecidableEq I] in
/-- With linearly independent simple roots, a weight `ν + α` determines the tuple `α`. -/
theorem weight_injective {RD : UDot.WeightDatum C X Y} (hind : LinearIndependent ℤ RD.iX)
    (ν : Fin n → X) : Function.Injective (RootTuple.weight RD ν (n := n)) := by
  intro α α' h
  funext j
  have hj := add_left_cancel (congrFun h j)
  have key : ∀ β : I →₀ ℕ, (β.sum fun i m => m • RD.iX i) =
      Finsupp.linearCombination ℤ RD.iX (β.mapRange (fun m : ℕ => (m : ℤ)) Nat.cast_zero) := by
    intro β
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h0 := fun i => zero_smul ℤ (RD.iX i))]
    simp only [natCast_zsmul]
  rw [key, key] at hj
  ext i
  have := congrArg (fun l : I →₀ ℤ => l i) (hind hj)
  simpa using this

/-- **With linearly independent simple roots, a weight space of `g^{⊕n}` has at most one
block**: two blocks of the same weight are equal. -/
theorem block_eq_of_blockWeight_eq {RD : UDot.WeightDatum C X Y}
    (hind : LinearIndependent ℤ RD.iX) (Λ : Fin n → X) {β β' : Multiset (Fin n × I)}
    (h : blockWeight (RD.power n) Λ β = blockWeight (RD.power n) Λ β') : β = β' := by
  rw [blockWeight_power, blockWeight_power] at h
  exact copyCounts_injective (weight_injective hind (-Λ) h)

instance {RD : UDot.WeightDatum C X Y} [Fact (LinearIndependent ℤ RD.iX)] (Λ : Fin n → X)
    (μ : Fin n → X) : Subsingleton (WeightBlocks (RD.power n) Λ μ) :=
  ⟨fun β β' => Subtype.ext (block_eq_of_blockWeight_eq (Fact.out) Λ (β.2.trans β'.2.symm))⟩

end Categorification.TensorProductCategorification
