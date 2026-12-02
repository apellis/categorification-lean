/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.LabelTwoUnknotGrading
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The signed series of the label-two middle homology

Webster, arXiv:1309.3796v3, §8.2, pp. 84–85, Proposition 8.4.
The two-step recurrence of the signed middle contribution gives the
denominator `1 - q⁻⁴t²`. The displayed formula follows from the middle
contribution and the two exterior scalars with the shifts of the
proposition. Multiplying by `t²` places all three terms in the formal
power series ring with Laurent polynomial coefficients.

This calculation uses the shifts of the displayed decomposition as input.
The comparison with the diagrammatic unknot's graded derived tensor
remains open.

In characteristic two the scalar and epsilon classes survive in every
homological degree, giving a different signed middle series.
-/

namespace Categorification.Webster.LabelTwo

open LaurentPolynomial PowerSeries

noncomputable section

local notation "L" => LaurentPolynomial ℤ
local notation "q[" j "]" => (LaurentPolynomial.T j : L)
local notation "t" => (PowerSeries.X : PowerSeries L)
local notation "Cₚ" => (PowerSeries.C : L →+* PowerSeries L)

/-- Coefficients of the signed middle homology series after removing
the degree-zero scalar class. -/
def middleTailCoeff (n : ℕ) : L :=
  if Even n then q[-2*(n:ℤ)-2] else -q[-2*(n:ℤ)]

private theorem middleTailCoeff_add_two (n : ℕ) :
    middleTailCoeff (n+2) = q[-4] * middleTailCoeff n := by
  have h : Even (n+2) ↔ Even n := by
    rw [Nat.even_add]
    simp
  unfold middleTailCoeff
  by_cases hn : Even n
  · rw [ite_eq_left (h.mpr hn),ite_eq_left hn,← LaurentPolynomial.T_add]
    congr 1
    omega
  · have he : -2*((n+2:ℕ):ℤ) = (-4:ℤ) + -2*(n:ℤ) := by omega
    rw [ite_eq_right (fun h' => hn (h.mp h')),ite_eq_right hn,mul_neg,
      ← LaurentPolynomial.T_add,he]

/-- The signed contribution of the specialized middle complex, including
its degree-zero scalar class. The homological sign is as in Webster,
arXiv:1309.3796v3, Theorem 8.2. -/
def signedMiddleSeries : PowerSeries L := 1 + PowerSeries.mk middleTailCoeff

theorem signedMiddleSeries_coeff_zero : PowerSeries.coeff 0 signedMiddleSeries = 1 + q[-2] := by
  simp [signedMiddleSeries,middleTailCoeff]

theorem signedMiddleSeries_coeff_succ (n : ℕ) :
    PowerSeries.coeff (n+1) signedMiddleSeries =
      if Even n then -q[-2*((n+1:ℕ):ℤ)] else q[-2*((n+1:ℕ):ℤ)-2] := by
  by_cases h : Even n <;> simp [signedMiddleSeries,middleTailCoeff,Nat.even_add_one,h]

/-- In positive homological degree at an internal shift in the support,
the series coefficient is its Laurent monomial with the homological sign. -/
theorem signedMiddleSeries_coeff_of_support (n : ℕ) (q : ℤ)
    (hq : InternalSupport (n+1) q) :
    PowerSeries.coeff (n+1) signedMiddleSeries = if Even n then -q[q] else q[q] := by
  rw [signedMiddleSeries_coeff_succ]
  by_cases hn : Even n
  · have hq' : q = -2*((n+1:ℕ):ℤ) := by
      simpa only [InternalSupport,ite_eq_left hn] using hq
    simp only [hq',ite_eq_left hn]
  · have hq' : q = -2*((n+1:ℕ):ℤ)-2 := by
      simpa only [InternalSupport,ite_eq_right hn] using hq
    simp only [hq',ite_eq_right hn]

open Classical in
private theorem internalHomology_finrank {k : Type*} [Field k] (h₂ : (2 : k) ≠ 0)
    (n : ℕ) (j : ℤ) :
    Module.finrank k (internalHomology (k := k) n j) = if InternalSupport n j then 1 else 0 := by
  classical
  by_cases hs : InternalSupport n j
  · rw [ite_eq_left hs]
    suffices Nonempty (internalHomology (k := k) n j ≃ₗ[k] k) by
      obtain ⟨e⟩ := this
      exact e.finrank_eq.trans (Module.finrank_self k)
    cases n with
    | zero =>
      rcases hs with rfl | rfl
      · exact ⟨internalHomology_zero_scalar⟩
      · exact ⟨internalHomology_zero_epsilon⟩
    | succ n =>
      by_cases he : Even n
      · have hj : j = -2 * ((n + 1 : ℕ) : ℤ) := by
          simpa only [InternalSupport, ite_eq_left he] using hs
        subst j
        exact ⟨internalHomology_odd n he h₂⟩
      · have hj : j = -2 * ((n + 1 : ℕ) : ℤ) - 2 := by
          simpa only [InternalSupport, ite_eq_right he] using hs
        subst j
        exact ⟨internalHomology_positiveEven n he h₂⟩
  · rw [ite_eq_right hs]
    let : Subsingleton (internalHomology (k := k) n j) :=
      internalHomology_off_support n j h₂ hs
    exact Module.finrank_zero_of_subsingleton

/-- Every coefficient of the signed middle series is the signed dimension
of the corresponding homogeneous homology component of the specialized
complex. The positive-degree comparison uses characteristic different
from two. -/
theorem signedMiddleSeries_coeff_eq_finrank {k : Type*} [Field k] (h₂ : (2 : k) ≠ 0)
    (n : ℕ) (j : ℤ) :
    (PowerSeries.coeff n signedMiddleSeries).coeff j =
      if Even n then (Module.finrank k (internalHomology (k := k) n j) : ℤ)
      else -(Module.finrank k (internalHomology (k := k) n j) : ℤ) := by
  rw [internalHomology_finrank h₂ n j]
  cases n with
  | zero =>
    rw [signedMiddleSeries_coeff_zero, ← LaurentPolynomial.T_zero]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply]
    by_cases h₀ : j = 0 <;> by_cases hminus : j = -2 <;>
      simp_all [InternalSupport, eq_comm]
  | succ n =>
    rw [signedMiddleSeries_coeff_succ]
    by_cases he : Even n <;>
      simp [he, Nat.even_add_one, InternalSupport, AddMonoidAlgebra.coeff_neg, eq_comm]

/-- The denominator of Webster's signed middle series. -/
def middleDenominator : PowerSeries L := 1 - Cₚ q[-4] * t^2

theorem middleDenominator_isUnit : IsUnit middleDenominator :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [middleDenominator])

private theorem middleTail_relation :
    middleDenominator * PowerSeries.mk middleTailCoeff = Cₚ q[-2] * (1-t) := by
  apply PowerSeries.ext
  intro n
  rw [middleDenominator,sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,
    map_sub,PowerSeries.coeff_one,PowerSeries.coeff_X]
  cases n with
  | zero => simp [middleTailCoeff]
  | succ n =>
      cases n with
      | zero => simp [middleTailCoeff]
      | succ n =>
          simp [middleTailCoeff_add_two n]

/-- The signed two-periodic middle contribution of the label-two unknot
has numerator `q⁻²(1-t)` after subtracting the scalar constant term. -/
theorem signedMiddleSeries_relation :
    middleDenominator * signedMiddleSeries = middleDenominator + Cₚ q[-2] * (1-t) := by
  rw [signedMiddleSeries,mul_add,mul_one,middleTail_relation]

/-- The series assembled from the three summands of Proposition 8.4,
multiplied by (t^2) to place it in the power series ring. -/
def shiftedDecompositionSeries : PowerSeries L :=
  Cₚ q[2] + t^2 * signedMiddleSeries + Cₚ q[-2] * t^4

/-- The two exterior scalars and the signed middle contribution give the
formula of Webster, arXiv:1309.3796v3, Proposition 8.4, after multiplication
by `t²(1 - q⁻⁴t²)`. -/
theorem shiftedDecompositionSeries_relation :
    middleDenominator * shiftedDecompositionSeries =
      middleDenominator * (Cₚ q[2] + t^2 + Cₚ q[-2] * t^4) +
        Cₚ q[-2] * (t^2 - t^3) := by
  unfold shiftedDecompositionSeries
  have hm : middleDenominator * (t^2 * signedMiddleSeries) =
      t^2 * (middleDenominator + Cₚ q[-2] * (1-t)) := by
    rw [mul_left_comm, signedMiddleSeries_relation]
  rw [mul_add, mul_add, hm]
  ring

private def finiteDenominator : Polynomial L :=
  1 - Polynomial.C q[-4] * Polynomial.X^2

private def finiteNumerator : Polynomial L :=
  finiteDenominator * (Polynomial.C q[2] + Polynomial.X^2 + Polynomial.C q[-2] * Polynomial.X^4) +
    Polynomial.C q[-2] * (Polynomial.X^2 - Polynomial.X^3)

/-- The finite polynomial representation of the shifted series has nonzero
denominator at `t = 1` and specializes there to the quantum integer
`q⁻² + 1 + q²`, as in Webster, arXiv:1309.3796v3, Proposition 8.4. -/
theorem shiftedDecompositionSeries_polynomial_representation :
    ∃ numerator denominator : Polynomial L,
      (↑denominator : PowerSeries L) = middleDenominator ∧
      (↑denominator : PowerSeries L) * shiftedDecompositionSeries = ↑numerator ∧
      denominator.eval 1 ≠ 0 ∧
      ∀ e : L, numerator.eval 1 = denominator.eval 1 * e ↔ e = q[-2] + 1 + q[2] := by
  have hden : (1 - q[-4] : L) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h0 := congrArg (fun a : L => a.coeff 0) h
    change (Finsupp.single 0 (1 : ℤ) : ℤ →₀ ℤ) 0 =
      (Finsupp.single (-4) (1 : ℤ) : ℤ →₀ ℤ) 0 at h0
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : 0 ≠ (-4 : ℤ))] at h0
    exact one_ne_zero h0
  refine ⟨finiteNumerator, finiteDenominator, ?_, ?_, ?_, ?_⟩
  · simp [finiteDenominator, middleDenominator]
  · simpa [finiteNumerator, finiteDenominator, middleDenominator] using
      shiftedDecompositionSeries_relation
  · simpa [finiteDenominator] using hden
  · intro e
    simp only [finiteNumerator, finiteDenominator, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, one_pow, mul_one, sub_self, mul_zero, add_zero]
    rw [mul_right_inj' hden]
    have ht : (q[2] + 1 + q[-2] : L) = q[-2] + 1 + q[2] := by ring
    rw [ht, eq_comm]

private def middleCharacteristicTwoCoeff (n : ℕ) : L :=
  if Even n then q[-2 * (n : ℤ)] + q[-2 * (n : ℤ) - 2]
  else -(q[-2 * (n : ℤ)] + q[-2 * (n : ℤ) - 2])

/-- The signed series of the specialized middle homology in characteristic
two. Both homogeneous classes occur in every homological degree. -/
def signedMiddleSeriesCharacteristicTwo : PowerSeries L :=
  PowerSeries.mk middleCharacteristicTwoCoeff

/-- The characteristic-two series records the signed dimensions over the
field of all homogeneous components of the specialized middle homology. -/
theorem signedMiddleSeriesCharacteristicTwo_coeff_eq_finrank {k : Type*} [Field k]
    (h₂ : (2 : k) = 0) (n : ℕ) (j : ℤ) :
    (PowerSeries.coeff n signedMiddleSeriesCharacteristicTwo).coeff j =
      if Even n then (Module.finrank k (internalHomology (k := k) n j) : ℤ)
      else -(Module.finrank k (internalHomology (k := k) n j) : ℤ) := by
  have hdim : Module.finrank k (internalHomology (k := k) n j) =
      (if j = -2 * (n : ℤ) then 1 else 0) +
        (if j = -2 * (n : ℤ) - 2 then 1 else 0) := by
    by_cases hs : j = -2 * (n : ℤ)
    · subst j
      have hne : -2 * (n : ℤ) ≠ -2 * (n : ℤ) - 2 := by omega
      rw [ite_eq_left rfl, ite_eq_right hne, add_zero]
      exact (internalHomology_scalar_of_two_eq_zero h₂ n).finrank_eq.trans (Module.finrank_self k)
    · by_cases he : j = -2 * (n : ℤ) - 2
      · subst j
        rw [ite_eq_right hs, ite_eq_left rfl, zero_add]
        exact (internalHomology_epsilon_of_two_eq_zero h₂ n).finrank_eq.trans (Module.finrank_self k)
      · let : Subsingleton (internalHomology (k := k) n j) :=
          internalHomology_off_support_of_two_eq_zero h₂ n j hs he
        rw [ite_eq_right hs, ite_eq_right he, add_zero]
        exact Module.finrank_zero_of_subsingleton
  rw [signedMiddleSeriesCharacteristicTwo, PowerSeries.coeff_mk, middleCharacteristicTwoCoeff, hdim]
  by_cases hn : Even n <;>
    simp [hn, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, eq_comm]

private theorem middleCharacteristicTwoCoeff_succ (n : ℕ) :
    middleCharacteristicTwoCoeff (n + 1) + q[-2] * middleCharacteristicTwoCoeff n = 0 := by
  have hs : (-2 : ℤ) + -2 * (n : ℤ) = -2 * ((n + 1 : ℕ) : ℤ) := by omega
  have he : (-2 : ℤ) + (-2 * (n : ℤ) - 2) = -2 * ((n + 1 : ℕ) : ℤ) - 2 := by omega
  have hshift : q[-2] * (q[-2 * (n : ℤ)] + q[-2 * (n : ℤ) - 2]) =
      q[-2 * ((n + 1 : ℕ) : ℤ)] + q[-2 * ((n + 1 : ℕ) : ℤ) - 2] := by
    rw [mul_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, hs, he]
  unfold middleCharacteristicTwoCoeff
  by_cases hn : Even n
  · have hsucc : ¬ Even (n + 1) := by simp [Nat.even_add_one, hn]
    rw [ite_eq_right hsucc, ite_eq_left hn, hshift, neg_add_cancel]
  · have hsucc : Even (n + 1) := by simp [Nat.even_add_one, hn]
    rw [ite_eq_left hsucc, ite_eq_right hn, mul_neg, hshift, add_neg_cancel]

/-- The signed middle series in characteristic two is
`(1 + q⁻²) / (1 + q⁻²t)`, written with the denominator cleared. -/
theorem signedMiddleSeriesCharacteristicTwo_relation :
    (1 + Cₚ q[-2] * t) * signedMiddleSeriesCharacteristicTwo = Cₚ (1 + q[-2]) := by
  apply PowerSeries.ext
  intro n
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
  cases n with
  | zero => simp [signedMiddleSeriesCharacteristicTwo, middleCharacteristicTwoCoeff]
  | succ n =>
    simpa [signedMiddleSeriesCharacteristicTwo] using middleCharacteristicTwoCoeff_succ n

end

end Categorification.Webster.LabelTwo
