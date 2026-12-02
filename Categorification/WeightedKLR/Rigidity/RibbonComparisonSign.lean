/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.NegOnePow
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The scalar comparing the standard and Snyder–Tingley ribbon elements

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 8.8. The exponent uses the self-writhe of each labelled component in the
blackboard framing. This file proves the parity step and the framed-unlink calculation
from the scalar comparisons for a full twist and a zero-framed circle. The Reshetikhin–Turaev
local maps and the diagram moves used to reduce a link to an unlink are further inputs to the
proposition.
-/

open scoped BigOperators

namespace Categorification.Stendhal

variable {ι : Type*} [Fintype ι]

/-- The factor in Webster, arXiv:1309.3796v3, Proposition 8.8, as an integer unit.
`height i` is `2ρ∨(λᵢ)` and `selfWrithe i` is the signed count of self-crossings of component `i`
in a blackboard-framed diagram. -/
def ribbonComparisonSign (height selfWrithe : ι → ℤ) : ℤˣ :=
  ∏ i, (height i * (selfWrithe i - 1)).negOnePow

/-- The scalar in Webster's Proposition 8.8 is preserved by componentwise even changes of
self-writhe. At a crossing change a self-crossing contributes a change of `±2` on its component,
and a crossing between different components contributes zero to every self-writhe. -/
theorem ribbonComparisonSign_eq_of_even_sub (height selfWrithe selfWrithe' : ι → ℤ)
    (h : ∀ i, Even (selfWrithe' i - selfWrithe i)) :
    ribbonComparisonSign height selfWrithe' = ribbonComparisonSign height selfWrithe := by
  apply Finset.prod_congr rfl
  intro i _
  apply (Int.negOnePow_eq_iff _ _).2
  rw [← mul_sub, sub_sub_sub_cancel_right]
  exact (h i).mul_left _

/-- The framed-unlink scalar calculation in the proof of Webster, arXiv:1309.3796v3,
Proposition 8.8. The two scalar inputs are the effect of changing ribbon elements on a twist
and on a zero-framed circle, respectively (Snyder–Tingley, *The half-twist for Uq(g)
representations*, Algebra & Number Theory 3 (2009), Theorem 5.21, proof, pp. 831–832). Each unlink value
is expressed as the product of its framed-circle values. -/
theorem framedUnlink_ribbonComparisonSign {k : Type*} [Field k]
    (height framing : ι → ℤ) (twistStandard twistST dimStandard dimST : ι → k)
    (htwist : ∀ i, twistST i = (-1 : k) ^ height i * twistStandard i)
    (hdim : ∀ i, dimST i = (-1 : k) ^ (-height i) * dimStandard i) :
    (∏ i, twistST i ^ framing i * dimST i) =
      (((ribbonComparisonSign height framing : ℤˣ) : ℤ) : k) *
        ∏ i, twistStandard i ^ framing i * dimStandard i := by
  have hfactor (i : ι) :
      twistST i ^ framing i * dimST i =
        (-1 : k) ^ (height i * (framing i - 1)) * (twistStandard i ^ framing i * dimStandard i) := by
    calc
      _ = ((-1 : k) ^ (height i * framing i) * (-1 : k) ^ (-height i)) *
          (twistStandard i ^ framing i * dimStandard i) := by
        rw [htwist i, hdim i, mul_zpow, ← zpow_mul, mul_mul_mul_comm]
      _ = _ := by
        rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), mul_sub, mul_one, sub_eq_add_neg]
  calc
    _ = ∏ i, (-1 : k) ^ (height i * (framing i - 1)) *
        (twistStandard i ^ framing i * dimStandard i) := Finset.prod_congr rfl fun i _ => hfactor i
    _ = _ := by
      rw [Finset.prod_mul_distrib, ribbonComparisonSign, Units.coe_prod, Int.cast_prod]
      simp only [Int.cast_negOnePow]

end Categorification.Stendhal
