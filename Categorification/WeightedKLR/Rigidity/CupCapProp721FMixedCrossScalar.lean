/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.DoubleCLBlackNegligibleQ
import Categorification.Diagrams.CLQ.CyclicCrossMixed

/-!
# The scalar relating the two mates of the mixed crossing on `𝔉_a 𝔉_b`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21. For colours `a ≠ b` the conjugate of the mixed crossing along the adjunctions
`𝔈 ⊣ 𝔉` of Theorem 4.31 and its conjugate along the adjunctions `𝔉 ⊣ 𝔈` (induction ⊣
restriction) differ by the ratio of the two rotations of the Cautis–Lauda crossing
(`CLQ.mixedRatio`, arXiv:1111.1431v3, Definition 1.1, the cyclicity relations for the crossing).
At the black scalars of the double diagrams (`blackScalarsQ`, the reflection of the
Cautis–Lauda scalars of the cover parameters) this ratio is `ext(a,b) · ext(b,a)⁻¹`, where
`ext(i,j) = extremalCoeff C Q i j` is the coefficient of `u^{d_ij}` in `Q_ij(u,v)` (Brundan,
arXiv:1501.00350v1, (1.3), `t_ij`).

## Main results

* `CupCap.mixedRatio_blackScalarsQ`:
  `mixedRatio (blackScalarsQ Λ C hQ) b a = ext(a,b) · ext(b,a)⁻¹` for `a ≠ b`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open QuantumGroup KLR KL3.Diagram

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ) (C : CartanDatum I)
  [DecidableEq I] {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsRouquierQ C Q)

/-- The black scalar `t_ij` of the double diagrams is the inverse of the extremal coefficient
`ext(j,i)` of `Q_ji`, for `i ≠ j`. -/
theorem blackScalarsQ_t_of_ne {i j : I} (hij : i ≠ j) :
    (((blackScalarsQ Λ C hQ).t i j : kˣ) : k) = (extremalCoeff C Q j i)⁻¹ := by
  rw [blackScalarsQ, CLQ.thetaScalars_t_of_ne _ hij]
  have hne : (Sum.inl j : I ⊕ Fin ℓ) ≠ Sum.inl i := fun h => hij (Sum.inl_injective h).symm
  rw [Units.val_inv_eq_inv_val]
  congr 1
  unfold coverBlackScalars CyclotomicAction.cyclotomicScalars kkScalars
  dsimp only
  rw [dite_eq_right hne, IsUnit.unit_spec, extremalCoeff, extremalCoeff,
    dij_inl (extendedCartanDatum_dot_inl Λ C)]
  rfl

/-- **The ratio of the two rotations of the mixed crossing at the black scalars** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.21): for `a ≠ b`,
`mixedRatio (blackScalarsQ Λ C hQ) b a = ext(a,b) · ext(b,a)⁻¹`. -/
theorem mixedRatio_blackScalarsQ {a b : I} (hab : a ≠ b) :
    CLQ.mixedRatio (blackScalarsQ Λ C hQ) b a =
      extremalCoeff C Q a b * (extremalCoeff C Q b a)⁻¹ := by
  rw [CLQ.mixedRatio, Units.val_inv_eq_inv_val, blackScalarsQ_t_of_ne Λ C hQ hab,
    blackScalarsQ_t_of_ne Λ C hQ (Ne.symm hab), inv_inv, mul_comm]

end Categorification.Stendhal.CupCap
