/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Rouquier.Polynomial
import Categorification.TensorProductCategorification.PowerDatum

/-!
# The KLR polynomials of `g^{⊕n}` are Rouquier polynomials

Webster, arXiv:1309.3796v3, Corollary 5.27. The graded dimension formula of Hu–Shi
(arXiv:2108.05508v5, Theorem 1.1, `CycKLR.finrank_corner_permutationFormula`) applies to
cyclotomic KLR algebras whose parameters are Rouquier's homogeneous polynomials
(`KLR.IsRouquierQ`). For `g^{⊕n}` the parameters `powerQ Q n` are those of `g` within a copy
and `1` across copies; since colours of different copies are orthogonal, `1` is homogeneous of
the required degree `0` with unit constant coefficient. Hence `powerQ Q n` is a Rouquier
polynomial family for `C.power n` when `Q` is one for `C` (`isRouquierQ_powerQ`).

This is the input for comparing the dimensions of the copy-sorted corner of the cyclotomic KLR
algebra of `g^{⊕n}` with those of the tensor products of the cyclotomic KLR algebras of the
copies.
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup KLR MvPolynomial

variable {I : Type*} {k : Type*} [CommRing k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}

/-- Distinct copies have `d_{ab} = 0` in the Cartan datum of `g^{⊕n}`. -/
theorem power_dij_of_ne (C : CartanDatum I) {a b : Fin n × I} (h : a.1 ≠ b.1) :
    (C.power n).dij a b = 0 := by
  simp [CartanDatum.dij, CartanDatum.power_dot, h]

/-- Within a copy `d_{ab}` of `g^{⊕n}` is that of `g`. -/
theorem power_dij_of_eq (C : CartanDatum I) {a b : Fin n × I} (h : a.1 = b.1) :
    (C.power n).dij a b = C.dij a.2 b.2 := by
  simp [CartanDatum.dij, CartanDatum.power_dot, h]

/-- **The KLR polynomials of `g^{⊕n}` are Rouquier polynomials** when those of `g` are. -/
theorem isRouquierQ_powerQ (hQ : IsRouquierQ C Q) : IsRouquierQ (C.power n) (powerQ Q n) where
  symm a b hab := by
    by_cases h : a.1 = b.1
    · rw [powerQ, ite_eq_left h, powerQ, ite_eq_left h.symm]
      exact hQ.symm _ _ fun h2 => hab (Prod.ext h h2)
    · rw [powerQ, ite_eq_right h, powerQ, ite_eq_right (Ne.symm h), map_one]
  homogeneous a b hab := by
    by_cases h : a.1 = b.1
    · rw [powerQ, ite_eq_left h]
      simp only [CartanDatum.power_dot, h, ite_true]
      exact hQ.homogeneous _ _ fun h2 => hab (Prod.ext h h2)
    · rw [powerQ, ite_eq_right h]
      simp only [CartanDatum.power_dot, h, ite_true, ite_false, mul_zero]
      exact isWeightedHomogeneous_one _ _
  unit_coeff a b hab := by
    by_cases h : a.1 = b.1
    · rw [powerQ, ite_eq_left h, power_dij_of_eq C h]
      exact hQ.unit_coeff _ _ fun h2 => hab (Prod.ext h h2)
    · rw [powerQ, ite_eq_right h, power_dij_of_ne C h, Finsupp.single_zero]
      simp

end Categorification.TensorProductCategorification
