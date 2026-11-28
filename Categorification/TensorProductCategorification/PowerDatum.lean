/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.QuantumGroup.UDotBlock
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The data of `g^{⊕n}`

Losev–Webster (arXiv:1303.1336v3, §3.2, axiom TPC2) ask for a categorical action of `g^{⊕n}` on
the associated graded category of a tensor product categorification. This file records the
Cartan datum, weight datum and KLR polynomials of `g^{⊕n}`: the colour set is `Fin n × I`,
colours in different copies are orthogonal, and their KLR polynomials are `1` (the strands of
different copies cross freely).

## Main definitions

* `CartanDatum.power C n`: the Cartan datum of `g^{⊕n}` on `Fin n × I`.
* `UDot.WeightDatum.power RD n`: its weight datum on `Fin n → X`, `Fin n → Y`.
* `powerQ Q n`: its KLR polynomials.
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup

variable {I : Type*}

/-- The Cartan datum of `g^{⊕n}`: `(j, i) · (j', i') = i · i'` if `j = j'` and `0` otherwise. -/
def _root_.Categorification.QuantumGroup.CartanDatum.power (C : CartanDatum I) (n : ℕ) :
    CartanDatum (Fin n × I) where
  dot a b := if a.1 = b.1 then C.dot a.2 b.2 else 0
  symm a b := by
    by_cases h : a.1 = b.1
    · rw [ite_eq_left h, ite_eq_left h.symm, C.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  dot_self_pos a := by rw [ite_eq_left rfl]; exact C.dot_self_pos a.2
  dot_self_even a := by rw [ite_eq_left rfl]; exact C.dot_self_even a.2
  dot_nonpos a b hab := by
    by_cases h : a.1 = b.1
    · rw [ite_eq_left h]
      refine C.dot_nonpos a.2 b.2 fun h2 => hab (Prod.ext h h2)
    · rw [ite_eq_right h]
  dvd_two_mul a b := by
    by_cases h : a.1 = b.1
    · rw [ite_eq_left rfl, ite_eq_left h]; exact C.dvd_two_mul a.2 b.2
    · rw [ite_eq_left rfl, ite_eq_right h, mul_zero]; exact dvd_zero _

@[simp] theorem _root_.Categorification.QuantumGroup.CartanDatum.power_dot (C : CartanDatum I)
    (n : ℕ) (a b : Fin n × I) :
    (C.power n).dot a b = if a.1 = b.1 then C.dot a.2 b.2 else 0 := rfl

variable {C : CartanDatum I} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The weight datum of `g^{⊕n}`: weights and coweights are `n`-tuples, paired factorwise, and the
simple root `(j, i)` is `i_X` in the `j`-th factor. -/
def _root_.Categorification.QuantumGroup.UDot.WeightDatum.power (RD : UDot.WeightDatum C X Y)
    (n : ℕ) :
    UDot.WeightDatum (C.power n) (Fin n → X) (Fin n → Y) where
  pair :=
    { toFun := fun y =>
        { toFun := fun x => ∑ j, RD.pair (y j) (x j)
          map_zero' := by simp
          map_add' := fun x x' => by simp [Finset.sum_add_distrib] }
      map_zero' := by ext; simp
      map_add' := fun y y' => by ext; simp [Finset.sum_add_distrib] }
  iX a := Pi.single a.1 (RD.iX a.2)
  iY a := Pi.single a.1 (RD.iY a.2)
  pair_iY_iX a b := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, CartanDatum.power_dot, ite_eq_left]
    by_cases h : a.1 = b.1
    · rw [ite_eq_left h, ← RD.pair_iY_iX, Finset.sum_eq_single a.1]
      · rw [Pi.single_eq_same, h, Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, map_zero, AddMonoidHom.zero_apply]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right h, mul_zero, Int.zero_ediv, Finset.sum_eq_zero]
      intro j _
      by_cases hj : j = a.1
      · subst hj
        rw [Pi.single_eq_same, Pi.single_eq_of_ne h, map_zero]
      · rw [Pi.single_eq_of_ne hj, map_zero, AddMonoidHom.zero_apply]

@[simp] theorem _root_.Categorification.QuantumGroup.UDot.WeightDatum.power_iX
    (RD : UDot.WeightDatum C X Y) (n : ℕ) (a : Fin n × I) :
    (RD.power n).iX a = Pi.single a.1 (RD.iX a.2) := rfl

/-- The KLR polynomials of `g^{⊕n}`: `Q_{(j,i),(j,i')} = Q_{i,i'}`, and `1` across copies. -/
noncomputable def powerQ {k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
    (n : ℕ) :
    Fin n × I → Fin n × I → MvPolynomial (Fin 2) k :=
  fun a b => if a.1 = b.1 then Q a.2 b.2 else 1

end Categorification.TensorProductCategorification
