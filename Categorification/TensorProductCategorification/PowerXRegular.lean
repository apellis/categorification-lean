/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicRationalAction
import LieLean.Algebra.QuantumGroup.Weight
import Categorification.TensorProductCategorification.PowerDatum

/-!
# `X`-regularity for `g^{⊕n}`

The integral comparison of Kang–Kashiwara (arXiv:1102.4677v4, Theorem 6.2;
`KLR.CycKLR.projectiveIntegralEquiv`) assumes that the root datum
`projectiveRootDatum RD` is `X`-regular: the simple roots `⟨-, i_X⟩ : Y → ℤ` are linearly
independent. This file shows that the hypothesis for `g` gives it for `g^{⊕n}`
(`isXRegular_projectiveRootDatum_power`), and that it implies linear independence of the
simple roots `i_X ∈ X` (`linearIndependent_iX_of_isXRegular`), the hypothesis of Webster's
tensor product categorification data (`websterTPCData`).
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup KLR.CycKLR

variable {I : Type*} {C : CartanDatum I} {X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (RD : UDot.WeightDatum C X Y)

/-- **`X`-regularity implies linearly independent simple roots in `X`**: a relation among the
`i_X` pairs to a relation among the functionals `⟨-, i_X⟩`. -/
theorem linearIndependent_iX_of_isXRegular (hR : (projectiveRootDatum RD).IsXRegular) :
    LinearIndependent ℤ RD.iX :=
  LinearIndependent.of_comp RD.pair.flip.toIntLinearMap hR

/-- **`X`-regularity passes to `g^{⊕n}`**: the simple root `(j, i)` of `g^{⊕n}` pairs with
`Pi.single j y` to `⟨y, i_X⟩` and with `Pi.single j' y` to `0` for `j' ≠ j`. -/
theorem isXRegular_projectiveRootDatum_power [Finite I] (hR : (projectiveRootDatum RD).IsXRegular)
    (n : ℕ) : (projectiveRootDatum (RD.power n)).IsXRegular := by
  classical
  have := Fintype.ofFinite I
  have hR' : LinearIndependent ℤ (projectiveRootDatum RD).root := hR
  show LinearIndependent ℤ (projectiveRootDatum (RD.power n)).root
  rw [Fintype.linearIndependent_iff] at hR' ⊢
  intro g hg a
  have key : ∀ (y : Y) (j : Fin n) (i : I),
      (projectiveRootDatum (RD.power n)).root (j, i) (Pi.single a.1 y) =
        if j = a.1 then (projectiveRootDatum RD).root i y else 0 := by
    intro y j i
    change (∑ x, RD.pair ((Pi.single a.1 y : Fin n → Y) x)
      ((Pi.single j (RD.iX i) : Fin n → X) x)) = _
    rw [Finset.sum_eq_single a.1 (fun x _ hx => by simp [hx]) (by simp)]
    by_cases h : j = a.1
    · subst h; simp [projectiveRootDatum]
    · simp [h, Ne.symm h]
  have hj : ∀ y : Y, ∑ i, g (a.1, i) • (projectiveRootDatum RD).root i y = 0 := by
    intro y
    have h := DFunLike.congr_fun hg (Pi.single a.1 y)
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, key,
      Fintype.sum_prod_type, smul_ite, smul_zero, AddMonoidHom.zero_apply] at h
    simpa [Finset.sum_ite_eq'] using h
  exact hR' (fun i => g (a.1, i)) (AddMonoidHom.ext fun y => by
    rw [AddMonoidHom.finsetSum_apply]
    exact hj y) a.2

end Categorification.TensorProductCategorification
