/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CyclotomicWeightK0
import Categorification.TensorProductCategorification.GradedClassicalK0

/-!
# The cyclotomic comparison map at `q = 1`

The map `cycToAction : K₀(R^Λ) → ⨁_μ G₀(A_μ)` (`CyclotomicWeightK0`) from the graded projective
Grothendieck group of the cyclotomic KLR algebras (Kang–Kashiwara, arXiv:1102.4677v4, §6) to the
Grothendieck group of the cyclotomic categorical action forgets the grading, so it is invariant
under the grading shift `q`. It therefore descends to the specialization at `q = 1`:

  `cycToActionQ : ℚ ⊗_{q = 1} K₀(R^Λ) → ℚ ⊗_ℤ ⨁_μ G₀(A_μ)`,

which intertwines graded induction with `E_i` and normalized graded restriction with `F_i`
(`cycToActionQ_lower`, `cycToActionQ_raise`). This is the map of Losev–Webster,
arXiv:1303.1336v3, §3.2 (TPC2), for the cyclotomic categorification of `V(Λ)`.

## Main definitions and results

* `cycToAction_smul`: `cycToAction (p • x) = p(1) • cycToAction x`.
* `cycToActionQ`, `cycToActionQ_tmul`, `cycToActionQ_lower`, `cycToActionQ_raise`.
-/

noncomputable section

universe u₁

namespace Categorification.TensorProductCategorification

open CategoryTheory CategoryTheory.Limits Categorification.Graded KLR KLR.CycKLR
  KLR.CyclotomicAction QuantumGroup QuantumGroup.UDot
open scoped Classical TensorProduct

local notation "LP" => LaurentPolynomial ℤ

attribute [local instance] Stendhal.ClassicalTensor.evalOneAlgebra

/-- **An additive map invariant under the grading shift factors through `q ↦ 1`**: if
`φ (q^n x) = φ x` for all `n`, then `φ (p • x) = p(1) • φ x`. -/
theorem map_smul_of_T_invariant {M N : Type*} [AddCommGroup M] [Module LP M] [AddCommGroup N]
    (φ : M →+ N) (hφ : ∀ (n : ℤ) (x : M), φ ((LaurentPolynomial.T n : LP) • x) = φ x)
    (p : LP) (x : M) : φ (p • x) = TensorProductCategorification.evalOne p • φ x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    have hC : (LaurentPolynomial.C a : LP) = a • (1 : LP) := by
      rw [zsmul_eq_mul, mul_one]; rfl
    rw [mul_smul, hC, smul_assoc, one_smul, map_zsmul, hφ, ← hC]
    simp [TensorProductCategorification.evalOne]

section Cyclotomic

variable {I k : Type} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : WeightDatum C X Y) (Λ : X) [Fact (LinearIndependent ℤ RD.iX)] (Λ₀ : I → ℕ)
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hΛ : ∀ i, (((Polynomial.X : Polynomial k) ^ Λ₀ i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  [∀ ν : Multiset I, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)]
  (G : GradingDatum Q)

local notation "Act" => cyclotomicFiniteAction RD Λ hQ hlead
  (fun _ => Polynomial.monic_X_pow _) hΛ hdeg

/-- `cycToAction` forgets the grading shift. -/
theorem cycToAction_T_smul (n : ℤ) (x : projectiveK0 G Λ₀) :
    cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G ((LaurentPolynomial.T n : LP) • x) =
      cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G x := by
  induction x using DirectSum.induction_on with
  | zero => rw [smul_zero]
  | of ν z =>
    rw [← DirectSum.lof_eq_of LP, ← LinearMap.map_smul, cycToAction_lof, cycToAction_lof,
      cycCartanMap_T_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]

/-- `cycToAction (p • x) = p(1) • cycToAction x`. -/
theorem cycToAction_smul (p : LP) (x : projectiveK0 G Λ₀) :
    cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G (p • x) =
      TensorProductCategorification.evalOne p • cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G x :=
  map_smul_of_T_invariant _ (cycToAction_T_smul RD Λ Λ₀ hQ hlead hΛ hdeg G) p x

/-- **The cyclotomic comparison map at `q = 1`**: `a ⊗ x ↦ a ⊗ cycToAction x`. -/
def cycToActionQ : ℚ ⊗[LP] projectiveK0 G Λ₀ →ₗ[ℚ] ℚ ⊗[ℤ] actionK0 (Act) :=
  LinearMap.liftBaseChange ℚ
    { toFun := fun x => (1 : ℚ) ⊗ₜ cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G x
      map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun p x => by
        rw [cycToAction_smul, RingHom.id_apply, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        congr 1
        change _ = algebraMap LP ℚ p * 1
        rw [mul_one]
        rw [zsmul_eq_mul, mul_one]
        exact (classicalEvalOne_eq_cast p).symm }

theorem cycToActionQ_tmul (a : ℚ) (x : projectiveK0 G Λ₀) :
    cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G (a ⊗ₜ x) =
      a ⊗ₜ cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G x := by
  rw [cycToActionQ, LinearMap.liftBaseChange_tmul]
  change a • ((1 : ℚ) ⊗ₜ[ℤ] _) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable (i : I)

/-- **Graded induction acts as `E_i` at `q = 1`.** -/
theorem cycToActionQ_lower (y : ℚ ⊗[LP] projectiveK0 G Λ₀) :
    cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G ((lower G Λ₀ i).baseChange ℚ y) =
      (actionK0E (Act) i).toIntLinearMap.baseChange ℚ
        (cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G y) := by
  induction y with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, cycToActionQ_tmul, cycToActionQ_tmul,
      LinearMap.baseChange_tmul, cycToAction_lower]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Normalized graded restriction acts as `F_i` at `q = 1`.** -/
theorem cycToActionQ_raise (y : ℚ ⊗[LP] projectiveK0 G Λ₀) :
    cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G ((raise G Λ₀ i hQ hlead C).baseChange ℚ y) =
      (actionK0F (Act) i).toIntLinearMap.baseChange ℚ
        (cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G y) := by
  induction y with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, cycToActionQ_tmul, cycToActionQ_tmul,
      LinearMap.baseChange_tmul, cycToAction_raise]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Cyclotomic

end Categorification.TensorProductCategorification
