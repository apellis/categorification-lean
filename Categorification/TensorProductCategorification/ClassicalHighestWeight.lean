/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.ClassicalTensorTarget
import Categorification.KLR.CyclotomicIntegralLattice

/-!
# The irreducible module `V(λ)` at `q = 1` and the cyclotomic `K₀`

For a dominant weight `λ`, the classical module `V₁(λ) = ℚ ⊗_𝒜 V_𝒜(λ)` is the specialization
at `q = 1` (`evalOne`) of Kashiwara's integral form `V_𝒜(λ) = U⁻_𝒜 u_λ` (`hwIntegral`), with
the specialized divided powers `Eᵢ^{(N)}`, `Fᵢ^{(N)}` (`hwClassicalE`, `hwClassicalF`).

* `baseChangeOneEquiv`: the base change at `q = 1` of a semilinear isomorphism of `𝒜`-modules
  along a ring automorphism `σ` of `𝒜` fixing `q ↦ 1`.
* `projectiveClassicalEquiv`: the base change at `q = 1` of the integral isomorphism of
  Kang–Kashiwara (arXiv:1102.4677v4, Theorem 6.2; Webster, arXiv:1309.3796v2, Proposition 3.21;
  `KLR.CycKLR.projectiveIntegralEquiv`), `ℚ ⊗_{q=1} K₀(R^Λ) ≅ V₁(λ)`, which sends induction to
  `Fᵢ` and restriction to `Eᵢ` (`projectiveClassicalEquiv_lower`,
  `projectiveClassicalEquiv_raise`).
-/

noncomputable section

namespace Categorification.Stendhal.ClassicalTensor

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open scoped TensorProduct

local notation "𝕍" => (RatFunc.X : RatFunc ℚ)
local notation "LP" => LaurentPolynomial ℤ
local instance : NeZero 𝕍 := ⟨RatFunc.X_ne_zero⟩

-- `ℚ` as an `𝒜`-algebra through `q ↦ 1`, as in `classicalTensor`.
attribute [local instance] evalOneAlgebra

theorem algebraMap_evalOne (c : LP) : algebraMap LP ℚ c = evalOne c := rfl

/-- `q ↦ 1` is invariant under `q ↦ q⁻¹`. -/
theorem evalOne_invert (c : LP) : evalOne (LaurentPolynomial.invert c) = evalOne c := by
  induction c using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | C_mul_T n a => simp [evalOne]

/-! ### Base change at `q = 1` of semilinear maps -/

section BaseChange

variable {M N : Type*} [AddCommGroup M] [Module LP M] [AddCommGroup N] [Module LP N]
  {σ : LP →+* LP}

/-- The base change at `q = 1` of a `σ`-semilinear map, for `σ` compatible with `q ↦ 1`. -/
def baseChangeOne (hσ : ∀ c, evalOne (σ c) = evalOne c) (f : M →ₛₗ[σ] N) :
    ℚ ⊗[LP] M →ₗ[ℚ] ℚ ⊗[LP] N :=
  LinearMap.liftBaseChange ℚ
    { toFun := fun x => (1 : ℚ) ⊗ₜ f x
      map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun c x => by
        rw [f.map_smulₛₗ, RingHom.id_apply, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def, algebraMap_evalOne, algebraMap_evalOne, hσ] }

theorem baseChangeOne_tmul (hσ : ∀ c, evalOne (σ c) = evalOne c) (f : M →ₛₗ[σ] N) (a : ℚ)
    (x : M) : baseChangeOne hσ f (a ⊗ₜ x) = a ⊗ₜ f x := by
  rw [baseChangeOne, LinearMap.liftBaseChange_tmul]
  change a • ((1 : ℚ) ⊗ₜ[LP] f x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {σ' : LP →+* LP} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- The base change at `q = 1` of a `σ`-semilinear isomorphism. -/
def baseChangeOneEquiv (hσ : ∀ c, evalOne (σ c) = evalOne c)
    (hσ' : ∀ c, evalOne (σ' c) = evalOne c) (e : M ≃ₛₗ[σ] N) :
    ℚ ⊗[LP] M ≃ₗ[ℚ] ℚ ⊗[LP] N :=
  LinearEquiv.ofLinearMap (baseChangeOne hσ e.toLinearMap) (baseChangeOne hσ' e.symm.toLinearMap)
    (by
      refine LinearMap.ext fun x => ?_
      induction x with
      | tmul a y => simp [baseChangeOne_tmul]
      | add x y hx hy => rw [map_add, map_add, hx, hy])
    (by
      refine LinearMap.ext fun x => ?_
      induction x with
      | tmul a y => simp [baseChangeOne_tmul]
      | add x y hx hy => rw [map_add, map_add, hx, hy])

theorem baseChangeOneEquiv_tmul (hσ : ∀ c, evalOne (σ c) = evalOne c)
    (hσ' : ∀ c, evalOne (σ' c) = evalOne c) (e : M ≃ₛₗ[σ] N) (a : ℚ) (x : M) :
    baseChangeOneEquiv hσ hσ' e (a ⊗ₜ x) = a ⊗ₜ e x :=
  baseChangeOne_tmul hσ e.toLinearMap a x

end BaseChange

/-! ### The classical module `V₁(λ)` -/

variable {I Y : Type*} [Finite I] [DecidableEq I] [AddCommGroup Y]
    {D : LusztigCartanDatum I} {R : D.RootDatum Y}

local notation "V" => fun Λ : Dom R => IrreducibleModule R 𝕍 (Subtype.val Λ)

/-- The classical module `V₁(λ) = ℚ ⊗_𝒜 V_𝒜(λ)`, specialized at `q = 1`. -/
abbrev hwClassical (Λ : Dom R) : Type _ := ℚ ⊗[LP] hwIntegral Λ

/-- `Eᵢ^{(N)}` on `V₁(λ)`. -/
def hwClassicalE (hR : R.IsXRegular) (Λ : Dom R) (i : I) (N : ℕ) :
    Module.End ℚ (hwClassical Λ) :=
  (latticeDivE Λ hR i N).baseChange ℚ

/-- `Fᵢ^{(N)}` on `V₁(λ)`. -/
def hwClassicalF (Λ : Dom R) (i : I) (N : ℕ) : Module.End ℚ (hwClassical Λ) :=
  (latticeDivF Λ i N).baseChange ℚ

/-- The highest weight vector `1 ⊗ u_λ` of `V₁(λ)`. -/
def hwClassicalHwv (Λ : Dom R) : hwClassical Λ :=
  (1 : ℚ) ⊗ₜ ⟨IrreducibleModule.hwv R 𝕍 Λ.1, hwv_mem_hwIntegral Λ⟩

/-- `Fᵢ^{(1)} = Fᵢ` on the lattice. -/
theorem latticeDivF_one_coe (Λ : Dom R) (i : I) (m : hwIntegral Λ) :
    ((latticeDivF Λ i 1 m : hwIntegral Λ) : V Λ) = F R 𝕍 i • (m : V Λ) := by
  rw [latticeDivF, latticeAction_apply]
  simp [qDivPow, qFactorial, qInt]

/-- `Eᵢ^{(1)} = Eᵢ` on the lattice. -/
theorem latticeDivE_one_coe (hR : R.IsXRegular) (Λ : Dom R) (i : I) (m : hwIntegral Λ) :
    ((latticeDivE Λ hR i 1 m : hwIntegral Λ) : V Λ) = E R 𝕍 i • (m : V Λ) := by
  rw [latticeDivE, latticeAction_apply]
  simp [qDivPow, qFactorial, qInt]

/-! ### The cyclotomic `K₀` at `q = 1` -/

section Projective

open KLR KLR.CycKLR

variable {k J : Type} [Field k] [DecidableEq J] [Finite J] {Q : J → J → MvPolynomial (Fin 2) k}
  {C : Categorification.QuantumGroup.CartanDatum J} (hP : IsRouquierQ C Q) (Λ₀ : J → ℕ)
  {X Y' : Type*} [AddCommGroup X] [AddCommGroup Y']
  (RD : Categorification.QuantumGroup.UDot.WeightDatum C X Y') (highest : X)
  (hΛ : ∀ i, (Λ₀ i : ℤ) = RD.pair (RD.iY i) highest)
  (hR : (projectiveRootDatum RD).IsXRegular)

local instance invertInvPair :
    RingHomInvPair (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom
      (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv (LaurentPolynomial.invert (R := ℤ)).toRingEquiv

/-- **Kang–Kashiwara at `q = 1`**: the base change along `q ↦ 1` of the integral isomorphism
`K₀(R^Λ) ≅ V_𝒜(λ)` (arXiv:1102.4677v4, Theorem 6.2; `projectiveIntegralEquiv`). The
hypothesis `hR` is inherited from that integral isomorphism. -/
def projectiveClassicalEquiv :
    ℚ ⊗[LP] projectiveK0 hP.gradingDatum Λ₀ ≃ₗ[ℚ]
      hwClassical (dominantWeight Λ₀ RD highest hΛ) :=
  baseChangeOneEquiv (σ := (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom)
    (σ' := (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom)
    (fun c => evalOne_invert c) (fun c => evalOne_invert c)
    (projectiveIntegralEquiv hP Λ₀ RD highest hΛ hR)

theorem projectiveClassicalEquiv_tmul (a : ℚ) (x : projectiveK0 hP.gradingDatum Λ₀) :
    projectiveClassicalEquiv hP Λ₀ RD highest hΛ hR (a ⊗ₜ x) =
      a ⊗ₜ projectiveIntegralEquiv hP Λ₀ RD highest hΛ hR x :=
  baseChangeOneEquiv_tmul _ _ _ a x

/-- Graded induction acts by `Fᵢ` at `q = 1` (Kang–Kashiwara, arXiv:1102.4677v4, Theorem 6.2). -/
theorem projectiveClassicalEquiv_lower (i : J) (x : ℚ ⊗[LP] projectiveK0 hP.gradingDatum Λ₀) :
    projectiveClassicalEquiv hP Λ₀ RD highest hΛ hR
        ((lower hP.gradingDatum Λ₀ i).baseChange ℚ x) =
      hwClassicalF (dominantWeight Λ₀ RD highest hΛ) i 1
        (projectiveClassicalEquiv hP Λ₀ RD highest hΛ hR x) := by
  induction x with
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, projectiveClassicalEquiv_tmul, projectiveClassicalEquiv_tmul,
      hwClassicalF, LinearMap.baseChange_tmul]
    congr 1
    exact Subtype.ext (by rw [latticeDivF_one_coe, projectiveIntegralEquiv_lower])
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Normalized graded restriction acts by `Eᵢ` at `q = 1` (Kang–Kashiwara, arXiv:1102.4677v4,
Theorem 6.2). -/
theorem projectiveClassicalEquiv_raise (i : J) (x : ℚ ⊗[LP] projectiveK0 hP.gradingDatum Λ₀) :
    projectiveClassicalEquiv hP Λ₀ RD highest hΛ hR
        ((raise hP.gradingDatum Λ₀ i hP.klrSymm hP.polyInY_leading C).baseChange ℚ x) =
      hwClassicalE hR (dominantWeight Λ₀ RD highest hΛ) i 1
        (projectiveClassicalEquiv hP Λ₀ RD highest hΛ hR x) := by
  induction x with
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, projectiveClassicalEquiv_tmul, projectiveClassicalEquiv_tmul,
      hwClassicalE, LinearMap.baseChange_tmul]
    congr 1
    exact Subtype.ext (by rw [latticeDivE_one_coe, projectiveIntegralEquiv_raise])
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Projective

end Categorification.Stendhal.ClassicalTensor
