/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CyclotomicRationalK0
import Categorification.TensorProductCategorification.ClassicalFormWords
import Categorification.WeightedKLR.RedStrands.SingleRedEulerAdjunction

/-!
# Injectivity of the cyclotomic comparison map at `q = 1`

Let `R^Λ` be the cyclotomic KLR algebras of a dominant weight `Λ`, with linearly independent
simple roots. The map `cycToActionQ : ℚ ⊗_{q = 1} K₀(R^Λ) → ℚ ⊗ ⨁_μ G₀(A_μ)` of
`CyclotomicRationalK0` is injective (`cycToActionQ_injective`). This is the injectivity half of
the identification of the Grothendieck group of the cyclotomic categorification with `V(Λ)`
(Losev–Webster, arXiv:1303.1336v3, §3.2, (TPC2); Webster, arXiv:1309.3796v3, Cor. 5.27).

## Proof

Identify `ℚ ⊗_{q = 1} K₀(R^Λ)` with `V₁(Λ)` by Kang–Kashiwara at `q = 1`
(`projectiveClassicalEquiv`, arXiv:1102.4677v4, Theorem 6.2), and let `( , )` be the classical
contravariant form of `V₁(Λ)` (`LieLean.QuantumGroup.classicalForm`, the form of Lusztig,
*Introduction to quantum groups*, 19.1.2, at `v = 1`).

* The **vacuum functional** `f` on `⨁_μ G₀(A_μ)` counts the composition factors of the
  component of the weight of the empty block, where `A_μ` is modules over `R^Λ(∅) ≅ k`. Then
  `f ∘ cycToActionQ = (u_Λ, -)` (`vacuumFunctional_cycToActionQ`): both vanish off the empty block
  (by weights), and the empty block is spanned by the class of `R^Λ(∅)` (`scalarK0Equiv`).
* If `cycToActionQ y = 0`, then since normalized restriction acts as `F_i` on the action and as
  `E_i` on `V₁(Λ)`, contravariance gives `(F_w u_Λ, y) = (u_Λ, E_{w'} y) = f(F_{w'} 0) = 0` for
  every word `w`, so `y = 0` (`eq_zero_of_forall_classicalForm_wordVec`).
-/

noncomputable section

universe u₁

namespace Categorification.TensorProductCategorification

open CategoryTheory CategoryTheory.Limits Categorification.Graded KLR KLR.CycKLR
  KLR.CyclotomicAction KLR.KLRAlgebra QuantumGroup QuantumGroup.UDot LieLean.QuantumGroup
  Stendhal.ClassicalTensor
open scoped Classical TensorProduct

local notation "LP" => LaurentPolynomial ℤ
local notation "𝕍" => (RatFunc.X : RatFunc ℚ)

attribute [local instance] Stendhal.ClassicalTensor.evalOneAlgebra

/-- `1 ⊗ (p • x) = p(1) • (1 ⊗ x)` in `ℚ ⊗_{q = 1} M`. -/
theorem one_tmul_smul_evalOne {M : Type*} [AddCommGroup M] [Module LP M] (p : LP) (x : M) :
    (1 : ℚ) ⊗ₜ[LP] (p • x) =
      ((TensorProductCategorification.evalOne p : ℤ) : ℚ) • ((1 : ℚ) ⊗ₜ[LP] x) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul]
  congr 1
  rw [Algebra.smul_def, mul_one]
  exact classicalEvalOne_eq_cast p

section Cyclotomic

variable {J k : Type} [DecidableEq J] [Finite J] [Field k] {Q : J → J → MvPolynomial (Fin 2) k}
  {C : CartanDatum J} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : WeightDatum C X Y) (Λ : X) [Fact (LinearIndependent ℤ RD.iX)] (Λ₀ : J → ℕ)
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hΛ : ∀ i, (((Polynomial.X : Polynomial k) ^ Λ₀ i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  [∀ ν : Multiset J, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)]

local notation "aΛ" => (fun j => (Polynomial.X : Polynomial k) ^ Λ₀ j)
local notation "Act" => cyclotomicFiniteAction RD Λ hQ hlead
  (fun _ => Polynomial.monic_X_pow _) hΛ hdeg
local notation "μ₀" => blockWeight RD Λ (0 : Multiset J)

omit [DecidableEq J] [Finite J] [Fact (LinearIndependent ℤ RD.iX)]
  [∀ ν : Multiset J, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)] in
theorem dfinsupp_evalAddMonoidHom_apply {ι : Type*} {β : ι → Type*} [∀ i, AddZeroClass (β i)]
    (i : ι) (f : Π₀ i, β i) : DFinsupp.evalAddMonoidHom i f = f i := rfl

/-- The number of composition factors, on `G₀` of the empty block. -/
def vacuumLength : AbelianK0 (FGModuleCat (CycKLR k Q aΛ 0)) →+ ℤ :=
  (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ).comp (fgK0Factors _)

omit [Finite J] [∀ ν : Multiset J, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)] in
/-- `R^Λ(∅) ≅ k` is a simple module over itself. -/
theorem isSimpleModule_cycKLR_zero :
    IsSimpleModule (CycKLR k Q aΛ 0) (CycKLR k Q aΛ 0) := by
  let e := cyclotomicZeroEquiv Q aΛ
  have : Nontrivial (CycKLR k Q aΛ 0) := e.toRingEquiv.symm.injective.nontrivial
  refine isSimpleModule_self_iff_isUnit.2 ⟨this, fun x hx => ?_⟩
  have hx' : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  simpa using (IsUnit.mk0 _ hx').map e.symm.toRingEquiv.toMonoidHom

omit [Finite J] in
/-- The regular module of the empty block has one composition factor. -/
theorem vacuumLength_regular :
    vacuumLength Λ₀ (AbelianK0.of (fgOf (CycKLR k Q aΛ 0) (CycKLR k Q aΛ 0))) = 1 := by
  have := isSimpleModule_cycKLR_zero (k := k) (Q := Q) Λ₀
  have : IsSimpleModule (CycKLR k Q aΛ 0)
      (fgOf (CycKLR k Q aΛ 0) (CycKLR k Q aΛ 0)).obj := this
  rw [vacuumLength, AddMonoidHom.comp_apply, fgK0Factors_of, fgFactors_of_isSimpleModule]
  simp

/-- **The vacuum functional** on `⨁_μ G₀(A_μ)`: the number of composition factors of the
component of the weight of the empty block. -/
def vacuumFunctional : actionK0 (Act) →+ ℤ :=
  letI := ((Act).isAbelian μ₀).abelian
  (vacuumLength Λ₀).comp (((AbelianK0.mapEquivOfEquivalence
      (blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg μ₀ ⟨0, rfl⟩)).toAddMonoidHom).comp
    (DFinsupp.evalAddMonoidHom μ₀))

omit [Finite J] in
theorem vacuumFunctional_blockClass_zero (w : AbelianK0 (FGModuleCat (CycKLR k Q aΛ 0))) :
    vacuumFunctional RD Λ Λ₀ hQ hlead hΛ hdeg
        (blockClass RD Λ Λ₀ hQ hlead hΛ hdeg μ₀ ⟨0, rfl⟩ w) = vacuumLength Λ₀ w := by
  let _ := ((Act).isAbelian μ₀).abelian
  simp only [vacuumFunctional, blockClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  erw [dfinsupp_evalAddMonoidHom_apply, DirectSum.of_eq_same, AddEquiv.apply_symm_apply]

omit [Finite J] in
theorem vacuumFunctional_blockClass_of_ne {ν : Multiset J} (hν : ν ≠ 0)
    (w : AbelianK0 (FGModuleCat (CycKLR k Q aΛ ν))) :
    vacuumFunctional RD Λ Λ₀ hQ hlead hΛ hdeg
        (blockClass RD Λ Λ₀ hQ hlead hΛ hdeg (blockWeight RD Λ ν) ⟨ν, rfl⟩ w) = 0 := by
  have hne : blockWeight RD Λ ν ≠ μ₀ := fun h => hν (congrArg Subtype.val
    (Subsingleton.elim (⟨ν, h⟩ : WeightBlocks RD Λ μ₀) ⟨0, rfl⟩))
  simp only [vacuumFunctional, blockClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  erw [dfinsupp_evalAddMonoidHom_apply, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]

/-- The vacuum functional at `q = 1`, on `ℚ ⊗ ⨁_μ G₀(A_μ)`. -/
def vacuumFunctionalQ : ℚ ⊗[ℤ] actionK0 (Act) →ₗ[ℚ] ℚ :=
  LinearMap.liftBaseChange ℚ
    ((Int.castAddHom ℚ).comp (vacuumFunctional RD Λ Λ₀ hQ hlead hΛ hdeg)).toIntLinearMap

omit [Finite J] in
theorem vacuumFunctionalQ_tmul (a : ℚ) (z : actionK0 (Act)) :
    vacuumFunctionalQ RD Λ Λ₀ hQ hlead hΛ hdeg (a ⊗ₜ z) =
      a * (vacuumFunctional RD Λ Λ₀ hQ hlead hΛ hdeg z : ℚ) := by
  rw [vacuumFunctionalQ, LinearMap.liftBaseChange_tmul, smul_eq_mul]
  rfl

variable (hP : IsRouquierQ C Q) (hΛ' : ∀ i, (Λ₀ i : ℤ) = RD.pair (RD.iY i) Λ)
  (hR : (projectiveRootDatum RD).IsXRegular)

local notation "G" => hP.gradingDatum
local notation "wt" => dominantWeight Λ₀ RD Λ hΛ'
local notation "ψ" => projectiveClassicalEquiv hP Λ₀ RD Λ hΛ' hR
local notation "S" => classicalForm hR (dominantWeight Λ₀ RD Λ hΛ') ℚ

omit [Finite J] [Fact (LinearIndependent ℤ RD.iX)] in
/-- `Σ_{i ∈ ν} α_i` as a functional is the image of `Σ_{i ∈ ν} i_X`. -/
theorem rootSum_toFinsupp (ν : Multiset J) :
    (projectiveRootDatum RD).rootSum (Multiset.toFinsupp ν) = RD.pair.flip (ν.map RD.iX).sum := by
  classical
  induction ν using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      LusztigCartanDatum.RootDatum.rootSum_add,
      LusztigCartanDatum.RootDatum.rootSum_single, ih, Multiset.map_add, Multiset.map_singleton,
      Multiset.sum_add, Multiset.sum_singleton, map_add, one_smul]
    rfl

omit [Fact (LinearIndependent ℤ RD.iX)]
  [∀ ν : Multiset J, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)] in
/-- The class of a projective of the empty block goes to the highest weight vector. -/
theorem projectiveIntegralEquiv_vacuum :
    (projectiveIntegralEquiv hP Λ₀ RD Λ hΛ' hR
        (DirectSum.lof LP _ _ 0 (K0.of (GProj.regular (grade G Λ₀ 0))))).val =
      IrreducibleModule.hwv (projectiveRootDatum RD) 𝕍 (RD.pair.flip Λ) := by
  rw [projectiveIntegralEquiv_val, ← projectiveVacuum_eq]
  exact projectiveHighestWeightEquiv_vacuum Λ₀ RD Λ hΛ' hP hR

/-- **The vacuum functional is the coefficient of the highest weight vector**:
`f(cycToActionQ y) = (u_Λ, ψ y)`. -/
theorem vacuumFunctional_cycToActionQ (y : ℚ ⊗[LP] projectiveK0 G Λ₀) :
    vacuumFunctionalQ RD Λ Λ₀ hQ hlead hΛ hdeg (cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G y) =
      S (classicalHwv wt ℚ) (ψ y) := by
  have key : ∀ x : projectiveK0 G Λ₀,
      ((vacuumFunctional RD Λ Λ₀ hQ hlead hΛ hdeg (cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G x) :
        ℤ) : ℚ) = S (classicalHwv wt ℚ) (ψ ((1 : ℚ) ⊗ₜ x)) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' hx hx' => rw [map_add, map_add, Int.cast_add, hx, hx', TensorProduct.tmul_add,
        map_add, map_add]
    | of ν z =>
      rw [← DirectSum.lof_eq_of LP, cycToAction_lof]
      by_cases hν : ν = 0
      · subst hν
        have hz : z = (scalarK0Equiv (grade G Λ₀ 0) (cyclotomicZeroEquiv Q aΛ).symm z) •
            K0.of (GProj.regular (grade G Λ₀ 0)) := by
          rw [← scalarK0Equiv_symm_apply, LinearEquiv.symm_apply_apply]
        generalize scalarK0Equiv (grade G Λ₀ 0) (cyclotomicZeroEquiv Q aΛ).symm z = p at hz
        subst hz
        have hc : cycCartanMap G Λ₀ 0 (p • K0.of (GProj.regular (grade G Λ₀ 0))) =
            TensorProductCategorification.evalOne p •
              cycCartanMap G Λ₀ 0 (K0.of (GProj.regular (grade G Λ₀ 0))) :=
          map_smul_of_T_invariant _ (cycCartanMap_T_smul G Λ₀ 0) p _
        have hv : ψ ((1 : ℚ) ⊗ₜ DirectSum.lof LP _ _ 0
            (K0.of (GProj.regular (grade G Λ₀ 0)))) = classicalHwv wt ℚ := by
          rw [projectiveClassicalEquiv_tmul]
          exact congrArg _ (Subtype.ext (projectiveIntegralEquiv_vacuum RD Λ Λ₀ hP hΛ' hR))
        rw [vacuumFunctional_blockClass_zero, hc, map_zsmul, cycCartanMap_of, map_smul,
          one_tmul_smul_evalOne, map_smul, map_smul, hv, classicalForm_hwv]
        erw [vacuumLength_regular Λ₀]
        simp
      · rw [vacuumFunctional_blockClass_of_ne RD Λ Λ₀ hQ hlead hΛ hdeg hν, Int.cast_zero,
          projectiveClassicalEquiv_tmul]
        refine (classicalForm_tmul_eq_zero_of_ne hR wt (μ := 0) (μ' := Multiset.toFinsupp ν)
          (fun h => hν (Multiset.toFinsupp.injective (h.symm.trans (map_zero _).symm)))
          ?_ ?_ 1 1).symm
        · change _ ∈ LieLean.QuantumGroup.weightSpace _ _ _ ((RD.pair.flip Λ) - _)
          rw [LusztigCartanDatum.RootDatum.rootSum_zero, sub_zero]
          exact IrreducibleModule.hwv_mem_weightSpace
        · change _ ∈ LieLean.QuantumGroup.weightSpace _ _ _ ((RD.pair.flip Λ) - _)
          rw [rootSum_toFinsupp, ← map_sub]
          exact projectiveIntegralEquiv_lof_mem_weightSpace hP Λ₀ RD Λ hΛ' hR ν z
  induction y with
  | tmul a x =>
    rw [cycToActionQ_tmul, vacuumFunctionalQ_tmul,
      show a ⊗ₜ[LP] x = a • ((1 : ℚ) ⊗ₜ[LP] x) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, ← key,
      smul_eq_mul]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]

include hΛ' hR in
/-- **The cyclotomic comparison map is injective at `q = 1`** (Losev–Webster, arXiv:1303.1336v3,
§3.2, (TPC2) for the cyclotomic categorification of `V(Λ)`): if `cycToActionQ y = 0`, then
`(F_w u_Λ, ψ y) = 0` for every word `w`, by contravariance of the classical form and the vacuum
functional, so `ψ y = 0`. The hypotheses `hΛ'` and `hR` are those of Kang–Kashiwara's
integral isomorphism. -/
theorem cycToActionQ_injective :
    Function.Injective (cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G) := by
  have key : ∀ (w : List J) (y : ℚ ⊗[LP] projectiveK0 G Λ₀),
      cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G y = 0 →
        S ((1 : ℚ) ⊗ₜ hwWordVec wt w) (ψ y) = 0 := by
    intro w
    induction w with
    | nil =>
      intro y hy
      rw [hwWordVec_nil]
      change S (classicalHwv wt ℚ) (ψ y) = 0
      rw [← vacuumFunctional_cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg hP hΛ' hR, hy, map_zero]
    | cons j w ih =>
      intro y hy
      rw [hwWordVec_cons, ← classicalF_tmul, classicalForm_F_left hR wt algebraMap_T_one,
        ← hwClassicalE_eq_classicalE, ← projectiveClassicalEquiv_raise hP Λ₀ RD Λ hΛ' hR j y]
      exact ih _ (by rw [cycToActionQ_raise, hy, map_zero])
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  exact (LinearEquiv.map_eq_zero_iff _).1
    (eq_zero_of_forall_classicalForm_wordVec hR wt fun w => key w y hy)

end Cyclotomic

end Categorification.TensorProductCategorification
