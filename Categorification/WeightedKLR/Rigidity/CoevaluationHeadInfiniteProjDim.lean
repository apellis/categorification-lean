/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadResolutionLattice
import Categorification.WeightedKLR.RedStrands.SingleBlackLattice
import Categorification.WeightedKLR.RedStrands.AdjacentBraidingLattice
import Categorification.WeightedKLR.RedStrands.BlackModuleTowerFinite

/-!
# The coevaluation vector for a single block `Fᵢ^{(2)}` is not integral

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.1
(the coevaluation vector `c = [L_μ]` in `V_μ ⊗ V_{μ*}`) and §8.2, where Webster remarks that for
`sl₂` and the label `2` the module `L₂` has infinite projective dimension.

Suppose the coevaluation divided word of `μ` is the single block `Fᵢ^{(2)}`, as for `sl₂` and
`μ = 2ϖ` (`coevaluationDividedWord = [(i, 2)]`). Then `μ* = 2αᵢ - μ`, and for
`y = Fᵢ v_h^{μ*}`:

* `evaluationPairing_lower_mem_span`: the evaluation `ev_μ(y, -)` sends the integral lattice
  `V_ℤ(μ)` into `𝒜 · ev_μ(y, Fᵢ v_h^μ)`, since only the weight `μ - αᵢ` pairs with `y` and that
  component of `V_ℤ(μ)` is `𝒜 Fᵢ v_h^μ`;
* `evaluationPairing_lower_lower`: `v^{dᵢ(⟨i,μ*⟩-2)} ev_μ(y, Fᵢ v_h^μ) = -[2]ᵢ a`, where
  `ev_μ(v_h^{μ*}, v_l^μ) = a` is a unit multiple of a power of `v`;
* `coevaluationPairVector_not_mem_integralTensor`: contracting `c` with `y` gives a unit times
  `y` (the zigzag identity `contraction_coevaluationElement`), while contracting an element of
  `integralTensor` with `y` gives `[2]ᵢ` times a vector of `V_ℤ(μ*)`; the weight `μ* - αᵢ`
  component of `V_ℤ(μ*)` is `𝒜 y`, and `[2]ᵢ` is not a unit of `𝒜 = ℤ[v, v⁻¹]`. So `c` is
  not in `integralTensor`;
* `not_hasProjectiveDimensionLT_coevaluationHead_of_coevaluationDividedWord_eq_single`,
  `not_nonempty_resolution_coevaluationHead_of_coevaluationDividedWord_eq_single`: with
  `not_hasProjectiveDimensionLT_coevaluationHead`, `L_μ` has infinite projective dimension over
  `T^{μ,μ*}` and no finite graded projective resolution;
* `not_hasProjectiveDimensionLT_coevaluationHead_sl₂_two`: the case of `sl₂` and `μ = 2ϖ`,
  over any field and any Rouquier parameter.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight CategoryTheory
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance infiniteProjDimInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

section Lattice

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {Kf H : Type*} [Field Kf] [ConditionallyCompleteLinearOrder Kf] [IsStrictOrderedRing Kf]
  [AddCommGroup H] [Module Kf H] (P : Matrix.Realization C.toLusztig.cartanMatrix Kf H)
  [FiniteDimensional Kf H] (weight : P.integralWeights)
  (hweight : P.IsDominantIntegral (weight : Dual Kf H))
  (w : List I)
  (hw : (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsReduced w.reverse)
  (hlong : ∀ i, (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).wordProd w.reverse) i)
  {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))
  (i : I)
  (hd : coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix)
    weight w = [(i, 2)])

set_option hygiene false in
local notation "μs" => dualWeight P μ weight hweight hm w hw hlong
set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm w hw hlong))
set_option hygiene false in
local notation "ev" => evaluationPairing P hR μ weight hweight hm w hw hlong
set_option hygiene false in
local notation "yF" => F R (RatFunc.X : RatFunc ℚ) i •
  IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ) (dualWeight P μ weight hweight hm w hw hlong).1
set_option hygiene false in
local notation "xF" => F R (RatFunc.X : RatFunc ℚ) i •
  IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ) μ.1

omit [FiniteDimensional Kf H] in
include hd in
/-- For the coevaluation divided word `[(i, 2)]`, the dual weight is `μ* = 2αᵢ - μ`. -/
theorem dualWeight_val_of_coevaluationDividedWord_eq_single :
    (μs).1 = 2 • R.root i - μ.1 := by
  have hν : ((List.replicate 2 i : List I) : Multiset I).toFinsupp = Finsupp.single i 2 := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [dualWeight_val, lowestContent, ← expand_coevaluationDividedWord, hd]
  have hex : expandDiv [(i, 2)] = List.replicate 2 i := by simp [expandDiv]
  rw [hex, hν, R.rootSum_single]

include hR in
/-- **Weight orthogonality of `ev_μ`**: `ev_μ(y, x) = 0` for weight vectors whose weights do not
add up to zero. -/
theorem evaluationPairing_eq_zero_of_add_ne_zero {α β : Z →+ ℤ} {y : Vμs} {x : Vμ}
    (hy : y ∈ weightSpace R (RatFunc.X : RatFunc ℚ) Vμs α)
    (hx : x ∈ weightSpace R (RatFunc.X : RatFunc ℚ) Vμ β) (hαβ : α + β ≠ 0) :
    ev y x = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, (α + β) a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hαβ (AddMonoidHom.ext fun a => by simpa using hc a)
  have h := evaluationPairing_smul_left P hR μ weight hweight hm w hw hlong
    (QuantumGroup.K R (RatFunc.X : RatFunc ℚ) a) y x
  rw [antipode_K, hy a, hx (-a), map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, map_neg] at h
  by_contra hE
  have h' := mul_right_cancel₀ hE h
  apply ratFuncX_zpow_ne_one ha
  rw [AddMonoidHom.add_apply, zpow_add₀ RatFunc.X_ne_zero, h', ← zpow_add₀ RatFunc.X_ne_zero,
    neg_add_cancel, zpow_zero]

/-- `[2]_q! = q + q⁻¹` for `q = v^d`, the image of `T d + T (-d) ∈ 𝒜`. -/
theorem qFactorial_two_ratFuncX_pow (d : ℕ) :
    qFactorial ((RatFunc.X : RatFunc ℚ) ^ d) 2 =
      integralLaurentEval (LaurentPolynomial.T (d : ℤ) + LaurentPolynomial.T (-(d : ℤ))) := by
  rw [map_add, integralLaurentEval_T, integralLaurentEval_T]
  simp [qFactorial, qInt, Finset.sum_range_succ, zpow_neg, zpow_natCast]

/-- Evaluation of `𝒜 = ℤ[v, v⁻¹]` at `v = 1`. -/
private abbrev evalOne : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

private theorem evalOne_T (n : ℤ) : evalOne (LaurentPolynomial.T n) = 1 := by
  simp [evalOne, LaurentPolynomial.eval₂_T]

theorem qFactorial_two_ratFuncX_pow_ne_zero (d : ℕ) :
    qFactorial ((RatFunc.X : RatFunc ℚ) ^ d) 2 ≠ 0 := by
  rw [qFactorial_two_ratFuncX_pow]
  intro h
  have h' := congrArg evalOne (integralLaurentEval_injective (h.trans (map_zero _).symm))
  rw [map_add, evalOne_T, evalOne_T, map_zero] at h'
  omega

include hR hd in
/-- **`ev_μ(Fᵢ v_h^{μ*}, -)` on the integral lattice**: for `x ∈ V_ℤ(μ)`, the value
`ev_μ(Fᵢ v_h^{μ*}, x)` is an `𝒜`-multiple of `ev_μ(Fᵢ v_h^{μ*}, Fᵢ v_h^μ)`: only the weight
`μ - αᵢ` pairs with `Fᵢ v_h^{μ*}`, and that component of `V_ℤ(μ)` is `𝒜 Fᵢ v_h^μ`. -/
theorem evaluationPairing_lower_mem_span {x : Vμ} (hx : x ∈ hwIntegral μ) :
    ∃ r : LaurentPolynomial ℤ, ev yF x = integralLaurentEval r * ev yF xF := by
  have hy : yF ∈ weightSpace R (RatFunc.X : RatFunc ℚ) Vμs ((μs).1 - R.root i) :=
    F_smul_mem_weightSpace IrreducibleModule.hwv_mem_weightSpace i
  have hsum := dualWeight_val_of_coevaluationDividedWord_eq_single P weight hweight w hw hlong μ
    hm i hd
  have hx' := SingleBlack.hwIntegral_le_span_homogeneous μ hR hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem m hm' =>
    obtain ⟨ν, hν, hmI⟩ := hm'
    by_cases hνi : ν = Finsupp.single i 1
    · subst hνi
      have hl : m ∈ SingleBlack.firstLoweringLattice μ i :=
        ⟨hmI, by simpa only [wsp, R.rootSum_single, one_smul] using hν⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (SingleBlack.lattice_le_span μ i hR hl)
      exact ⟨r, by rw [hw_laurent_smul_eq, map_smul, smul_eq_mul]⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, zero_mul]
      refine evaluationPairing_eq_zero_of_add_ne_zero P weight hweight w hw hlong hR μ hm hy hν ?_
      intro h0
      apply hνi
      apply LusztigCartanDatum.RootDatum.rootSum_injective hR
      rw [R.rootSum_single, one_smul, ← sub_eq_zero, ← neg_eq_zero, ← h0, hsum]
      abel
  | zero => exact ⟨0, by rw [map_zero, map_zero, zero_mul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨r₁, h₁⟩ := ha
    obtain ⟨r₂, h₂⟩ := hb
    exact ⟨r₁ + r₂, by rw [map_add, h₁, h₂, map_add, add_mul]⟩
  | smul a m _ hm' =>
    obtain ⟨r, hr⟩ := hm'
    exact ⟨a * r, by rw [hw_laurent_smul_eq, map_smul, smul_eq_mul, hr, map_mul, mul_assoc]⟩

include hd in
/-- **The value `ev_μ(Fᵢ v_h^{μ*}, Fᵢ v_h^μ)`**: for the coevaluation divided word `[(i, 2)]`,
`v_l^μ = Fᵢ^{(2)} v_h^μ`, so moving one `Fᵢ` across `ev_μ` gives
`v^{dᵢ(⟨i,μ*⟩-2)} ev_μ(Fᵢ v_h^{μ*}, Fᵢ v_h^μ) = -[2]ᵢ! a` with `a = ev_μ(v_h^{μ*}, v_l^μ)`. -/
theorem evaluationPairing_lower_lower :
    (RatFunc.X : RatFunc ℚ) ^ ((C.toLusztig.d i : ℤ) * ((μs).1 (R.coroot i) - 2)) * ev yF xF =
      -(qFactorial ((RatFunc.X : RatFunc ℚ) ^ C.toLusztig.d i) 2 *
        dualLowestScalar P hR μ weight hweight hm w hw hlong) := by
  have h := evaluationPairing_F_smul_right P hR μ weight hweight hm w hw hlong
    (IrreducibleModule.hwv_mem_weightSpace (Λ := (μs).1)) i xF
  have hq := qFactorial_two_ratFuncX_pow_ne_zero (C.toLusztig.d i)
  have hl : lowestVector P μ weight w =
      (qFactorial ((RatFunc.X : RatFunc ℚ) ^ C.toLusztig.d i) 2)⁻¹ •
        (F R (RatFunc.X : RatFunc ℚ) i • xF) := by
    rw [lowestVector, hd]
    change qDivPow _ 2 (F R _ i) • IrreducibleModule.hwv R _ μ.1 = _
    rw [qDivPow, smul_assoc, pow_two, mul_smul]
  have hFF : F R (RatFunc.X : RatFunc ℚ) i • xF =
      qFactorial ((RatFunc.X : RatFunc ℚ) ^ C.toLusztig.d i) 2 • lowestVector P μ weight w := by
    rw [hl, smul_inv_smul₀ hq]
  rw [hFF, map_smul, smul_eq_mul, evaluationPairing_hwv_lowest] at h
  linear_combination h

include hd in
/-- **The coevaluation vector is not integral** (Webster, arXiv:1309.3796v3, §7.1, for `sl₂` and
`μ = 2ϖ`): if the coevaluation divided word of `μ` is the single block `[(i, 2)]`, then
`c = coevaluationPairVector` is not in the integral lattice `integralTensor`. Contracting `c`
with `y = Fᵢ v_h^{μ*}` gives a unit multiple of `y`, while contracting an element of
`integralTensor` gives `[2]ᵢ` times a vector of `V_ℤ(μ*)` (`evaluationPairing_lower_mem_span`,
`evaluationPairing_lower_lower`), whose `μ* - αᵢ` component is `𝒜 y`; and `[2]ᵢ = vᵢ + vᵢ⁻¹`
is not a unit of `𝒜`. -/
theorem coevaluationPairVector_not_mem_integralTensor
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)] (wt : Fin 2 → Dom R)
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) :
    coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁ ∉
      integralTensor wt := by
  intro hc
  set e := ev yF xF with he_def
  have hy : yF ∈ weightSpace R (RatFunc.X : RatFunc ℚ) Vμs ((μs).1 - R.root i) :=
    F_smul_mem_weightSpace IrreducibleModule.hwv_mem_weightSpace i
  let Ψ : TensorSpace wt →ₗ[RatFunc ℚ] Vμs :=
    LinearMap.applyₗ yF ∘ₗ contraction P hR μ weight hweight hm w hw hlong ∘ₗ
      (TensorModule.mk Vμ Vμs).toLinearMap ∘ₗ
      TensorProduct.map (facCongr hwt₀).toLinearMap (facCongr hwt₁).toLinearMap ∘ₗ
      (tensorPair wt).toLinearMap
  -- Contracting the integral lattice with `y` lands in `e • V_ℤ(μ*)`.
  have hΨ : ∀ t ∈ integralTensor wt, ∃ z ∈ hwIntegral μs, Ψ t = e • z := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨z, hz, rfl⟩ := ht
      obtain ⟨r, hr⟩ := evaluationPairing_lower_mem_span P weight hweight w hw hlong hR μ hm i hd
        (facCongr_mem_hwIntegral hwt₀ (hz 0))
      refine ⟨r • facCongr hwt₁ (z 1),
        Submodule.smul_mem _ r (facCongr_mem_hwIntegral hwt₁ (hz 1)), ?_⟩
      simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, tensorPair_tprod,
        TensorProduct.map_tmul, contraction_tmul, LinearMap.applyₗ_apply_apply]
      rw [hr, hw_laurent_smul_eq, smul_smul, mul_comm]
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, smul_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, hza, ha⟩ := ha
      obtain ⟨zb, hzb, hb⟩ := hb
      exact ⟨za + zb, add_mem hza hzb, by rw [map_add, ha, hb, smul_add]⟩
    | smul a t _ ht =>
      obtain ⟨z, hz, ht⟩ := ht
      refine ⟨a • z, Submodule.smul_mem _ a hz, ?_⟩
      rw [tensor_laurent_smul, map_smul, ht, hw_laurent_smul_eq, smul_comm]
  -- Contracting the coevaluation element with `y` gives `y` (the zigzag identity).
  have hmap : ∀ T : Vμ ⊗[RatFunc ℚ] Vμs, TensorProduct.map (facCongr hwt₀).toLinearMap
      (facCongr hwt₁).toLinearMap (TensorProduct.map (facCongr hwt₀.symm).toLinearMap
        (facCongr hwt₁.symm).toLinearMap T) = T := by
    intro T
    induction T using TensorProduct.inductionOn with
    | tmul a b => simp [facCongr_facCongr_symm]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hc0 : Ψ ((tensorPair wt).symm (TensorProduct.map (facCongr hwt₀.symm).toLinearMap
      (facCongr hwt₁.symm).toLinearMap ((TensorModule.mk Vμ Vμs).symm
        (coevaluationElement P hR μ weight hweight hm w hw hlong)))) = yF := by
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hmap,
      contraction_coevaluationElement, LinearMap.applyₗ_apply_apply, LinearMap.id_apply]
  obtain ⟨z, hz, hcz⟩ := hΨ _ hc
  rw [coevaluationPairVector, map_smul, hc0] at hcz
  -- Compare the two: a unit is `[2]ᵢ` times an element of `𝒜`.
  have key : ∀ (n : ℤ) (z : Vμs), z ∈ hwIntegral μs →
      ((RatFunc.X : RatFunc ℚ) ^ n * dualLowestScalar P hR μ weight hweight hm w hw hlong) • yF =
        e • z → False := by
    intro n z hz hcz
    obtain ⟨k, hE⟩ : ∃ k : ℤ, (RatFunc.X : RatFunc ℚ) ^ k * e =
        -(qFactorial ((RatFunc.X : RatFunc ℚ) ^ C.toLusztig.d i) 2 *
          dualLowestScalar P hR μ weight hweight hm w hw hlong) :=
      ⟨_, evaluationPairing_lower_lower P weight hweight w hw hlong hR μ hm i hd⟩
    have ha := dualLowestScalar_ne_zero P hR μ weight hweight hm w hw hlong
    have hq := qFactorial_two_ratFuncX_pow_ne_zero (C.toLusztig.d i)
    have he0 : e ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_eq_neg] at hE
      exact mul_ne_zero hq ha hE
    have hy0 : yF ≠ 0 := by
      intro h
      apply he0
      rw [he_def, h, map_zero, LinearMap.zero_apply]
    have hzw : z ∈ weightSpace R (RatFunc.X : RatFunc ℚ) Vμs ((μs).1 - R.root i) := by
      have hz' : z = (e⁻¹ * ((RatFunc.X : RatFunc ℚ) ^ n *
          dualLowestScalar P hR μ weight hweight hm w hw hlong)) • yF := by
        rw [mul_smul, hcz, inv_smul_smul₀ he0]
      rw [hz']
      exact Submodule.smul_mem _ _ hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1
      (SingleBlack.lattice_le_span μs i hR ⟨hz, hzw⟩)
    rw [hw_laurent_smul_eq, smul_smul] at hcz
    have hu := smul_left_injective (RatFunc ℚ) hy0 hcz
    have hX : (RatFunc.X : RatFunc ℚ) ^ (k + n) =
        -(qFactorial ((RatFunc.X : RatFunc ℚ) ^ C.toLusztig.d i) 2 * integralLaurentEval s) := by
      apply mul_right_cancel₀ ha
      have hu' : (RatFunc.X : RatFunc ℚ) ^ n *
          dualLowestScalar P hR μ weight hweight hm w hw hlong = e * integralLaurentEval s := hu
      rw [zpow_add₀ RatFunc.X_ne_zero, mul_assoc, hu', ← mul_assoc, hE]
      ring
    rw [qFactorial_two_ratFuncX_pow, ← integralLaurentEval_T, ← map_mul, ← map_neg] at hX
    have h1 := congrArg evalOne (integralLaurentEval_injective hX)
    rw [evalOne_T, map_neg, map_mul, map_add, evalOne_T, evalOne_T] at h1
    omega
  exact key _ z hz hcz

end Lattice

section Head

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λ : I → ℕ)
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  (highest : X) (hΛ : ∀ i, (Λ i : ℤ) = RD.pair (RD.iY i) highest)
  (hRD : (projectiveRootDatum RD).IsXRegular)
  {Kf H : Type*} [Field Kf] [ConditionallyCompleteLinearOrder Kf] [IsStrictOrderedRing Kf]
  [AddCommGroup H] [Module Kf H] (P : Matrix.Realization C.toLusztig.cartanMatrix Kf H)
  [FiniteDimensional Kf H] (weight : P.integralWeights)
  (hweight : P.IsDominantIntegral (weight : Dual Kf H))
  (match_weight : ∀ i, (weight : Dual Kf H) (P.coroot i) =
    (RD.pair.flip highest ((projectiveRootDatum RD).coroot i) : Kf))
  (w : List I)
  (hw : (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsReduced w.reverse)
  (hlong : ∀ i, (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).wordProd w.reverse) i)
  (i : I)
  (hd : coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix)
    weight w = [(i, 2)])

set_option hygiene false in
local notation "dw₀" =>
  coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix) weight w
set_option hygiene false in
local notation "ν₀" => (expandDiv dw₀ : Multiset I)
set_option hygiene false in
local notation "Λ₀" => coevaluationLabels Λ RD highest ν₀
set_option hygiene false in
local notation "G₀" =>
  stendhalGradingDatum (Λ₀) hP.gradingDatum (fun i => C.dot i i / 2 : I → ℤ) (dotDegree C hP)
set_option hygiene false in
local notation "𝒜₀" => oppositeGrade (tensorProductGrade (G₀) ν₀)
set_option hygiene false in
local notation "L₀" => coevaluationHeadGFin hP Λ RD highest dw₀
set_option hygiene false in
local notation "Tᵒᵖ" => (TensorProductAlgebra k Q (Λ₀) ν₀)ᵐᵒᵖ

variable [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₀) r i : ℤ) = (wt r).1 (R.coroot i))
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

include hΛ hRD match_weight hR hwt hd in
/-- **`L_μ` has no finite graded projective resolution** when the coevaluation divided word of
`μ` is the single block `[(i, 2)]` (`sl₂`, `μ = 2ϖ`; Webster, arXiv:1309.3796v3, §8.2, remarks
that `L₂` has infinite projective dimension): the class of a finite resolution would make the
coevaluation vector integral (`coevaluationPairVector_mem_integralTensor_of_resolution`),
which it is not (`coevaluationPairVector_not_mem_integralTensor`). -/
theorem not_nonempty_resolution_coevaluationHead_of_coevaluationDividedWord_eq_single
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Ps : List (GProj (𝒜₀))) : IsEmpty (GFin.Resolution (L₀) (Ps.map GProj.toGFin)) :=
  ⟨fun r => coevaluationPairVector_not_mem_integralTensor P weight hweight w hw hlong hR μ hm i
    hd wt hwt₀ hwt₁ (coevaluationPairVector_mem_integralTensor_of_resolution hP Λ RD highest hΛ
      hRD P weight hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ r)⟩

include hΛ hRD match_weight hR hwt hd in
/-- **`L_μ` has infinite projective dimension** over `T^{μ,μ*}` when the coevaluation divided
word of `μ` is the single block `[(i, 2)]` (`sl₂`, `μ = 2ϖ`; Webster, arXiv:1309.3796v3, §8.2,
remarks that `L₂` has infinite projective dimension). -/
theorem not_hasProjectiveDimensionLT_coevaluationHead_of_coevaluationDividedWord_eq_single
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of (Tᵒᵖ) (L₀).carrier) n :=
  not_hasProjectiveDimensionLT_coevaluationHead hP Λ RD highest hΛ hRD P weight hweight
    match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁
    (coevaluationPairVector_not_mem_integralTensor P weight hweight w hw hlong hR μ hm i hd wt
      hwt₀ hwt₁) n

end Head

/-! ### `sl₂` with `μ = 2ϖ`

The Cartan datum of `sl₂` (`CartanDatum.ofGraph ⊥` on one vertex), the weight datum
`UDot.sl2RootDatum`, the label `2` and the reduced expression `[s]` of `w₀`; the coevaluation
divided word is `[((), 2)]`. -/

section SlTwo

private theorem slTwoRegular : (CycKLR.projectiveRootDatum UDot.sl2RootDatum).IsXRegular := by
  change LinearIndependent ℤ (CycKLR.projectiveRootDatum UDot.sl2RootDatum).root
  rw [linearIndependent_unique_iff]
  intro h
  have hh := congrArg (fun f : ℤ →+ ℤ => f 1) h
  change (1 : ℤ) * 2 = 0 at hh
  omega

private theorem slTwoDominant :
    ∀ i, ((2 : ℕ) : ℤ) = UDot.sl2RootDatum.pair (UDot.sl2RootDatum.iY i) 2 := by
  intro i
  change 2 = (1 : ℤ) * 2
  decide

private def slTwoMatrix : Matrix Unit Unit ℤ := fun _ _ => 2

private theorem slTwoFiniteCartan : slTwoMatrix.IsFiniteCartan where
  diag _ := rfl
  offDiag_nonpos i j hij := (hij (Subsingleton.elim i j)).elim
  zero_comm _ _ := Iff.rfl
  exists_posDef := by
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    have h : Matrix.diagonal (fun _ : Unit => (1 : ℤ)) * slTwoMatrix =
        Matrix.diagonal fun _ => 2 := by
      ext i j
      cases i; cases j
      simp [slTwoMatrix, Matrix.mul_apply]
    rw [h, Matrix.posDef_diagonal_iff]
    intro _
    norm_num

private abbrev slTwoP :
    Matrix.Realization (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.cartanMatrix
    ℝ (Matrix.Realization.StdSpace slTwoMatrix ℝ) := Matrix.Realization.std slTwoMatrix ℝ

private abbrev slTwoWeight : slTwoP.integralWeights :=
  ⟨slTwoP.root (), slTwoP.root_mem_integralWeights ()⟩

private theorem slTwoWeight_coroot :
    (slTwoWeight : Module.Dual ℝ _) (slTwoP.coroot ()) = 2 := by
  change (Matrix.Realization.std slTwoMatrix ℝ).root ()
    ((Matrix.Realization.std slTwoMatrix ℝ).coroot ()) = (2 : ℝ)
  rw [Matrix.Realization.root_coroot]
  rfl

private theorem slTwoWeightDominant : slTwoP.IsDominantIntegral slTwoWeight := by
  intro i
  cases i
  exact ⟨2, by rw [slTwoWeight_coroot]; rfl⟩

private instance : Finite (slTwoP.weylGroup
    (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix) :=
  (Matrix.Realization.std slTwoMatrix ℝ).finite_weylGroup slTwoFiniteCartan

private theorem slTwoReduced : (slTwoP.coxeterSystem
    (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix
    ).IsReduced ([()] : List Unit).reverse := by
  simp [CoxeterSystem.IsReduced, CoxeterSystem.length_simple]

private theorem slTwoLongest : ∀ i, (slTwoP.coxeterSystem
    (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix
    ).IsLeftDescent ((slTwoP.coxeterSystem
    (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix
    ).wordProd ([()] : List Unit).reverse) i := by
  intro i
  cases i
  simp [CoxeterSystem.IsLeftDescent]

private theorem slTwoMatchWeight : ∀ i, (slTwoWeight : Module.Dual ℝ _) (slTwoP.coroot i) =
    ((UDot.sl2RootDatum.pair.flip 2
      ((CycKLR.projectiveRootDatum UDot.sl2RootDatum).coroot i) : ℤ) : ℝ) := by
  intro i
  cases i
  rw [slTwoWeight_coroot]
  rfl

/-- The coevaluation divided word of `2ϖ` for `w₀ = s` is the single block `F^{(2)}`. -/
private theorem slTwoDividedWord : coevaluationDividedWord (slTwoP.cartanDatum
    (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix)
    slTwoWeight [()] = [((), 2)] := by
  have h : (slTwoP.cartanDatum (CartanDatum.ofGraph
      (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix).coroot () slTwoWeight =
      2 := by
    have h' := slTwoP.coroot_cartanDatum_cast
      (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix ()
      slTwoWeight
    rw [slTwoWeight_coroot] at h'
    exact_mod_cast h'
  simp [coevaluationDividedWord, h]

set_option hygiene false in
local notation "Λ₂" => CycKLR.coevaluationLabels (fun _ => 2) UDot.sl2RootDatum 2
  (KLRAlgebra.expandDiv [((), 2)] : Multiset Unit)

private abbrev slTwoDw : List (Unit × ℕ) := coevaluationDividedWord (slTwoP.cartanDatum
    (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)).toLusztig.isGeneralizedCartan_cartanMatrix)
    slTwoWeight [()]

private theorem slTwoDw_eq : slTwoDw = [((), 2)] := slTwoDividedWord

set_option hygiene false in
local notation "Λ₀" => CycKLR.coevaluationLabels (fun _ => 2) UDot.sl2RootDatum 2
  (KLRAlgebra.expandDiv slTwoDw : Multiset Unit)

/-- For the coevaluation word of label two, the cut trace is the unique kernel of a
simple quotient of the wrapped divided projective (Webster, arXiv:1309.3796v3, Lemma 7.3). -/
theorem coevaluationTrace_eq_iff_isSimpleModule_sl₂_two {k : Type} [Field k]
    {Q : Unit → Unit → MvPolynomial (Fin 2) k}
    (hP : IsRouquierQ (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)) Q) :
    ∀ N : Submodule (TensorProductAlgebra k Q (Λ₂) (KLRAlgebra.expandDiv [((), 2)]))ᵐᵒᵖ
        (rIdeal (TwoRedErase.wrapIdem Q (Λ₂) _ (CycKLR.dividedIdem (Q := Q) (fun _ => 2) [((), 2)]))),
      N = coevaluationTrace (TwoRedErase.cutIdem Q (Λ₂) _) ↔
        IsSimpleModule (TensorProductAlgebra k Q (Λ₂) (KLRAlgebra.expandDiv [((), 2)]))ᵐᵒᵖ
          (_ ⧸ N) := by
  rw [← slTwoDw_eq]
  intro N
  exact CycKLR.coevaluationTrace_eq_iff_isSimpleModule hP (fun _ => 2) UDot.sl2RootDatum 2
    slTwoDominant slTwoRegular slTwoP slTwoWeight slTwoWeightDominant slTwoMatchWeight
    [()] slTwoReduced slTwoLongest N

private abbrev slTwoR := CycKLR.projectiveRootDatum UDot.sl2RootDatum

/-- The red weights `(2ϖ, 2ϖ)` read off the labels (the coroot of `sl₂` is `1`). -/
private abbrev slTwoWt : Fin 2 → Dom slTwoR := fun r =>
  ⟨((Λ₀ r () : ℕ) : ℤ) • AddMonoidHom.id ℤ, fun i => by
    cases i
    change (0 : ℤ) ≤ ((Λ₀ r () : ℕ) : ℤ) * (1 : ℤ)
    positivity⟩

private theorem slTwoHwt : ∀ r i, ((Λ₀ r i : ℕ) : ℤ) = (slTwoWt r).1 (slTwoR.coroot i) := by
  intro r i
  cases i
  change ((Λ₀ r () : ℕ) : ℤ) = ((Λ₀ r () : ℕ) : ℤ) * (1 : ℤ)
  ring

private theorem slTwoHm : ∀ j, (slTwoWeight : Module.Dual ℝ _) (slTwoP.coroot j) =
    (((slTwoWt 0).1 (slTwoR.coroot j) : ℤ) : ℝ) := by
  intro j
  cases j
  rw [slTwoWeight_coroot]
  change (2 : ℝ) = ((((Λ₀ 0 () : ℕ) : ℤ) * (1 : ℤ) : ℤ) : ℝ)
  simp [CycKLR.coevaluationLabels]

private theorem slTwoHwt₁ : slTwoWt 1 = QuantumDual.dualWeight slTwoP (slTwoWt 0) slTwoWeight
    slTwoWeightDominant slTwoHm [()] slTwoReduced slTwoLongest := by
  apply Subtype.ext
  rw [dualWeight_val_of_coevaluationDividedWord_eq_single slTwoP slTwoWeight slTwoWeightDominant
    [()] slTwoReduced slTwoLongest (slTwoWt 0) slTwoHm () slTwoDividedWord]
  apply AddMonoidHom.ext_int
  change ((Λ₀ 1 () : ℕ) : ℤ) * 1 = 2 * (1 * 2) - ((Λ₀ 0 () : ℕ) : ℤ) * 1
  rw [slTwoDw_eq]
  simp [CycKLR.coevaluationLabels, CycKLR.dualRedLabel, UDot.sl2RootDatum, KLRAlgebra.expandDiv]

/-- **For `sl₂` and `μ = 2ϖ`, the module `L_μ` has infinite projective dimension** over
`T^{μ,μ*}` (Webster, arXiv:1309.3796v3, §8.2, remarks that `L₂` has infinite projective
dimension): for every `n`, `L_{2ϖ}` does not have projective dimension `< n`. Here
`T^{μ,μ*}` has the red labels `(2, 2)` and the black word `[(s, 2)]` of the coevaluation; the
instance argument, finiteness of `T^{μ,μ*}` over `k`, always holds
(`tensorProductAlgebra_op_finite`). -/
theorem not_hasProjectiveDimensionLT_coevaluationHead_sl₂_two {k : Type} [Field k]
    {Q : Unit → Unit → MvPolynomial (Fin 2) k}
    (hP : IsRouquierQ (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)) Q)
    [Module.Finite k
      (TensorProductAlgebra k Q (Λ₂) (KLRAlgebra.expandDiv [((), 2)] : Multiset Unit))ᵐᵒᵖ]
    (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of
      (TensorProductAlgebra k Q (Λ₂) (KLRAlgebra.expandDiv [((), 2)] : Multiset Unit))ᵐᵒᵖ
      (coevaluationHeadGFin hP (fun _ => 2) UDot.sl2RootDatum 2 [((), 2)]).carrier) n := by
  have hfin : ∀ (d : List (Unit × ℕ)) (ν : Multiset Unit), Module.Finite k
      (TensorProductAlgebra k Q (CycKLR.coevaluationLabels (fun _ => 2) UDot.sl2RootDatum 2
        (KLRAlgebra.expandDiv d : Multiset Unit)) ν)ᵐᵒᵖ :=
    fun d ν => tensorProductAlgebra_op_finite _ hP ν
  have h := not_hasProjectiveDimensionLT_coevaluationHead_of_coevaluationDividedWord_eq_single hP
    (fun _ => 2) UDot.sl2RootDatum 2 slTwoDominant slTwoRegular slTwoP slTwoWeight
    slTwoWeightDominant slTwoMatchWeight [()] slTwoReduced slTwoLongest () slTwoDividedWord
    slTwoRegular slTwoWt slTwoHwt (slTwoWt 0) slTwoHm rfl slTwoHwt₁ n
  rw [slTwoDividedWord] at h
  exact h

end SlTwo

end Categorification.Stendhal.CupCap
