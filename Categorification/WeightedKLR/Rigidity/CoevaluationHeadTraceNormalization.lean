/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadTraceEuler
import Categorification.WeightedKLR.Rigidity.BlocksStandardCoevaluationVector

/-!
# The functional categorified by `RHom(L_μ, -)`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Definition 7.18 and Proposition 7.20 (trace half), at `λ = ∅`, with Propositions 7.5 and 7.13.

For a shift factor `σ`, the map induced on classes by `RHom(L_μ, -)` with shift factor `σ` is
`φ_σ(y) = \overline{σ B(y, c)}` (`CupCap.traceFunctional`, `CupCap.traceFunctional_class`),
where `c = [L_μ]` is the coevaluation vector (`CupCap.coevaluationPairVector`) and
`Φ = CupCap.wrapPairEquiv`.

* `QuantumDual.correctedForm_coevaluationElement_facCongr`: the transpose identity
  `⟨t, coev_μ(1)⟩ = \overline{a⁻¹ qtr_μ(t)}` for two factors with weights equal to `μ`, `μ*`.
* `CupCap.orderedForm_coevaluationPairVector_right`: `B(y, c) = a \overline{a}⁻¹
  \overline{qtr_μ (Φ y)}`, with `Θ(v_l^{μ*}) = a v_h^μ` (`QuantumDual.dualLowestScalar`).
* `CupCap.traceFunctional_coevaluationPairVector`: **`φ_σ = σ̄ (ā / a) · qtr_μ ∘ Φ`**.
* `QuantumDual.bar_dualLowestScalar_div`: `ā / a = v^{2 · 2⟨μ,ρ⟩}` (from Webster's value
  `a = (-1)^{2ρ^∨(μ)} v^{-2⟨μ,ρ⟩}`, `QuantumDual.dualLowestScalar_eq_webster`).
* `CupCap.traceFunctional_shiftFactor_eq`: for the shift factor `σ = (-1)^h v^{-s}` of
  `𝕋_∅ = RHom(L_μ, -)(-s)[h]` read from Definition 7.18 with the unshifted bimodule `L_μ`,
  `φ_σ = (-1)^h v^{s + 2·2⟨μ,ρ⟩} · qtr_μ ∘ Φ`; `traceFunctional_shiftFactor_ne`: this is not
  `qtr_μ ∘ Φ` once `s + 2·2⟨μ,ρ⟩ ≠ 0`, which holds for every nonempty coevaluation word
  (`coevaluationHeadShift_add_two_mul_wordRhoDegree_pos`).
* `CupCap.traceFunctional_traceShift`: with `σ_T = ā / a = v^{2·2⟨μ,ρ⟩}` (even homological
  shift), `φ_{σ_T} = qtr_μ ∘ Φ`.
* `CupCap.blocksStandardization_coevaluationHead_traceShift_word_eq_orderedFactorwise`:
  **Proposition 7.20, trace half on standard classes, with the trace shift `σ_T`**: the word
  character of `S^λ(X' ⊠ Y') ⊗ 𝕋_∅(L_μ)` is the form against `(id ⊗ qtr_μ ∘ Φ ⊗ id) z`, with no
  route input other than a finite graded projective resolution of `L_μ`.

Reconciliation with the printed shifts (Webster's convention `[M(s)] = q^s [M]`). By
Definition 7.4 the coevaluation bimodule at `λ = ∅` is `L_μ(2⟨μ,ρ⟩)[-2ρ^∨(μ)]`, whose class is
`a⁻¹ [L_μ] = coev_μ(1)`. The functor `RHom(L_μ, -)` itself induces `v^{2·2⟨μ,ρ⟩} · qtr_μ ∘ Φ`
(`traceFunctional_coevaluationPairVector` with `σ = 1`). Hence the printed
`RHom(K, -)(2⟨λ,ρ⟩)[-2ρ^∨(λ)] = RHom(L_μ, -)` categorifies `q^{4⟨μ,ρ⟩} qtr_μ`, not `qtr_μ`; the
shift that gives `qtr_μ` is `RHom(K, -)(-2⟨μ,ρ⟩)[2ρ^∨(μ)] = RHom(L_μ, -)(-4⟨μ,ρ⟩)[4ρ^∨(μ)]`,
the inverse of the shift of `K`, which on classes is `σ_T` here. Read with the unshifted bimodule
`L_μ` (as in `CoevaluationHeadTraceEuler`), the printed shift gives the factor
`(-1)^{2ρ^∨(μ)} v^{s + 4⟨μ,ρ⟩}`. The argument is ours.
-/

noncomputable section

namespace Categorification.Stendhal.QuantumDual

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open scoped TensorProduct

local notation "vQ" => (RatFunc.X : RatFunc ℚ)
local notation "𝕂" => RatFunc ℚ
local instance : NeZero vQ := ⟨RatFunc.X_ne_zero⟩

section Coevaluation

open _root_.Module

variable {I K H Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {Δ : LusztigCartanDatum I} {R : Δ.RootDatum Y}
    [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup H] [Module K H] (P : Matrix.Realization Δ.cartanMatrix K H)
variable [FiniteDimensional K H] (hR : R.IsXRegular) (μ : Dom R) (weight : P.integralWeights)
  (hdom : P.IsDominantIntegral (weight : Dual K H))
  (hm : ∀ j, (weight : Dual K H) (P.coroot j) = (μ.1 (R.coroot j) : K))
  (w : List I)
variable (hw : (P.coxeterSystem Δ.isGeneralizedCartan_cartanMatrix).IsReduced w.reverse)
  (hlong : ∀ i, (P.coxeterSystem Δ.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem Δ.isGeneralizedCartan_cartanMatrix).wordProd w.reverse) i)
variable [Finite (P.weylGroup Δ.isGeneralizedCartan_cartanMatrix)]

local notation "μs" => dualWeight P μ weight hdom hm w hw hlong
local notation "Vμ" => IrreducibleModule R vQ (Subtype.val μ)
local notation "Vμs" =>
  IrreducibleModule R vQ (Subtype.val (dualWeight P μ weight hdom hm w hw hlong))
local notation "aμ" => dualLowestScalar P hR μ weight hdom hm w hw hlong
local notation "C" =>
  LinearEquiv.symm (TensorModule.mk Vμ Vμs) (coevaluationElement P hR μ weight hdom hm w hw hlong)
local notation "qtr" => quantumTrace P hR μ weight hdom hm w hw hlong
local notation "mk" => TensorModule.mk Vμ Vμs
local notation "dμ" => Stendhal.coevaluationDividedWord
  (P.cartanDatum Δ.isGeneralizedCartan_cartanMatrix) weight w

/-- `correctedForm_coevaluationElement` (`⟨t, coev_μ(1)⟩ = \overline{a⁻¹ qtr_μ(t)}`) for two
factors whose weights are equal to `μ`, `μ*`. -/
theorem correctedForm_coevaluationElement_facCongr {Λ₁ Λ₂ : Dom R} (e₁ : Λ₁ = μ)
    (e₂ : Λ₂ = μs) (t : IrreducibleModule R vQ Λ₁.1 ⊗[𝕂] IrreducibleModule R vQ Λ₂.1) :
    TensorPairing.correctedForm hR Λ₁ Λ₂ t
        (TensorProduct.map (FirstWeight.facCongr e₁.symm).toLinearMap
          (FirstWeight.facCongr e₂.symm).toLinearMap C) =
      RatFunc.bar ((aμ)⁻¹ * qtr (mk (TensorProduct.map (FirstWeight.facCongr e₁).toLinearMap
        (FirstWeight.facCongr e₂).toLinearMap t))) := by
  subst Λ₁ Λ₂
  change TensorPairing.correctedForm hR _ _ t (TensorProduct.map LinearMap.id LinearMap.id C) =
    RatFunc.bar (_ * qtr (mk (TensorProduct.map LinearMap.id LinearMap.id t)))
  rw [TensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply]
  exact correctedForm_coevaluationElement P hR _ weight hdom hm w hw hlong t

include hR hdom hm hw hlong in
/-- **`ā / a = v^{2·2⟨μ,ρ⟩}`** for the coevaluation scalar `a = (-1)^{2ρ^∨(μ)} v^{-2⟨μ,ρ⟩}`
(Webster, arXiv:1309.3796v3, proof of Proposition 7.5). -/
theorem bar_dualLowestScalar_div :
    RatFunc.bar (aμ) / aμ = vQ ^ (2 * wordRhoDegree Δ (dμ)) := by
  rw [dualLowestScalar_eq_webster P hR μ weight hdom hm w hw hlong, map_mul, map_pow, map_neg,
    map_one, map_zpow₀, RatFunc.bar_X, inv_zpow', neg_neg]
  have hv : (vQ : 𝕂) ≠ 0 := RatFunc.X_ne_zero
  have hs : ((-1 : 𝕂) ^ wordHeight (dμ)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_eq_iff (mul_ne_zero hs (zpow_ne_zero _ hv)), mul_left_comm, ← zpow_add₀ hv]
  congr 2
  ring

end Coevaluation

end Categorification.Stendhal.QuantumDual

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance traceNormalizationInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

section Pair

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {Kf H : Type*} [Field Kf] [ConditionallyCompleteLinearOrder Kf] [IsStrictOrderedRing Kf]
  [AddCommGroup H] [Module Kf H] (P : Matrix.Realization C.toLusztig.cartanMatrix Kf H)
  [FiniteDimensional Kf H] (weight : P.integralWeights)
  (hweight : P.IsDominantIntegral (weight : Dual Kf H))
  (w : List I)
  (hw : (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsReduced w.reverse)
  (hlong : ∀ i, (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).wordProd w.reverse) i)
  [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (μ : Dom R)
  (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

set_option hygiene false in
local notation "aμ" => dualLowestScalar P hR μ weight hweight hm w hw hlong
set_option hygiene false in
local notation "qtr" => quantumTrace P hR μ weight hweight hm w hw hlong

/-- **`c = [L_μ]` in the second argument of Webster's form**: `B(y, c) = a ā⁻¹
\overline{qtr_μ (Φ y)}` for `Φ = wrapPairEquiv`, `c = coevaluationPairVector` and
`Θ(v_l^{μ*}) = a v_h^μ` (Webster, arXiv:1309.3796v3, Propositions 4.33 and 7.5). -/
theorem orderedForm_coevaluationPairVector_right (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) (y : TensorSpace wt) :
    TensorPairing.orderedForm hR wt y (coevaluationPairVector P weight hweight w hw hlong hR wt μ
      hm hwt₀ hwt₁) =
      aμ * (RatFunc.bar (aμ))⁻¹ * RatFunc.bar
        (qtr (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁ y)) := by
  rw [TensorPairing.orderedForm_binary, orderedBinaryEquiv_eq_tensorPair, coevaluationPairVector,
    map_smul, TensorPairing.correctedForm_smul_right, LinearEquiv.apply_symm_apply,
    correctedForm_coevaluationElement_facCongr P hR μ weight hweight hm w hw hlong hwt₀ hwt₁,
    wrapPairEquiv_apply, map_smul, tensorPairModuleEquiv_apply, smul_eq_mul]
  simp only [map_mul, map_inv₀, map_zpow₀, RatFunc.bar_X, inv_zpow', neg_neg]
  ring

/-- **The functional categorified by `RHom(L_μ, -)` with shift factor `σ`**: `φ_σ = σ̄ (ā / a) ·
qtr_μ ∘ Φ` for `Φ = wrapPairEquiv` and `c = coevaluationPairVector` (Webster,
arXiv:1309.3796v3, Definition 7.18 at `λ = ∅` and Proposition 7.20). -/
theorem traceFunctional_coevaluationPairVector (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) (σ : RatFunc ℚ) :
    traceFunctional hR wt σ
        (coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁) =
      (RatFunc.bar σ * (RatFunc.bar (aμ) / aμ)) •
        (qtr ∘ₗ (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁).toLinearMap) := by
  refine LinearMap.ext fun y => ?_
  rw [traceFunctional_apply, orderedForm_coevaluationPairVector_right, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, map_mul, map_mul, map_mul, map_inv₀, RatFunc.bar_bar,
    RatFunc.bar_bar]
  have ha := dualLowestScalar_ne_zero P hR μ weight hweight hm w hw hlong
  change _ = _ * _ * qtr (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁ y)
  field_simp

/-- **The trace shift**: with the shift factor `σ_T = ā / a` (`= v^{2·2⟨μ,ρ⟩}`,
`bar_dualLowestScalar_div`), `RHom(L_μ, -)` categorifies `qtr_μ ∘ Φ` exactly. -/
theorem traceFunctional_traceShift (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) :
    traceFunctional hR wt (RatFunc.bar (aμ) / aμ)
        (coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁) =
      qtr ∘ₗ (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁).toLinearMap := by
  rw [traceFunctional_coevaluationPairVector]
  have ha := dualLowestScalar_ne_zero P hR μ weight hweight hm w hw hlong
  have hb : RatFunc.bar (aμ) ≠ 0 := (map_ne_zero RatFunc.bar).2 ha
  rw [map_div₀, RatFunc.bar_bar, div_mul_div_comm, mul_comm (aμ), div_self (mul_ne_zero hb ha),
    one_smul]

omit [Fintype I] [DecidableEq I] in
/-- The `ρ`-degree of a divided word is at least its height (`dᵢ ≥ 1`). -/
theorem wordHeight_le_wordRhoDegree (d : List (I × ℕ)) :
    (QuantumDual.wordHeight d : ℤ) ≤ wordRhoDegree C.toLusztig d := by
  induction d with
  | nil => simp [QuantumDual.wordHeight, wordRhoDegree]
  | cons a d ih =>
    simp only [QuantumDual.wordHeight, wordRhoDegree, List.map_cons, List.sum_cons] at ih ⊢
    have h1 : (1 : ℤ) ≤ C.toLusztig.d a.1 := by exact_mod_cast C.toLusztig.d_pos a.1
    rw [Nat.cast_add, Nat.cast_list_sum, List.map_map] at *
    have h2 : (a.2 : ℤ) ≤ C.toLusztig.d a.1 * a.2 :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) h1
    exact add_le_add h2 ih

omit [Fintype I] [DecidableEq I] in
/-- **`s + 2·2⟨μ,ρ⟩ > 0`** for a nonempty divided word: the shift `s = coevaluationHeadShift` is
nonnegative and the `ρ`-degree is at least the height. -/
theorem coevaluationHeadShift_add_two_mul_wordRhoDegree_pos (d : List (I × ℕ))
    (hd : 0 < QuantumDual.wordHeight d) :
    0 < coevaluationHeadShift C d + 2 * wordRhoDegree C.toLusztig d := by
  have hW := wordHeight_le_wordRhoDegree (C := C) d
  have hs : 0 ≤ coevaluationHeadShift C d := by
    unfold coevaluationHeadShift divAngle2
    have hdot : ∀ i, 0 ≤ C.dot i i / 2 := fun i => by have := C.dot_self_pos i; omega
    refine add_nonneg (List.sum_nonneg fun x hx => ?_) (List.sum_nonneg fun x hx => ?_)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact hdot i
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (hdot q.1) (by positivity)
  omega

theorem ratFuncX_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  rcases lt_or_gt_of_ne hn with hn | hn
  · have h' : (RatFunc.X : RatFunc ℚ) ^ ((-n).toNat : ℕ) = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, inv_one]
    exact hvn_ratFunc _ (by omega) h'
  · have h' : (RatFunc.X : RatFunc ℚ) ^ (n.toNat : ℕ) = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), h]
    exact hvn_ratFunc _ (by omega) h'

/-- A signed power `± v^n` equals `1` only for `n = 0`. -/
theorem neg_one_pow_mul_ratFuncX_zpow_ne_one (h : ℕ) {n : ℤ} (hn : n ≠ 0) :
    (-1 : RatFunc ℚ) ^ h * (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro he
  have h2 : ((-1 : RatFunc ℚ) ^ h * (RatFunc.X : RatFunc ℚ) ^ n) ^ 2 = 1 := by rw [he, one_pow]
  rw [mul_pow, ← pow_mul, mul_comm h 2, pow_mul, neg_one_sq, one_pow, one_mul,
    ← zpow_natCast, ← zpow_mul] at h2
  exact ratFuncX_zpow_ne_one (by omega) h2

set_option hygiene false in
local notation "dw₀" =>
  coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix) weight w
set_option hygiene false in
local notation "sgnT" => ((-1 : RatFunc ℚ) ^ QuantumDual.wordHeight dw₀ *
  (RatFunc.X : RatFunc ℚ) ^ (-coevaluationHeadShift C dw₀))

/-- **The factor of the trace read with the unshifted bimodule**: for the shift factor
`σ = (-1)^h v^{-s}` of `𝕋_∅ = RHom(L_μ, -)(-s)[h]` (`CoevaluationHeadTraceEuler`),
`φ_σ = (-1)^h v^{s + 2·2⟨μ,ρ⟩} · qtr_μ ∘ Φ`. -/
theorem traceFunctional_shiftFactor_eq (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) :
    traceFunctional hR wt sgnT
        (coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁) =
      ((-1 : RatFunc ℚ) ^ QuantumDual.wordHeight dw₀ * (RatFunc.X : RatFunc ℚ) ^
          (coevaluationHeadShift C dw₀ + 2 * wordRhoDegree C.toLusztig dw₀)) •
        (qtr ∘ₗ (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁).toLinearMap) := by
  rw [traceFunctional_coevaluationPairVector,
    bar_dualLowestScalar_div P hR μ weight hweight hm w hw hlong, map_mul, map_pow, map_neg,
    map_one, map_zpow₀, RatFunc.bar_X, inv_zpow', neg_neg, mul_assoc,
    ← zpow_add₀ RatFunc.X_ne_zero]

/-- **The unshifted-bimodule reading does not categorify `qtr_μ`**: if `s + 2·2⟨μ,ρ⟩ ≠ 0`
(for instance `μ ≠ 0`), the functional of `RHom(L_μ, -)(-s)[h]` is not `qtr_μ ∘ Φ`; in
particular the input `hT₀` of `blocksStandardization_coevaluationHead_trace_word_eq_
orderedFactorwise` cannot hold for `χ₀ = gdim RHom(L_μ, L_μ)` whenever `qtr_μ (Φ c) ≠ 0`. -/
theorem traceFunctional_shiftFactor_ne (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (hs : coevaluationHeadShift C dw₀ + 2 * wordRhoDegree C.toLusztig dw₀ ≠ 0) :
    traceFunctional hR wt sgnT
        (coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁) ≠
      qtr ∘ₗ (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁).toLinearMap := by
  rw [traceFunctional_shiftFactor_eq]
  intro h
  set Φ := wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁
  have hv := congrArg (fun f => f (Φ.symm (TensorModule.mk _ _ (lowestVector P μ weight w ⊗ₜ
    IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
      (dualWeight P μ weight hweight hm w hw hlong).1)))) h
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, quantumTrace_lowest_hwv, smul_eq_mul, mul_one] at hv
  exact neg_one_pow_mul_ratFuncX_zpow_ne_one _ hs hv

end Pair

section TraceShift

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λc : I → ℕ)
  {Xw Yw : Type*} [AddCommGroup Xw] [AddCommGroup Yw] (RD : WeightDatum C Xw Yw)
  (highest : Xw) (hΛc : ∀ i, (Λc i : ℤ) = RD.pair (RD.iY i) highest)
  (hRD : (projectiveRootDatum RD).IsXRegular)
  {Kf H : Type*} [Field Kf] [ConditionallyCompleteLinearOrder Kf] [IsStrictOrderedRing Kf]
  [AddCommGroup H] [Module Kf H] (P : Matrix.Realization C.toLusztig.cartanMatrix Kf H)
  [FiniteDimensional Kf H] (weight : P.integralWeights)
  (hweight : P.IsDominantIntegral (weight : Dual Kf H))
  (match_weight : ∀ i, (weight : Dual Kf H) (P.coroot i) =
    (RD.pair.flip highest ((projectiveRootDatum RD).coroot i) : Kf))
  (red : List I)
  (hred : (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsReduced red.reverse)
  (hlong : ∀ i, (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).wordProd red.reverse) i)

set_option hygiene false in
local notation "dw₀" =>
  coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix) weight red
set_option hygiene false in
local notation "ν₀" => (expandDiv dw₀ : Multiset I)
set_option hygiene false in
local notation "Λ₀" => coevaluationLabels Λc RD highest ν₀
set_option hygiene false in
local notation "G₀" =>
  stendhalGradingDatum (Λ₀) hP.gradingDatum (fun i => C.dot i i / 2 : I → ℤ) (dotDegree C hP)
set_option hygiene false in
local notation "𝒜₀" => oppositeGrade (tensorProductGrade (G₀) ν₀)
set_option hygiene false in
local notation "L₀" => coevaluationHeadGFin hP Λc RD highest dw₀

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))
  {a b : ℕ} (Λ : Fin (a + (2 + (b + 1))) → I →₀ ℕ) (θ γ : Multiset I)
  (wt : Fin (a + (2 + (b + 1))) → Dom R)

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm red hred hlong))
set_option hygiene false in
local notation "wtM" => fun j : Fin (2 + (b + 1)) => wt (Fin.natAdd a j)
set_option hygiene false in
local notation "wtL" => fun j : Fin 2 => wt (Fin.natAdd a (Fin.castAdd (b + 1) j))
set_option hygiene false in
local notation "Gm" => stendhalGradingDatum Λm hP.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hP)
set_option hygiene false in
local notation "αm" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (b + 1)))
  (stendhalWeight a θ)
set_option hygiene false in
local notation "δm" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (b + 1) γ)
set_option hygiene false in
local notation "wtmX" => fun j : Fin a => wtm (Fin.castAdd (b + 1) j)
set_option hygiene false in
local notation "wtmY" => fun j : Fin (b + 1) => wtm (Fin.natAdd a j)
set_option hygiene false in
local notation "wtX" => fun j : Fin a => wt (Fin.castAdd (2 + (b + 1)) j)
set_option hygiene false in
local notation "wtY" => fun j : Fin (b + 1) => wt (Fin.natAdd a (Fin.natAdd 2 j))
set_option hygiene false in
local notation "qtr" => quantumTrace P hR μ weight hweight hm red hred hlong

set_option hygiene false in
local notation "aμ" => dualLowestScalar P hR μ weight hweight hm red hred hlong

include hΛc hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.20, trace half on standard classes, with the
trace shift** (ordinary loadings). In the setting of
`blocksStandardization_coevaluationHead_traceFunctional_word_eq_orderedFactorwise`, with
`Φ = wrapPairEquiv` and `c = coevaluationPairVector = [L_μ]`, let `P_•` be a finite graded
projective resolution of `L_μ` and `χ₀ = gdim RHom(L_μ, L_μ)` (`rhomEuler`). Let `𝕋_∅` be
`RHom(L_μ, -)` with the shift factor `σ_T = ā / a = v^{2·2⟨μ,ρ⟩}`, `Θ(v_l^{μ*}) = a v_h^μ`
(Webster's `RHom(K, -)(-2⟨μ,ρ⟩)[2ρ^∨(μ)]` for the bimodule `K = L_μ(2⟨μ,ρ⟩)[-2ρ^∨(μ)]` of
Definition 7.4; the printed shift of Definition 7.18 has the opposite sign,
`traceFunctional_coevaluationPairVector`). Then the word character of
`S^λ(X' ⊠ Y') ⊗ 𝕋_∅(L_μ)`, i.e. `σ_T χ₀` times that of `S^λ(X' ⊠ Y')`, is the form against
`(id ⊗ qtr_μ ∘ Φ ⊗ id) z`, where `z = tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))` is the class of
`S^{λ⁺}(X ⊠ L_μ ⊠ Y)` given by the coevaluation half.

**Route hypothesis**: the resolution `r` of `L_μ` (finite global dimension of `T^{μ,μ*}`). -/
theorem blocksStandardization_coevaluationHead_traceShift_word_eq_orderedFactorwise
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwtL : ∀ r i, ((Λ₀) r i : ℤ) = ((wtL) r).1 (R.coroot i))
    (hwt₀ : (wtL) 0 = μ) (hwt₁ : (wtL) 1 = dualWeight P μ weight hweight hm red hred hlong)
    (x : TensorSpace wtX) (y : TensorSpace wtY)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin))
    (Λm : Fin (a + (b + 1)) → I →₀ ℕ) (wtm : Fin (a + (b + 1)) → Dom R)
    (h₁ : ∀ i : Fin a, wt (Fin.castAdd (2 + (b + 1)) i) = wtm (Fin.castAdd (b + 1) i))
    (h₄ : ∀ i : Fin (b + 1), wt (Fin.natAdd a (Fin.natAdd 2 i)) = wtm (Fin.natAdd a i))
    (X' : GFin (tensorProductGrade (cutPrefixGrading Λm (Gm)) θ))
    (Y' : GFin (tensorProductGrade (cutSuffixGrading Λm (Gm)) γ))
    (hhighestm : ∀ j i, (wtm j).1 (R.coroot i) = (Λm j i : ℤ))
    (hX' : ∀ (p : TensorWord I a) (t : Seq αm),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem X'.grading (cutPrefixProjection Q Λm θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtmX (tensorCongr (funext h₁) x)
          (barOrdinaryWord p wtmX))
    (hY' : ∀ (p : TensorWord I (b + 1)) (t : Seq δm),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.natAdd a)) →
      integralLaurentEval (gdimPoly (Graded.idem Y'.grading
        (cutSuffixProjection Q Λm γ (e t)))) =
        TensorPairing.orderedFactorwise hR wtmY (tensorCongr (funext h₄) y)
          (barOrdinaryWord p wtmY))
    (hX'0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtmX (tensorCongr (funext h₁) x)
        (barOrdinaryWord p wtmX) = 0)
    (hY'0 : ∀ p : TensorWord I (b + 1), p.content.toMultiset ≠ γ →
      TensorPairing.orderedFactorwise hR wtmY (tensorCongr (funext h₄) y)
        (barOrdinaryWord p wtmY) = 0)
    (w : TensorWord I (a + (b + 1))) (s : Seq (αm + δm)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    RatFunc.bar (aμ) / aμ * rhomEuler hP Λc RD highest P weight red Ps (L₀) *
      integralLaurentEval (gdimPoly
        (Graded.idem (cutStandardGFin Λm (Gm) θ γ hP.klrSymm (X'.extTensor Y')).grading
        (TensorProductAlgebra.mk Q Λm (θ + γ) (StendhalAlgebra.e
          (Seq.cast (cutInputWeights_add θ γ) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wtm (tensorContractMiddle wt wtm h₁ h₄
        (qtr ∘ₗ (wrapPairEquiv P weight hweight red hred hlong wtL μ hm hwt₀ hwt₁).toLinearMap)
        ((tensorSplit wt).symm (x ⊗ₜ (tensorSplit wtM).symm
          (coevaluationPairVector P weight hweight red hred hlong hR wtL μ hm hwt₀ hwt₁ ⊗ₜ y))))
        (barOrdinaryWord w wtm) := by
  have hχ := traceFunctional_class hP Λc RD highest hΛc hRD P weight hweight match_weight red hred
    hlong hR wtL hwtL μ hm hwt₀ hwt₁
    (wrapPairEquiv P weight hweight red hred hlong wtL μ hm hwt₀ hwt₁)
    (wrapPairEquiv_tensorRepresentation P weight hweight red hred hlong wtL μ hm hwt₀ hwt₁)
    (wrapPairEquiv_wrapProjective hP Λc RD highest P weight hweight red hred hlong hR wtL hwtL μ hm
      hwt₀ hwt₁)
    (coevaluationPairVector P weight hweight red hred hlong hR wtL μ hm hwt₀ hwt₁)
    (quantumTrace_wrapPairEquiv_tensorCoproductEquiv P weight hweight red hred hlong hR wtL μ hm
      hwt₀ hwt₁) r (RatFunc.bar (aμ) / aμ) r
  rw [coevaluationHead_class_eq_of_resolution hP Λc RD highest hΛc hRD P weight hweight
    match_weight red hred hlong hR wtL hwtL μ hm hwt₀ hwt₁ _
    (wrapPairEquiv_tensorRepresentation P weight hweight red hred hlong wtL μ hm hwt₀ hwt₁)
    (wrapPairEquiv_wrapProjective hP Λc RD highest P weight hweight red hred hlong hR wtL hwtL μ hm
      hwt₀ hwt₁) _
    (quantumTrace_wrapPairEquiv_tensorCoproductEquiv P weight hweight red hred hlong hR wtL μ hm
      hwt₀ hwt₁) r,
    traceFunctional_traceShift P weight hweight red hred hlong hR wtL μ hm hwt₀ hwt₁] at hχ
  exact cutStandardization_word_mul_eq_orderedFactorwise_tensorContractMiddle Λm C hP θ γ wtm hR
    wt h₁ h₄ _ x _ y _ hχ X' Y' hhighestm hX' hY' hX'0 hY'0 w s ho hw

end TraceShift

end Categorification.Stendhal.CupCap
