/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadTraceNormalization
import Categorification.WeightedKLR.RedStrands.TensorClassBlockSpan
import Categorification.Algebra.Graded.UpResolutionHomSeries

/-!
# The quantum trace on completed classes

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Definition 4.8 and Proposition 7.20, trace half at the empty sequence. For a resolution in `C↑`,
the signed projective truncations differ from the class of the resolved module by signed
syzygy classes. Pairing with any of the finitely many indecomposable projective classes gives
Laurent series whose coefficients eventually vanish in each degree. The same then holds for
the conjugate of an arbitrary class functional on the block. This identifies the completed
Euler characteristic of the trace with the form used in the finite-resolution calculation.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped RatFunc TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local notation "𝕂" => RatFunc ℚ
local notation "series" => algebraMap 𝕂 (LaurentSeries ℚ)
local instance : NeZero (RatFunc.X : 𝕂) := ⟨RatFunc.X_ne_zero⟩

private theorem order_le_orderTop (x : LaurentSeries ℚ) : (x.order : WithTop ℤ) ≤ x.orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [HahnSeries.order_eq_orderTop_of_ne_zero hx]

private theorem coeff_mul_eq_zero_of_lt_add_order {x y : LaurentSeries ℚ} {a m : ℤ}
    (hy : ∀ j < a, y.coeff j = 0) (hm : m < x.order + a) : (x * y).coeff m = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [HahnSeries.orderTop_mul]
  have hya : (a : WithTop ℤ) ≤ y.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr (fun j hj => hy j (WithTop.coe_lt_coe.mp hj))
  calc
    (m : WithTop ℤ) < ((x.order + a : ℤ) : WithTop ℤ) := WithTop.coe_lt_coe.mpr hm
    _ ≤ x.orderTop + y.orderTop := by
      rw [WithTop.coe_add]
      exact add_le_add (order_le_orderTop x) hya

section ClassFunctional

variable {I : Type} {k Y : Type*} [DecidableEq I] [Field k] [AddCommGroup Y] [Finite I]
  {Q : I → I → MvPolynomial (Fin 2) k} (C : CartanDatum I) (hQ : IsRouquierQ C Q)
  {R : C.toLusztig.RootDatum Y} (hR : R.IsXRegular) {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ)
  (wt : Fin ℓ → Dom R) (hwt : ∀ r i, (Λ r i : ℤ) = (wt r).1 (R.coroot i))
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] (ν : Multiset I)

local notation "A" => (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
local notation "G" => stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2) (dotDegree C hQ)
local notation "𝒜" => oppositeGrade (tensorProductGrade G ν)
local notation "W" => blockSpan C hQ hR Λ wt hwt ν
local notation "B" => TensorPairing.orderedForm hR wt
local notation "cf" => classFunctional C hQ hR Λ wt hwt ν
local notation "η" => rightTensorModuleEquiv C hQ hR Λ wt hwt
local notation "lof" => DirectSum.lof (LaurentPolynomial ℤ) _ (rightTensorProjectiveGroup C hQ Λ) ν

/-- **The completed Euler characteristic on a right module block** (Webster, arXiv:1309.3796v3,
Definition 4.8 and Proposition 7.20, trace half). If `v` represents the class functional of `L`
for the ordered form, the completed class of `RHom(L, N)` calculated using a `C↑` resolution of
`L` is the Laurent expansion of `bar ([N](v))`. The conjugation accounts for Webster's grading
convention `[V(i)] = q^i [V]` with `V(i)_j = V_{i+j}`. -/
theorem homSeries_eq_classFunctional {L : GFin (𝒜)} {c : ℤ}
    (r : GFin.UpResolution L c) (N : GFin (𝒜)) (v : TensorSpace wt) (hv : cf L = B v) :
    lsCast (r.homSeries N) = series (RatFunc.bar (cf N v)) := by
  classical
  let e (P : GProj (𝒜)) : TensorSpace wt := η (lof (K0.of P))
  let s (n : ℕ) : TensorSpace wt := ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i • e (r.termProj i)
  have hB (n : ℕ) : B v = B (s n) + (-1 : ℤ) ^ n • cf (r.syz n) := by
    induction n with
    | zero =>
      rw [show s 0 = 0 by simp [s], map_zero, pow_zero, one_smul, zero_add,
        classFunctional_congr C hQ hR Λ wt hwt ν r.iso]
      exact hv.symm
    | succ n ih =>
      simp only [s, Finset.sum_range_succ, map_add, map_zsmul] at ih ⊢
      rw [← classFunctional_projective C hQ hR Λ wt hwt ν (r.termProj n),
        r.termProj_toGFin n, classFunctional_eq_of_shortExact C hQ hR Λ wt hwt ν (r.ses n),
        smul_add, pow_succ, mul_neg, mul_one, neg_smul]
      rw [ih]
      abel
  have htail (n : ℕ) : B (v - s n) = (-1 : ℤ) ^ n • cf (r.syz n) := by
    rw [map_sub, hB n, add_sub_cancel_left]
  have hvW : v ∈ W := by
    refine mem_blockSpan_of_orderedForm C hQ hR Λ wt hwt ν v fun x hx => ?_
    rw [← hv, classFunctional_eta, hx, map_zero, map_zero]
  have hsW (n : ℕ) : s n ∈ W := by
    exact Submodule.sum_mem W fun i _ => (W).toAddSubgroup.zsmul_mem
      (eta_lof_mem_blockSpan C hQ hR Λ wt hwt ν _) _
  let : HasGdim (𝒜) := HasGdim.of_finiteDimensional _
  let : Finite (GProj.IndecClass (𝒜)) := GProj.IndecClass.finite
  let := Fintype.ofFinite (GProj.IndecClass (𝒜))
  obtain ⟨a, ha⟩ := exists_classFunctional_eq_sum C hQ hR Λ wt hwt ν N
  have hsum (n : ℕ) : series (RatFunc.bar (cf N (s n))) =
      lsCast (∑ i ∈ Finset.range n, r.homTerm N i) := by
    simp only [s, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show cf N (e (r.termProj i)) = integralLaurentEval
          (gdimPoly (homGrade A (r.term i).grading N.grading)) by
        exact classFunctional_of C hQ hR Λ wt hwt ν N (r.termProj i),
      bar_integralLaurentEval, series_eval, GFin.UpResolution.homTerm, map_zsmul]
  have hexpand (n : ℕ) :
      series (RatFunc.bar (cf N v)) - series (RatFunc.bar (cf N (s n))) =
        ∑ b, series (RatFunc.bar (a b)) * series (B (v - s n) (e b.rep)) := by
    rw [← map_sub, ← map_sub, ← map_sub, ha (v - s n) ((W).sub_mem hvW (hsW n)), map_sum, map_sum]
    simp only [map_mul, RatFunc.bar_bar, e]
  have hbound (b : GProj.IndecClass (𝒜)) : ∃ u : ℤ,
      ∀ (n : ℕ) (j : ℤ), j < (n : ℤ) - c - u →
        (series (B (v - s n) (e b.rep))).coeff j = 0 := by
    obtain ⟨u, hu⟩ := GFin.UpResolution.exists_top b.rep.toGFin
    refine ⟨u, fun n j hj => ?_⟩
    rw [htail, LinearMap.smul_apply, map_zsmul, HahnSeries.coeff_smul]
    rw [show cf (r.syz n) (e b.rep) = integralLaurentEval
          (gdimPoly (homGrade A b.rep.grading (r.syz n).grading)) by
        exact classFunctional_of C hQ hR Λ wt hwt ν (r.syz n) b.rep,
      series_eval, lsCast_coeff, coeff_toLaurentSeries, coeff_gdimPoly_eq_zero, Int.cast_zero,
      smul_zero]
    exact homGrade_eq_bot_of_lt (U := u) (m := (n : ℤ) - c) hu (r.syz_vanish n) (by omega)
  choose u hu using hbound
  obtain ⟨t, ht⟩ := GFin.UpResolution.exists_top N
  ext m
  let bound (b : GProj.IndecClass (𝒜)) : ℕ :=
    (m + c + u b - (series (RatFunc.bar (a b))).order + 1).toNat
  let n : ℕ := max (m + c + t + 1).toNat (Finset.univ.sup bound)
  have hn : m < (n : ℤ) - c - t := by
    have h : (m + c + t + 1).toNat ≤ n := le_max_left _ _
    omega
  have h₁ := r.coeff_homSeries_sub_sum_eq_zero N ht n hn
  rw [HahnSeries.coeff_sub, sub_eq_zero] at h₁
  rw [lsCast_coeff, h₁, ← lsCast_coeff, ← hsum n]
  symm
  rw [← sub_eq_zero, ← HahnSeries.coeff_sub, hexpand n, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  apply coeff_mul_eq_zero_of_lt_add_order (a := (n : ℤ) - c - u b) (hu b n)
  have hb' : bound b ≤ n := (Finset.le_sup hb).trans (le_max_right _ _)
  dsimp only [bound] at hb'
  omega

end ClassFunctional

private theorem mul_homSeries_of_shift {s : LaurentSeries ℚ} {a b d : 𝕂}
    (hs : s = series (RatFunc.bar b)) (hd : RatFunc.bar (a * b) = d) :
    series (RatFunc.bar a) * s = series d := by
  rw [hs, ← map_mul, ← map_mul, hd]

section CoevaluationHead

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
local notation "L₀" => coevaluationHeadGFin hP Λc RD highest dw₀

section Vacuum

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₀) r i : ℤ) = (wt r).1 (R.coroot i))
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

set_option hygiene false in
local notation "aμ" => dualLowestScalar P hR μ weight hweight hm red hred hlong
set_option hygiene false in
local notation "qtr" => quantumTrace P hR μ weight hweight hm red hred hlong

include hΛc hRD match_weight hwt in
/-- **The vacuum scalar for Webster's Proposition 7.20, trace half**
(arXiv:1309.3796v3, §7.3, with Proposition 7.5). With the corrected trace shift from
`traceFunctional_traceShift`, the completed Euler characteristic of `RHom(L_μ, L_μ)` is
`qtr_μ (Φ [L_μ])`. The remaining route input `r` is a graded right-module resolution of `L_μ`
in `C↑`, as in Webster's Theorem 5.28. -/
theorem homSeries_coevaluationHead_eq_quantumTrace
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm red hred hlong)
    {c : ℤ} (r : GFin.UpResolution (L₀) c) :
    series (RatFunc.bar (RatFunc.bar (aμ) / aμ)) * lsCast (r.homSeries (L₀)) =
      series (qtr (wrapPairEquiv P weight hweight red hred hlong wt μ hm hwt₀ hwt₁
        (coevaluationPairVector P weight hweight red hred hlong hR wt μ hm hwt₀ hwt₁))) := by
  let v := coevaluationPairVector P weight hweight red hred hlong hR wt μ hm hwt₀ hwt₁
  let Φ := wrapPairEquiv P weight hweight red hred hlong wt μ hm hwt₀ hwt₁
  let σ := RatFunc.bar (aμ) / aμ
  let f := classFunctional C hP hR (Λ₀) wt hwt ν₀ (L₀)
  have hv : f = TensorPairing.orderedForm hR wt v := by
    calc
      f = qtr ∘ₗ Φ.toLinearMap :=
        classFunctional_coevaluationHead_eq_quantumTrace_wrapPairEquiv hP Λc RD highest hΛc hRD P
          weight hweight match_weight red hred hlong hR wt hwt μ hm hwt₀ hwt₁
      _ = TensorPairing.orderedForm hR wt v := LinearMap.ext fun y =>
        (orderedForm_coevaluationPairVector P weight hweight red hred hlong hR wt μ hm hwt₀ hwt₁ y).symm
  have hSeries : lsCast (r.homSeries (L₀)) = series (RatFunc.bar (f v)) :=
    homSeries_eq_classFunctional C hP hR (Λ₀) wt hwt ν₀ r (L₀) v hv
  have hTrace : traceFunctional hR wt σ v v = qtr (Φ v) :=
    LinearMap.congr_fun (traceFunctional_traceShift P weight hweight red hred hlong hR wt μ hm
      hwt₀ hwt₁) v
  have hShift : RatFunc.bar (σ * f v) = qtr (Φ v) :=
    (congrArg (fun b => RatFunc.bar (σ * b)) (LinearMap.congr_fun hv v)).trans hTrace
  exact mul_homSeries_of_shift hSeries hShift

end Vacuum

section Standardization

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))
  {a b : ℕ} (θ γ : Multiset I)
  (wt : Fin (a + (2 + (b + 1))) → Dom R)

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
/-- **Webster's Proposition 7.20, trace half on standard classes in the completion**
(arXiv:1309.3796v3, §7.3, with the corrected shift of Definition 7.18). The completed class at
the test loading is the Laurent expansion of the conjugate of the word pairing after
contraction by `qtr_μ ∘ Φ`. The route input `r` is a graded right-module resolution of `L_μ`
in `C↑`, as in Webster's Theorem 5.28. -/
theorem blocksStandardization_coevaluationHead_completedTrace_word_eq_orderedFactorwise
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwtL : ∀ r i, ((Λ₀) r i : ℤ) = ((wtL) r).1 (R.coroot i))
    (hwt₀ : (wtL) 0 = μ) (hwt₁ : (wtL) 1 = dualWeight P μ weight hweight hm red hred hlong)
    (x : TensorSpace wtX) (y : TensorSpace wtY)
    {c : ℤ} (r : GFin.UpResolution (L₀) c)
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
    (series (RatFunc.bar (RatFunc.bar (aμ) / aμ)) * lsCast (r.homSeries (L₀))) *
      series (RatFunc.bar (integralLaurentEval (gdimPoly
        (Graded.idem (cutStandardGFin Λm (Gm) θ γ hP.klrSymm (X'.extTensor Y')).grading
        (TensorProductAlgebra.mk Q Λm (θ + γ) (StendhalAlgebra.e
          (Seq.cast (cutInputWeights_add θ γ) s) ((isRedOrdered_cast_iff _ s).mpr ho))))))) =
      series (RatFunc.bar (TensorPairing.orderedFactorwise hR wtm (tensorContractMiddle wt wtm h₁ h₄
        (qtr ∘ₗ (wrapPairEquiv P weight hweight red hred hlong wtL μ hm hwt₀ hwt₁).toLinearMap)
        ((tensorSplit wt).symm (x ⊗ₜ (tensorSplit wtM).symm
          (coevaluationPairVector P weight hweight red hred hlong hR wtL μ hm hwt₀ hwt₁ ⊗ₜ y))))
        (barOrdinaryWord w wtm))) := by
  let v := coevaluationPairVector P weight hweight red hred hlong hR wtL μ hm hwt₀ hwt₁
  let φ := qtr ∘ₗ
    (wrapPairEquiv P weight hweight red hred hlong wtL μ hm hwt₀ hwt₁).toLinearMap
  have hχ : RatFunc.bar (RatFunc.bar (φ v)) = φ v := RatFunc.bar_bar _
  have h := cutStandardization_word_mul_eq_orderedFactorwise_tensorContractMiddle Λm C hP θ γ
    wtm hR wt h₁ h₄ φ x v y _ hχ X' Y' hhighestm hX' hY' hX'0 hY'0 w s ho hw
  have e := congrArg (fun b => series (RatFunc.bar b)) h
  rw [map_mul, RatFunc.bar_bar, map_mul] at e
  rw [homSeries_coevaluationHead_eq_quantumTrace hP Λc RD highest hΛc hRD P weight hweight
    match_weight red hred hlong hR wtL hwtL μ hm hwt₀ hwt₁ r]
  exact e

end Standardization

end CoevaluationHead

end Categorification.Stendhal.CupCap
