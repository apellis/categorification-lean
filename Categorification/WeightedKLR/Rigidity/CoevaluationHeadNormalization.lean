/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadClass
import Categorification.WeightedKLR.Rigidity.RigidityExtWrapHom
import Categorification.WeightedKLR.Rigidity.RigidityExtCoevaluationWrapHyp

/-!
# The normalization `gdim HOM(P⁰, L_μ) = 1`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.5, normalization step: the projection of `[L_λ]` to `(V_λ)_low ⊗ (V_{λ*})_high` is
the class of the wrap projective `P⁰ = e_W T` (Lemma 7.3), since `HOM(P⁰, L_λ) = k` in degree `0`.

* `TwoRedErase.exists_smul_eq_of_wrapIdem_smul`: in the head `L` of the wrap projective
  `wrapIdem z₀ · T`, every vector fixed by the wrap idempotent is a multiple of the class of the
  generator, when `z₀ R^{λ₁} z₀ = k z₀` (the right-module form of the argument of
  `finrank_fixedSubspace_flipLeft_wrapHead`).
* `TwoRedErase.finrank_idemSubspace_wrapHead`: these vectors form a line.
* `CupCap.gdimPoly_idem_coevaluationHead`: for Webster's grading, the line is in degree `0`:
  `gdim (L_μ e_W) = 1`.
* `CupCap.classFunctional_coevaluationHead_wrapProjective`: the class functional of `L_μ` is `1`
  at the class of `P⁰`.
* `CupCap.classFunctional_coevaluationHead_eq_quantumTrace` and its form for the coevaluation word
  of a reduced expression of `w₀`, `..._longest`: Proposition 7.5 for `L_μ` in functional form,
  `classFunctional L_μ = qtr_μ ∘ Φ`, with the route identification `Φ` of
  `ClassFunctionalQuantumTrace` as a hypothesis; for `w₀` the weight condition is discharged by
  `add_dualWeight_eq_rootSum_coevaluationDividedWord`.
-/

noncomputable section

namespace Categorification.Stendhal.TwoRedErase

open KLR KLRAlgebra MulOpposite

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin 2 → I →₀ ℕ) (ν : Multiset I)

local notation "T" => TensorProductAlgebra k Q Λ ν
local notation "C" => CycKLR k Q (fun i => Polynomial.X ^ Λ 0 i) ν
local notation "l" => TensorProductAlgebra.lastRedIdem (ℓ := 1) Q Λ ν
local notation "Hd" z₀ => rIdeal (wrapIdem Q Λ ν z₀) ⧸ coevaluationTrace (cutIdem Q Λ ν)

/-- The class of the generator `W = wrapIdem z₀` in the head of the wrap projective. -/
def wrapHeadGenerator (z₀ : C) (hz₀ : IsIdempotentElem z₀) : Hd z₀ :=
  Submodule.Quotient.mk ⟨wrapIdem Q Λ ν z₀, (wrapIdem_mul Q Λ ν z₀ z₀).trans
    (congrArg _ hz₀.eq)⟩

/-- **Vectors of the head fixed by the wrap idempotent are multiples of the generator**, when
`z₀ R^{λ₁} z₀ = k z₀` (Webster, arXiv:1309.3796v3, Lemma 7.3; right-module form of the argument
of `finrank_fixedSubspace_flipLeft_wrapHead`). -/
theorem exists_smul_eq_of_wrapIdem_smul (hR : LastDotRelation Q Λ ν) (z₀ : C)
    (hz₀ : IsIdempotentElem z₀)
    (hscalar : ∀ x : C, z₀ * x * z₀ = x → ∃ c : k, x = c • z₀) (m : Hd z₀)
    (hm : op (wrapIdem Q Λ ν z₀) • m = m) :
    ∃ c : k, m = c • wrapHeadGenerator Q Λ ν z₀ hz₀ := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hl : ∀ z : C, l * wrapIdem Q Λ ν z = wrapIdem Q Λ ν z :=
    fun z => lastRedIdem_mul_val Q Λ ν _
  have hr : ∀ z : C, wrapIdem Q Λ ν z * l = wrapIdem Q Λ ν z :=
    fun z => val_mul_lastRedIdem Q Λ ν _
  · let Φ := eraseWrap Q Λ ν hR
    have hΦW : Φ (wrapIdem Q Λ ν z₀) = z₀ :=
      eraseWrap_appendRed_cyclotomicProjection Q Λ ν hR z₀
    have hxW : (wrapIdem Q Λ ν z₀) * (x : T) = x := x.2
    have hΦx : Φ x = z₀ * Φ x := by
      conv_lhs => rw [← hxW]
      rw [map_mul, hΦW]
    have hcorner : l * ((x : T) * (wrapIdem Q Λ ν z₀)) * l =
        (x : T) * (wrapIdem Q Λ ν z₀) := by
      rw [← hxW, mul_assoc l, mul_assoc, mul_assoc, hr, ← mul_assoc, hl]
      exact (mul_assoc _ _ _).symm
    obtain ⟨c, hc⟩ := hscalar (z₀ * Φ x * z₀) (by
      simp only [mul_assoc, hz₀.eq]
      rw [← mul_assoc z₀ z₀, hz₀.eq])
    have hy : (x : T) * (wrapIdem Q Λ ν z₀) = c • (wrapIdem Q Λ ν z₀) := by
      rw [← wrapIdem_smul, ← sub_eq_zero]
      apply eq_zero_of_eraseWrap_eq_zero Q Λ ν hR
      · rw [mul_sub, sub_mul, hcorner, lastRedIdem_mul_wrapIdem_mul]
      · rw [map_sub, map_mul, hΦW, show Φ (wrapIdem Q Λ ν (c • z₀)) = c • z₀ from
          eraseWrap_appendRed_cyclotomicProjection Q Λ ν hR _, ← hc, ← hΦx, sub_self]
    refine ⟨c, ?_⟩
    rw [← hm, ← Submodule.Quotient.mk_smul, wrapHeadGenerator, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext hy

/-- The generator of the head is nonzero (the head is simple, Lemma 7.3). -/
theorem wrapHeadGenerator_ne_zero (hR : LastDotRelation Q Λ ν) (z₀ : C)
    (hz₀ : IsIdempotentElem z₀) (hne : z₀ ≠ 0)
    (hgen : ∀ y : C, z₀ * y = y → y ≠ 0 → ∃ c : C, y * c = z₀) :
    wrapHeadGenerator Q Λ ν z₀ hz₀ ≠ 0 := by
  set W := wrapIdem Q Λ ν z₀ with hW
  set N := coevaluationTrace (e := W) (cutIdem Q Λ ν) with hN
  have hsimple : IsSimpleModule Tᵐᵒᵖ (rIdeal W ⧸ N) :=
    (coevaluationTrace_eq_iff_isSimpleModule_wrapIdem Q Λ ν hR z₀ hz₀ hne hgen N).1 rfl
  intro h0
  have hmem := (Submodule.Quotient.mk_eq_zero N).1 h0
  have htop : N = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = op (x : T) • (⟨W, (wrapIdem_mul Q Λ ν z₀ z₀).trans (congrArg _ hz₀.eq)⟩ :
        rIdeal W) := Subtype.ext x.2.symm
    rw [hx]
    exact N.smul_mem _ hmem
  have := IsSimpleModule.nontrivial Tᵐᵒᵖ (rIdeal W ⧸ N)
  obtain ⟨p, p', hpq⟩ := this
  apply hpq
  induction p using Submodule.Quotient.induction_on with
  | H p =>
    induction p' using Submodule.Quotient.induction_on with
    | H p' =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top

/-- The generator of the head is fixed by the wrap idempotent. -/
theorem wrapIdem_smul_wrapHeadGenerator (z₀ : C) (hz₀ : IsIdempotentElem z₀) :
    op (wrapIdem Q Λ ν z₀) • wrapHeadGenerator Q Λ ν z₀ hz₀ =
      wrapHeadGenerator Q Λ ν z₀ hz₀ := by
  rw [wrapHeadGenerator, ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext ((wrapIdem_mul Q Λ ν z₀ z₀).trans (congrArg _ hz₀.eq))

/-- **`HOM(P⁰, L) = k`**: the vectors of the head fixed by the wrap idempotent form a line. -/
theorem finrank_idemSubspace_wrapHead (hR : LastDotRelation Q Λ ν) (z₀ : C)
    (hz₀ : IsIdempotentElem z₀) (hne : z₀ ≠ 0)
    (hgen : ∀ y : C, z₀ * y = y → y ≠ 0 → ∃ c : C, y * c = z₀)
    (hscalar : ∀ x : C, z₀ * x * z₀ = x → ∃ c : k, x = c • z₀) :
    Module.finrank k (Graded.idemSubspace k (Hd z₀) (op (wrapIdem Q Λ ν z₀))) = 1 := by
  refine (finrank_eq_one_iff_of_nonzero' (K := k)
    (⟨wrapHeadGenerator Q Λ ν z₀ hz₀, wrapIdem_smul_wrapHeadGenerator Q Λ ν z₀ hz₀⟩ :
      Graded.idemSubspace k (Hd z₀) (op (wrapIdem Q Λ ν z₀)))
    (fun h => wrapHeadGenerator_ne_zero Q Λ ν hR z₀ hz₀ hne hgen
      (congrArg Subtype.val h))).2 fun m => ?_
  obtain ⟨c, hc⟩ := exists_smul_eq_of_wrapIdem_smul Q Λ ν hR z₀ hz₀ hscalar m.1 m.2
  exact ⟨c, Subtype.ext hc.symm⟩

end Categorification.Stendhal.TwoRedErase

namespace Categorification.Stendhal

open DirectSum MulOpposite Categorification.Graded

section Generic

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
  [GradedAlgebra 𝒜] {e : A} (he0 : e ∈ 𝒜 0) {J : Type u} (cut : J → A)
  (hcut : ∀ j, cut j ∈ 𝒜 0)

/-- The class of the generator `e` of `e A` has degree `0` in the head. -/
theorem mk_mem_headGradeSubmodule_zero (he : IsIdempotentElem e) :
    (Submodule.Quotient.mk ⟨e, he.eq⟩ : rIdeal e ⧸ coevaluationTrace (e := e) cut) ∈
      headGradeSubmodule 𝒜 he0 cut hcut 0 := by
  change _ ∈ headGrade 𝒜 he0 cut hcut 0
  rw [mem_headGrade_iff, headProj_mk]
  congr 1
  exact Subtype.ext (by rw [coe_rIdealProj]; exact decompose_of_mem_same 𝒜 he0)

end Generic

/-- A graded dimension concentrated in degree `0` with a line there is `1`. -/
theorem gdimPoly_eq_one_of {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (ℳ : ℤ → Submodule k M) (h0 : Module.finrank k (ℳ 0) = 1) (h : ∀ d, d ≠ 0 → ℳ d = ⊥) :
    gdimPoly ℳ = 1 := by
  have hf : (fun d => (Module.finrank k (ℳ d) : ℤ)) = Pi.single 0 1 := by
    funext d
    by_cases hd : d = 0
    · subst hd; simp [h0]
    · rw [h d hd, finrank_bot]; simp [hd]
  ext d
  have hfin : (Function.support fun d => (Module.finrank k (ℳ d) : ℤ)).Finite := by
    rw [hf]
    exact (Set.finite_singleton (0 : ℤ)).subset fun x hx => by
      by_contra hx0
      exact hx (Pi.single_eq_of_ne hx0 _)
  unfold gdimPoly
  split_ifs
  simp only [Finsupp.ofSupportFinite_coe,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, hf]
  by_cases hd : d = 0
  · subst hd; simp
  · simp [hd]

end Categorification.Stendhal

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λ : I → ℕ)
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  (highest : X) (dw : List (I × ℕ))

set_option hygiene false in
local notation "ν₂" => (expandDiv dw : Multiset I)
set_option hygiene false in
local notation "Λ₂" => coevaluationLabels Λ RD highest ν₂
set_option hygiene false in
local notation "Gc" =>
  stendhalGradingDatum (Λ₂) hP.gradingDatum (fun i => C.dot i i / 2 : I → ℤ) (dotDegree C hP)
set_option hygiene false in
local notation "Tc" => TensorProductAlgebra k Q (Λ₂) ν₂
set_option hygiene false in
local notation "z₀" => dividedIdem Λ (Q := Q) dw
set_option hygiene false in
local notation "eW" => TwoRedErase.wrapIdem Q (Λ₂) ν₂ (dividedIdem Λ (Q := Q) dw)
set_option hygiene false in
local notation "CL" => CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ j) ν₂

variable (hRel : TwoRedErase.LastDotRelation Q (Λ₂) ν₂) (hne : z₀ ≠ 0)
  (hgen : ∀ y : CL, z₀ * y = y → y ≠ 0 → ∃ c : CL, y * c = z₀)
  (hscalar : ∀ x : CL, z₀ * x * z₀ = x → ∃ c : k, x = c • z₀)

section Head

variable [Module.Finite k (Tc)ᵐᵒᵖ]

include hRel hne hgen hscalar in
/-- **`gdim HOM(P⁰, L_μ) = 1`** (Webster, arXiv:1309.3796v3, proof of Proposition 7.5): the
vectors of `L_μ` fixed by the wrap idempotent `e_W` form a line in degree `0`, under the
hypotheses of Lemma 7.3 (`wrapHeadHypotheses_coevaluation`). -/
theorem gdimPoly_idem_coevaluationHead :
    gdimPoly (idem (coevaluationHeadGFin hP Λ RD highest dw).grading (op (eW))) = 1 := by
  have hz₀ := isIdempotentElem_dividedIdem Λ (Q := Q) dw
  have he := isIdempotentElem_wrapIdem_dividedIdem (Q := Q) Λ RD highest dw
  have hg0 : TwoRedErase.wrapHeadGenerator Q (Λ₂) ν₂ z₀ hz₀ ∈
      (coevaluationHeadGFin hP Λ RD highest dw).grading 0 :=
    mk_mem_headGradeSubmodule_zero (tensorProductGrade (Gc) ν₂)
      (wrapIdem_dividedIdem_mem_grade hP Λ RD highest dw) _ (cutIdem_mem_grade hP Λ RD highest dw)
      he
  have hmem : ∀ x : idemSubspace k (coevaluationHeadGFin hP Λ RD highest dw).carrier (op (eW)),
      (x : (coevaluationHeadGFin hP Λ RD highest dw).carrier) ∈
        (coevaluationHeadGFin hP Λ RD highest dw).grading 0 := fun x => by
    obtain ⟨c, hc⟩ := TwoRedErase.exists_smul_eq_of_wrapIdem_smul Q (Λ₂) ν₂ hRel z₀ hz₀ hscalar
      x.1 x.2
    rw [hc]
    exact Submodule.smul_mem _ c hg0
  refine gdimPoly_eq_one_of _ ?_ fun d hd => ?_
  · have htop : idem (coevaluationHeadGFin hP Λ RD highest dw).grading (op (eW)) 0 = ⊤ :=
      eq_top_iff.2 fun x _ => hmem x
    rw [htop, finrank_top]
    exact TwoRedErase.finrank_idemSubspace_wrapHead Q (Λ₂) ν₂ hRel z₀ hz₀ hne hgen hscalar
  · refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
    have h1 := decompose_of_mem_ne (coevaluationHeadGFin hP Λ RD highest dw).grading
      ((mem_idem _).1 hx) hd
    rw [decompose_of_mem_same _ (hmem x)] at h1
    exact h1

end Head

section ClassFunctional

open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

local instance coevaluationHeadNormalizationInst : NeZero (RatFunc.X : RatFunc ℚ) :=
  ⟨RatFunc.X_ne_zero⟩

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₂) r i : ℤ) = (wt r).1 (R.coroot i))
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₂) ν)ᵐᵒᵖ]

set_option hygiene false in
local notation "cfL" =>
  classFunctional C hP hR (Λ₂) wt hwt ν₂ (coevaluationHeadGFin hP Λ RD highest dw)

/-- Webster's wrap projective `P⁰ = e_W T` of Lemma 7.3, as a graded right projective. -/
def wrapProjective : GProj (oppositeGrade (tensorProductGrade (Gc) ν₂)) :=
  GProj.ofIdempotent (op (eW))
    (congrArg op (isIdempotentElem_wrapIdem_dividedIdem (Q := Q) Λ RD highest dw).eq)
    (show _ ∈ oppositeGrade (tensorProductGrade (Gc) ν₂) 0 from
      wrapIdem_dividedIdem_mem_grade hP Λ RD highest dw)

set_option hygiene false in
local notation "wP" =>
  (rightTensorModuleEquiv C hP hR (Λ₂) wt hwt (DirectSum.lof (LaurentPolynomial ℤ) _
    (rightTensorProjectiveGroup C hP (Λ₂)) ν₂ (K0.of (wrapProjective hP Λ RD highest dw))) :
    TensorSpace wt)

include hRel hne hgen hscalar in
/-- **The class functional of `L_μ` is `1` at the wrap projective** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.5: the projection of `[L_λ]` to
`(V_λ)_low ⊗ (V_{λ*})_high` is `[P⁰]`), under the hypotheses of Lemma 7.3. -/
theorem classFunctional_coevaluationHead_wrapProjective : cfL wP = 1 := by
  rw [classFunctional_eta, DirectSum.lof_apply, wrapProjective]
  refine (congrArg _ (projectiveHomPolynomial_ofIdempotent _ _ _ _)).trans ?_
  rw [gdimPoly_idem_coevaluationHead hP Λ RD highest dw hRel hne hgen hscalar, map_one]

variable {Kf H : Type*} [Field Kf] [ConditionallyCompleteLinearOrder Kf] [IsStrictOrderedRing Kf]
    [AddCommGroup H] [Module Kf H] (P : Matrix.Realization C.toLusztig.cartanMatrix Kf H)
    [FiniteDimensional Kf H] (μ : Dom R) (weight : P.integralWeights)
    (hdom : P.IsDominantIntegral (weight : Dual Kf H))
    (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf)) (w : List I)
    (hw : (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsReduced w.reverse)
    (hlong : ∀ i, (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsLeftDescent
      ((P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).wordProd w.reverse) i)

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hdom hm w hw hlong))

include hRel hne hgen hscalar in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.5 (class of `L_μ`), in functional form.** The
class functional `P ↦ gdim HOM(P, L_μ)` of Webster's `L_μ` on `V_μ ⊗ V_{μ*}` is the quantum trace
`qtr_μ` with Webster's normalization (`qtr_μ (v_l ⊗ v_h) = 1`): `classFunctional L_μ = qtr_μ ∘ Φ`.
Equivalently, `[L_μ]` is the invariant vector of `V_μ ⊗ V_{μ*}` whose `(V_μ)_low ⊗ (V_{μ*})_high`
component is `[P⁰]`.

Hypotheses: the black content has the weight `μ + μ*` (`hν`); the hypotheses of Lemma 7.3
(`hRel hne hgen hscalar`, discharged for the coevaluation word of `w₀` by
`wrapHeadHypotheses_coevaluation`). **Route hypotheses** (convention point (a), not constructed
here): the `U_q(g)`-equivariant identification `Φ : TensorSpace (μ, μ*) ≃ V_μ ⊗ V_{μ*}` (`Φ`,
`hΦ`) and its value on the wrap projective, `Φ [P⁰] = v_l ⊗ v_h` (`hΦP`; Webster's
`[P⁰] = F_{i_λ} v_h ⊗ v_{h*}` by Theorem 4.38). -/
theorem classFunctional_coevaluationHead_eq_quantumTrace
    (hν : ∑ r, (wt r).1 = R.rootSum (Multiset.toFinsupp ν₂))
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ wP = TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hdom hm w hw hlong).1)) :
    cfL = quantumTrace P hR μ weight hdom hm w hw hlong ∘ₗ Φ.toLinearMap := by
  refine classFunctional_eq_quantumTrace C hP hR (Λ₂) wt hwt P μ weight hdom hm w hw hlong Φ hΦ
    ν₂ _ (coevaluationHead_smul_eq_zero_of_isLastBlack hP Λ RD highest dw) hν ?_
  rw [← hΦP, LinearEquiv.symm_apply_apply]
  exact classFunctional_coevaluationHead_wrapProjective hP Λ RD highest dw hRel hne hgen hscalar
    hR wt hwt

end ClassFunctional

end Categorification.Stendhal.CupCap

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance coevaluationHeadLongestInst : NeZero (RatFunc.X : RatFunc ℚ) :=
  ⟨RatFunc.X_ne_zero⟩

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

set_option hygiene false in
local notation "dw₀" =>
  coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix) weight w
set_option hygiene false in
local notation "Λ₀" => coevaluationLabels Λ RD highest (expandDiv dw₀ : Multiset I)

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₀) r i : ℤ) = (wt r).1 (R.coroot i))
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm w hw hlong))

omit [FiniteDimensional Kf H] in
/-- **The black content of the coevaluation word of `w₀` has the weight `μ + μ*`** of the two
red strands: `μ + μ* = Σ_j β_j α_j` (Webster, arXiv:1309.3796v3, §7.1, `μ* = -w₀μ` and
`w₀μ = μ - Σ_j β_j α_j`), the weight condition of `classFunctional_K`. -/
theorem add_dualWeight_eq_rootSum_coevaluationDividedWord :
    μ.1 + (dualWeight P μ weight hweight hm w hw hlong).1 =
      R.rootSum (Multiset.toFinsupp (expandDiv dw₀ : Multiset I)) := by
  rw [dualWeight_val, add_sub_cancel, lowestContent, expand_coevaluationDividedWord]

include hΛ hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.5 (class of `L_μ`) for the longest element.**
For a reduced expression `w` of `w₀` (finite Weyl group), `L_μ` the head of the wrap projective
of the coevaluation word of `w` (Definition 7.1, Lemma 7.3), and red strands of weights
`(μ, μ*)` (`hwt₀`, `hwt₁`), the class functional of `L_μ` is the quantum trace with Webster's
normalization: `classFunctional L_μ = qtr_μ ∘ Φ`. The hypotheses of Lemma 7.3 are discharged by
`wrapHeadHypotheses_coevaluation`, and the weight condition `μ + μ* = Σ_{i∈ν} α_i` by
`add_dualWeight_eq_rootSum_coevaluationDividedWord`.

**Route hypotheses** (convention point (a), not constructed here): the `U_q(g)`-equivariant
identification `Φ : TensorSpace (μ, μ*) ≃ V_μ ⊗ V_{μ*}` (`Φ`, `hΦ`) and `Φ [P⁰] = v_l ⊗ v_h`
(`hΦP`). -/
theorem classFunctional_coevaluationHead_eq_quantumTrace_longest
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (rightTensorModuleEquiv C hP hR (Λ₀) wt hwt (DirectSum.lof (LaurentPolynomial ℤ) _
        (rightTensorProjectiveGroup C hP (Λ₀)) (expandDiv dw₀)
        (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1)) :
    classFunctional C hP hR (Λ₀) wt hwt (expandDiv dw₀) (coevaluationHeadGFin hP Λ RD highest dw₀) =
      quantumTrace P hR μ weight hweight hm w hw hlong ∘ₗ Φ.toLinearMap := by
  obtain ⟨hRel, hne, hgen, hscalar⟩ := wrapHeadHypotheses_coevaluation hP Λ RD highest hΛ hRD P
    weight hweight match_weight w hw hlong
  have hν : ∑ r, (wt r).1 = R.rootSum (Multiset.toFinsupp (expandDiv dw₀ : Multiset I)) := by
    rw [Fin.sum_univ_two, hwt₀, hwt₁]
    exact add_dualWeight_eq_rootSum_coevaluationDividedWord P weight hweight w hw hlong μ hm
  exact classFunctional_coevaluationHead_eq_quantumTrace hP Λ RD highest dw₀ hRel hne hgen hscalar
    hR wt hwt P μ weight hweight hm w hw hlong hν Φ hΦ hΦP

end Categorification.Stendhal.CupCap
