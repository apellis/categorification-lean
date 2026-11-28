/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadModule
import Categorification.WeightedKLR.Rigidity.CupCapGradedCoefficient
import Categorification.WeightedKLR.Rigidity.ClassFunctionalQuantumTrace

/-!
# The class of `L_μ` is killed by the `F_i`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.1,
Lemma 7.3 and the proof of Proposition 7.5. Webster's `L_μ` (`Stendhal.coevaluationHead`, the
head of the wrap projective of a divided word, with the KL grading `coevaluationHeadGrade`) is
a finite-dimensional graded right module over `T^{(μ, μ*)}` (`coevaluationHeadGFin`). It is
killed by the idempotent of every red-ordered loading whose last strand is black: such a
loading is a cut loading (`κ(2) < |ν|`), and the cut projectives are divided out
(`coevaluationHead_smul_eq_zero_of_isLastBlack`). Hence its class functional vanishes on the
images of the `F_i` (`classFunctional_coevaluationHead_comp_F`), and, when the black content has
the weight `μ + μ*` and given the route identification `Φ` of `ClassFunctionalQuantumTrace`, it
is the multiple `c • (qtr_μ ∘ Φ)` with `c` its value at `Φ⁻¹ (v_l ⊗ v_h)`
(`classFunctional_coevaluationHead_eq_smul_quantumTrace`). This is the invariance step of
Webster's proof of Proposition 7.5; the normalization `c = 1` is separate.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop Module
open Categorification.Stendhal.QuantumDual
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
local instance coevaluationHeadClassInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λ : I → ℕ)
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  (highest : X) (dw : List (I × ℕ))

set_option hygiene false in
local notation "ν₂" => (expandDiv dw : Multiset I)
set_option hygiene false in
local notation "Λ₂" => coevaluationLabels Λ RD highest ν₂
set_option hygiene false in
local notation "dC" => (fun i => C.dot i i / 2 : I → ℤ)
set_option hygiene false in
local notation "Gc" => stendhalGradingDatum (Λ₂) hP.gradingDatum dC (dotDegree C hP)
set_option hygiene false in
local notation "Tc" => TensorProductAlgebra k Q (Λ₂) ν₂
set_option hygiene false in
local notation "eW" => TwoRedErase.wrapIdem Q (Λ₂) ν₂ (dividedIdem Λ (Q := Q) dw)
set_option hygiene false in
local notation "cutC" => TwoRedErase.cutIdem Q (Λ₂) ν₂

theorem isIdempotentElem_wrapIdem_dividedIdem : IsIdempotentElem (eW) :=
  (TwoRedErase.wrapIdem_mul Q _ _ _ _).trans (congrArg _ (isIdempotentElem_dividedIdem Λ dw).eq)

section Head

variable [Module.Finite k (Tc)ᵐᵒᵖ]

theorem finite_coevaluationAlgebra : Module.Finite k (Tc) :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv k).symm

/-- **Webster's `L_μ` as a finite-dimensional graded right module** over `T^{(μ, μ*)}`
(arXiv:1309.3796v3, Lemma 7.3), with the KL grading of `coevaluationHeadGrade`. -/
def coevaluationHeadGFin : GFin (oppositeGrade (tensorProductGrade (Gc) ν₂)) :=
  letI : Module.Finite k (Tc) := finite_coevaluationAlgebra Λ RD highest dw
  headGFin (tensorProductGrade (Gc) ν₂) (wrapIdem_dividedIdem_mem_grade hP Λ RD highest dw) cutC
    (cutIdem_mem_grade hP Λ RD highest dw) (isIdempotentElem_wrapIdem_dividedIdem Λ RD highest dw)

omit [Fintype I] [DecidableEq I] in
/-- A red-ordered loading of `(μ, μ*)` whose last strand is black is a cut loading. -/
theorem not_hasLastRed_of_isLastBlack {ν : Multiset I} (t : Seq (stendhalWeight 2 ν))
    (h : IsLastBlack t) : ¬ HasLastRed (ℓ := 1) t := by
  obtain ⟨a, ha, hb⟩ := h
  intro hl
  have hpos : a = lastRedPosition 1 ν := by
    apply Fin.ext
    have hc : Multiset.card (stendhalWeight 2 ν) = Multiset.card ν + 2 := by
      simp [stendhalWeight]
    change a.val = Multiset.card ν + 1
    omega
  rw [HasLastRed, ← hpos] at hl
  rw [hl] at hb
  exact absurd hb (by simp)

/-- **`L_μ` is killed by the loadings with a black strand right of `μ*`** (Webster,
arXiv:1309.3796v3, Lemma 7.3: `Hom(P^κ, L_μ) = 0` for `κ(2) < 2ρ^∨(μ)`). -/
theorem coevaluationHead_smul_eq_zero_of_isLastBlack (t : Seq (stendhalWeight 2 ν₂))
    (ht : IsRedOrdered t) (h : IsLastBlack t)
    (x : (coevaluationHeadGFin hP Λ RD highest dw).carrier) :
    op (TensorProductAlgebra.mk Q (Λ₂) ν₂ (StendhalAlgebra.e t ht)) • x = 0 :=
  coevaluationHead_smul_cutIdem Q Λ RD highest dw
    ⟨⟨t, ht⟩, not_hasLastRed_of_isLastBlack t h⟩ x

end Head

section ClassFunctional

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₂) r i : ℤ) = (wt r).1 (R.coroot i))
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₂) ν)ᵐᵒᵖ]

set_option hygiene false in
local notation "cfL" =>
  classFunctional C hP hR (Λ₂) wt hwt ν₂ (coevaluationHeadGFin hP Λ RD highest dw)

/-- **The class functional of `L_μ` vanishes on the images of the `F_i`** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.5: `Hom(F_i P, L_λ) = 0` by Lemma 7.3). -/
theorem classFunctional_coevaluationHead_comp_F (i : I) :
    (cfL).comp (tensorRepresentation wt (QuantumGroup.F R (RatFunc.X : RatFunc ℚ) i)) = 0 :=
  classFunctional_comp_F_eq_zero C hP hR (Λ₂) wt hwt ν₂ _
    (coevaluationHead_smul_eq_zero_of_isLastBlack hP Λ RD highest dw) i

/-- **The class functional of `L_μ` is `K`-invariant** when the black content has the weight
`μ + μ*` of the two red strands. -/
theorem classFunctional_coevaluationHead_K
    (hν : ∑ r, (wt r).1 = R.rootSum (Multiset.toFinsupp ν₂)) (a : Z) (x : TensorSpace wt) :
    cfL (tensorRepresentation wt (QuantumGroup.K R (RatFunc.X : RatFunc ℚ) a) x) = cfL x :=
  classFunctional_K C hP hR (Λ₂) wt hwt ν₂ _ hν a x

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

/-- **Prop 7.5, invariance step, for `L_μ`** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.5: "`[L_λ]` is invariant"): when the black content has weight `μ + μ*`, the class
functional of `L_μ` is `c • (qtr_μ ∘ Φ)`, with `c` its value at `Φ⁻¹ (v_l ⊗ v_h)`.
Route hypothesis: the `U_q(g)`-equivariant identification `Φ : TensorSpace wt ≃ V_μ ⊗ V_{μ*}`
(`Φ`, `hΦ`; convention point (a), not constructed here). -/
theorem classFunctional_coevaluationHead_eq_smul_quantumTrace
    (hν : ∑ r, (wt r).1 = R.rootSum (Multiset.toFinsupp ν₂))
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x) :
    cfL = cfL (Φ.symm (TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hdom hm w hw hlong).1))) •
      (quantumTrace P hR μ weight hdom hm w hw hlong ∘ₗ Φ.toLinearMap) :=
  classFunctional_eq_smul_quantumTrace C hP hR (Λ₂) wt hwt P μ weight hdom hm w hw hlong Φ hΦ ν₂
    _ (coevaluationHead_smul_eq_zero_of_isLastBlack hP Λ RD highest dw) hν

end ClassFunctional

end Categorification.Stendhal.CupCap
