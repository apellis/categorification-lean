/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadNormalization
import Categorification.Algebra.Graded.DotModuleTensor

/-!
# The evaluation functor `- ⊗ L̇_μ` on classes

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.1,
Definition 7.4 and Proposition 7.5, evaluation half. Webster's evaluation functor
`𝔼^{λ*,λ}_∅ = - ⊗^L_{T} L̇_{λ*}` (Definition 7.4) tensors with the left module `L̇` obtained from
the right module `L` by the reflection anti-automorphism (§5.2, `DotModule`). Webster's proof of
Proposition 7.5: "`- ⊗ L̇_{λ*}` kills all modules of the form `F_i M`, so it gives an invariant
map, whose normalization we just need to check on one element: `P^{(0,2ρ^∨(λ))}_{i_{λ*}} ⊗ L_{λ*}
≅ k`, so we get `1` on `v_l ⊗ v_h`". This is the coevaluation argument read through the
identity

  `gdim (e(s) T ⊗_T Ṅ) = gdim (N e(s)) = gdim HOM(e(s) T, N)`

for the right sequence projectives `e(s) T` (the loading idempotents are fixed by the
reflection), which determine functionals on `V_λ` (`ext_rightSequence`):

* `FirstWeight.gdimPoly_rightSequence_tensorDot`: `gdim (e(s) T ⊗ Ṅ) = gdim (N e(s))`, for any
  number of red strands and any finite-dimensional graded right module `N`.
* `FirstWeight.classFunctional_rightSequence_eq_tensorDot`: the class functional of `N`
  (`[P] ↦ gdim HOM(P, N)`) is the functional `[P] ↦ gdim (P ⊗ Ṅ)` of `- ⊗ Ṅ` on right
  sequence projectives. The invariance (`classFunctional_comp_F_eq_zero`, `classFunctional_K`)
  and normalization steps of the coevaluation half therefore apply verbatim.
* `CupCap.tensorDot_coevaluationHead_rightSequence_eq_quantumTrace`: **Proposition 7.5,
  evaluation half**, for `L_{μ'}` the head of the wrap projective of the coevaluation word of a
  reduced expression of `w₀` for a dominant weight `μ'`, over two red strands of weights
  `(μ', μ'*)`: on every right sequence projective `P`,
  `gdim (P ⊗ L̇_{μ'}) = qtr_{μ'} (Φ [P])`, where `qtr_{μ'} : V_{μ'} ⊗ V_{μ'*} → ℚ(q)` is the
  invariant pairing normalized by `qtr_{μ'} (v_l ⊗ v_h) = 1`. Webster's evaluation
  `V_{λ*} ⊗ V_λ → ℚ(q)` is the case `μ' = λ*` (red strands `(λ*, λ**)`).

**Route hypotheses** (as in `CoevaluationHeadNormalization`, convention point (a), not
constructed here): the `U_q(g)`-equivariant identification `Φ : TensorSpace (μ', μ'*) ≃
V_{μ'} ⊗ V_{μ'*}` (`Φ`, `hΦ`) and `Φ [P⁰] = v_l ⊗ v_h` (`hΦP`).
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open KLR KLRAlgebra KLGamma Categorification.Graded QuantumGroup QuantumGroup.UDot
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF MulOpposite
open scoped RatFunc

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
local notation "LP" => LaurentPolynomial ℤ

variable {I : Type} {k Y : Type*} [DecidableEq I] [Field k] [AddCommGroup Y] [Finite I]
    {Q : I → I → MvPolynomial (Fin 2) k} (C : CartanDatum I) (hQ : IsRouquierQ C Q)
    {R : C.toLusztig.RootDatum Y} (hR : R.IsXRegular) {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ)
    (wt : Fin ℓ → Dom R) (hwt : ∀ r i, (Λ r i : ℤ) = (wt r).1 (R.coroot i))

set_option hygiene false in
local notation "G" =>
  stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2) (dotDegree C hQ)
set_option hygiene false in
local notation "𝒜" ν => oppositeGrade (tensorProductGrade G ν)

omit [Finite I] in
/-- **`gdim (e(s) T ⊗_T Ṅ) = gdim (N e(s))`** for a red-ordered loading `s`: tensoring the right
sequence projective with Webster's left module `Ṅ` (twist by horizontal reflection, which fixes
`e(s)`) cuts `N` by `e(s)`. -/
theorem gdimPoly_rightSequence_tensorDot (ν : Multiset I) (N : GFin (𝒜 ν))
    (s : Seq (stendhalWeight ℓ ν)) (hs : IsRedOrdered s) :
    gdimPoly (balancedGrading k (TensorProductAlgebra k Q Λ ν)
      (Graded.submodule (oppositeGrade (tensorProductGrade G ν))
        (leftIdeal (op (TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s hs)))))
      (dotGrading (tensorReflectionG C hQ Λ ν) N.grading)) =
      gdimPoly (idem N.grading (op (TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s hs)))) :=
  gdimPoly_ofIdempotent_dot (tensorReflectionG C hQ Λ ν)
    (congrArg op (isIdempotentElem_mk_e s hs)) (mk_e_mem_tensorProductGrade G ν s hs)
    (tensorReflection_e G (stendhalGradingDatum_degΨ_symm C hQ Λ) s hs) N.grading

variable [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ]

/-- **The class functional is the functional of `- ⊗ Ṅ`** on right sequence projectives
(Webster, arXiv:1309.3796v3, Definition 7.4 and proof of Proposition 7.5):
`classFunctional N (η' [e(s) T]) = gdim (e(s) T ⊗_T Ṅ)` at `q = v`. -/
theorem classFunctional_rightSequence_eq_tensorDot (ν : Multiset I) (N : GFin (𝒜 ν))
    (s : Seq (stendhalWeight ℓ ν)) (hs : IsRedOrdered s) :
    classFunctional C hQ hR Λ wt hwt ν N (rightTensorModuleEquiv C hQ hR Λ wt hwt
        (DirectSum.lof LP _ (rightTensorProjectiveGroup C hQ Λ) ν
          (K0.of (rightSequenceProj G s hs)))) =
      LusztigF.integralLaurentEval (gdimPoly (balancedGrading k (TensorProductAlgebra k Q Λ ν)
        (Graded.submodule (oppositeGrade (tensorProductGrade G ν))
          (leftIdeal (op (TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s hs)))))
        (dotGrading (tensorReflectionG C hQ Λ ν) N.grading))) := by
  rw [classFunctional_rightSequence, gdimPoly_rightSequence_tensorDot]

end Categorification.Stendhal.FirstWeight

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance evaluationHeadClassInst : NeZero (RatFunc.X : RatFunc ℚ) :=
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
local notation "ν₀" => (expandDiv dw₀ : Multiset I)
set_option hygiene false in
local notation "Λ₀" => coevaluationLabels Λ RD highest ν₀
set_option hygiene false in
local notation "G₀" =>
  stendhalGradingDatum (Λ₀) hP.gradingDatum (fun i => C.dot i i / 2 : I → ℤ) (dotDegree C hP)

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₀) r i : ℤ) = (wt r).1 (R.coroot i))
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm w hw hlong))

include hΛ hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.5, evaluation half** (`- ⊗ L̇` categorifies the
evaluation). Let `w` be a reduced expression of `w₀` (finite Weyl group), `μ` a dominant weight,
and `L_μ` the head of the wrap projective of the coevaluation word of `w` for `μ` (Definition
7.1, Lemma 7.3), over two red strands of weights `(μ, μ*)` (`hwt₀`, `hwt₁`). Then for every
red-ordered loading `s` of the black content of `L_μ`,

  `gdim (e(s) T ⊗_T L̇_μ) = qtr_μ (Φ [e(s) T])`   (at `q = v`),

where `qtr_μ : V_μ ⊗ V_{μ*} → ℚ(q)` is the invariant pairing with `qtr_μ (v_l ⊗ v_h) = 1`. The
right sequence projectives determine functionals on `V_{(μ, μ*)}` (`ext_rightSequence`), so this
says that the functor `- ⊗ L̇_μ` induces `qtr_μ ∘ Φ` on Grothendieck groups. Webster's
evaluation `𝔼^{λ*,λ}_∅ = - ⊗ L̇_{λ*}` is the case `μ = λ*`: red strands `(λ*, λ**)` and the
invariant pairing `V_{λ*} ⊗ V_{λ**} → ℚ(q)` normalized on `v_l ⊗ v_h`, as in Webster's proof.

**Route hypotheses** (convention point (a), not constructed here): `Φ`, `hΦ`, `hΦP` as in
`classFunctional_coevaluationHead_eq_quantumTrace_longest`. -/
theorem tensorDot_coevaluationHead_rightSequence_eq_quantumTrace
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (rightTensorModuleEquiv C hP hR (Λ₀) wt hwt (DirectSum.lof (LaurentPolynomial ℤ) _
        (rightTensorProjectiveGroup C hP (Λ₀)) ν₀
        (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1))
    (s : Seq (stendhalWeight 2 ν₀)) (hs : IsRedOrdered s) :
    LusztigF.integralLaurentEval (gdimPoly (balancedGrading k (TensorProductAlgebra k Q (Λ₀) ν₀)
        (Graded.submodule (oppositeGrade (tensorProductGrade (G₀) ν₀))
          (leftIdeal (op (TensorProductAlgebra.mk Q (Λ₀) ν₀ (StendhalAlgebra.e s hs)))))
        (dotGrading (tensorReflectionG C hP (Λ₀) ν₀)
          (coevaluationHeadGFin hP Λ RD highest dw₀).grading))) =
      quantumTrace P hR μ weight hweight hm w hw hlong
        (Φ (rightTensorModuleEquiv C hP hR (Λ₀) wt hwt (DirectSum.lof (LaurentPolynomial ℤ) _
          (rightTensorProjectiveGroup C hP (Λ₀)) ν₀ (K0.of (rightSequenceProj (G₀) s hs))))) := by
  rw [← classFunctional_rightSequence_eq_tensorDot C hP hR (Λ₀) wt hwt]
  exact LinearMap.congr_fun (classFunctional_coevaluationHead_eq_quantumTrace_longest hP Λ RD
    highest hΛ hRD P weight hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP) _

end Categorification.Stendhal.CupCap
