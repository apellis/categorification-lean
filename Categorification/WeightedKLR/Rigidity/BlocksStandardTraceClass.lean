/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.BlocksStandardCoevaluationClass
import Categorification.WeightedKLR.Rigidity.CupCapGradedCoefficient
import Categorification.WeightedKLR.Rigidity.QuantumCoevaluationScalar

/-!
# The trace half of Proposition 7.20 on standard classes

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Proposition 7.20, the statement that `𝕋^{λ⁺}_λ = RHom(coe, -)` categorifies
`id ⊗ qtr_μ ⊗ id`. Webster's proof computes `𝕋` on the partial standardizations
`S^{λ;μ,μ*}(Z ⊠ N)` by the second half of Lemma 7.19,
`𝕋 S^{λ;μ,μ*}(Z ⊠ N) ≅ S^λ(Z ⊗ 𝕋_∅ N)`, with `𝕋_∅ = 𝕋^{(μ,μ*)}_∅`, and then uses that `𝕋_∅`
categorifies the quantum trace (Proposition 7.5, evaluation half). This file carries out that
class computation at ordinary loadings (word characters, which determine classes by Webster's
Theorem 4.38).

* `FirstWeight.tensorContractMiddle φ`: `id ⊗ φ ⊗ id` from `V_{λ_1…λ_a} ⊗ V_{mid} ⊗ V_{rest}` to
  `V_{λ_1…λ_a} ⊗ V_{rest}`, through the splittings `tensorSplit` (right-associated, as for the
  three-block standardization `blocksStandardGFin`);
  `tensorContractMiddle_tensorSplit_symm`: on `x ⊗ (c ⊗ y)` it is `φ(c) (x ⊗ y)`.
* `FirstWeight.cutStandardization_word_mul_eq_orderedFactorwise_tensorContractMiddle`: if the
  word characters of `X` and `Y` are the forms against `x` and `y`, and `χ` is a scalar with
  `χ̄ = φ(c)`, then `χ` times the word character of `𝕊(X ⊠ Y)` is the form against
  `(id ⊗ φ ⊗ id)(x ⊗ (c ⊗ y))`.
* `CupCap.blocksStandardization_coevaluationHead_trace_word_eq_orderedFactorwise`:
  **Proposition 7.20, trace half on standard classes** for `N = L_μ`, together with the
  coevaluation half (`blocksStandardization_coevaluationHead_word_eq_orderedFactorwise`) under
  the same route hypotheses: the class of `S^{λ;μ,μ*}(X ⊠ L_μ ⊠ Y)` is
  `z = tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))`, and the class of
  `S^λ(X' ⊠ Y') ⊗ 𝕋_∅(L_μ)` (Webster's value of `𝕋` on it, Lemma 7.19), with the grading
  shift `(-s)[h]` of `𝕋`, is `(id ⊗ qtr_μ ⊗ id) z`.

**Route inputs of the trace half** (named in the docstrings, not constructed here): the second
half of Lemma 7.19 (`𝕋 S_+(Z ⊠ N) ≅ S(Z ⊗ 𝕋_∅ N)`, open: graded `𝕋` is not in the library), and
the evaluation half of Proposition 7.5 at the object `L_μ`, in the form
`[𝕋_∅(L_μ)] = qtr_μ [L_μ]` (`hT₀`), where `[L_μ] = c` is the class of `L_μ` (`hcoev`, through
`classFunctional_projective`, Theorem 4.38). The library has the evaluation half for
`- ⊗ L̇_μ` on right sequence projectives
(`tensorDot_coevaluationHead_rightSequence_eq_quantumTrace`); `hT₀` needs in addition
`𝕋_∅ ≅ - ⊗^L L̇_μ` and a finite projective resolution of `L_μ`.

Classes of finite-dimensional modules are vectors `c` with `classFunctional = B(c, -)`; the form
is conjugate-linear in `c`, so the class of a graded vector space of graded dimension `χ` at
`q = v` is `χ̄`, and the class of the shift `M(t)` is `v^{-t} [M]` (`classFunctional_shift`).
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open KLR KLRAlgebra Categorification.Graded QuantumGroup KL2 LieLean LieLean.QuantumGroup
open LieLean.QuantumGroup.GrandLoop LusztigF
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Contract

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y} {a m n : ℕ} (wtP : Fin (a + (m + n)) → Dom R) (wt : Fin (a + n) → Dom R)
  (h₁ : ∀ i : Fin a, wtP (Fin.castAdd (m + n) i) = wt (Fin.castAdd n i))
  (h₄ : ∀ i : Fin n, wtP (Fin.natAdd a (Fin.natAdd m i)) = wt (Fin.natAdd a i))

local notation "𝕂" => RatFunc ℚ

/-- **`id ⊗ φ ⊗ id`**: contraction of the middle block `λ_{a+1}…λ_{a+m}` of
`V_{λ_1…λ_a} ⊗ (V_{λ_{a+1}…λ_{a+m}} ⊗ V_{rest})` against `φ`, landing in
`V_{λ_1…λ_a} ⊗ V_{rest}` (the outer factors relabelled by `h₁`, `h₄`). -/
def tensorContractMiddle
    (φ : TensorSpace (fun i : Fin m => wtP (Fin.natAdd a (Fin.castAdd n i))) →ₗ[𝕂] 𝕂) :
    TensorSpace wtP →ₗ[𝕂] TensorSpace wt :=
  (tensorSplit wt).symm.toLinearMap ∘ₗ
    TensorProduct.map (tensorCongr (funext h₁)).toLinearMap
      ((tensorCongr (funext h₄)).toLinearMap ∘ₗ (TensorProduct.lid 𝕂 _).toLinearMap ∘ₗ
        LinearMap.rTensor _ φ ∘ₗ
        (tensorSplit (fun i : Fin (m + n) => wtP (Fin.natAdd a i))).toLinearMap) ∘ₗ
    (tensorSplit wtP).toLinearMap

/-- `(id ⊗ φ ⊗ id) (x ⊗ (c ⊗ y)) = φ(c) (x ⊗ y)`. -/
theorem tensorContractMiddle_tensorSplit_symm
    (φ : TensorSpace (fun i : Fin m => wtP (Fin.natAdd a (Fin.castAdd n i))) →ₗ[𝕂] 𝕂)
    (x : TensorSpace (fun i : Fin a => wtP (Fin.castAdd (m + n) i)))
    (c : TensorSpace (fun i : Fin m => wtP (Fin.natAdd a (Fin.castAdd n i))))
    (y : TensorSpace (fun i : Fin n => wtP (Fin.natAdd a (Fin.natAdd m i)))) :
    tensorContractMiddle wtP wt h₁ h₄ φ ((tensorSplit wtP).symm
        (x ⊗ₜ (tensorSplit (fun i : Fin (m + n) => wtP (Fin.natAdd a i))).symm (c ⊗ₜ y))) =
      φ c • (tensorSplit wt).symm (tensorCongr (funext h₁) x ⊗ₜ tensorCongr (funext h₄) y) := by
  simp only [tensorContractMiddle, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, map_smul, TensorProduct.tmul_smul]

end Contract

section Standard

universe w
variable {I : Type} [DecidableEq I] {k : Type w} [Field k] {a b : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (a + (b + 1)) → I →₀ ℕ) (C : CartanDatum I)
  (hQ : IsRouquierQ C Q) (θ β : Multiset I)

local notation "G" => stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hQ)
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (b + 1)))
  (stendhalWeight a θ)
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (b + 1) β)

variable {Y' : Type*} [AddCommGroup Y'] {R : C.toLusztig.RootDatum Y'}
  (wt : Fin (a + (b + 1)) → Dom R)
local notation "L" => RatFunc ℚ
local notation "wtL" => fun j : Fin a => wt (Fin.castAdd (b + 1) j)
local notation "wtR" => fun j : Fin (b + 1) => wt (Fin.natAdd a j)

/-- **The class of `𝕊(X ⊠ Y) ⊗ V` is the contraction of `x ⊗ c ⊗ y`** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.20, trace half): let `wtP` be the weights of
`λ⁺ = (λ_1…λ_a; λ_{a+1}…λ_{a+m}; λ_{a+m+1}…)`, whose outer blocks are the weights `wt` of `λ`
(`h₁`, `h₄`). If the word characters of `X` and `Y` are the componentwise forms against `x` and
`y` (relabelled), and `χ` is a scalar whose conjugate is `φ(c)` (`hχ`: the class of a graded
vector space of graded dimension `χ` is `φ(c)`), then `χ` times the word character of `𝕊(X ⊠ Y)`
is the componentwise form against `(id ⊗ φ ⊗ id) (tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y)))`.
-/
theorem cutStandardization_word_mul_eq_orderedFactorwise_tensorContractMiddle [Finite I]
    (hR : R.IsXRegular) {m : ℕ} (wtP : Fin (a + (m + (b + 1))) → Dom R)
    (h₁ : ∀ i : Fin a, wtP (Fin.castAdd (m + (b + 1)) i) = wt (Fin.castAdd (b + 1) i))
    (h₄ : ∀ i : Fin (b + 1), wtP (Fin.natAdd a (Fin.natAdd m i)) = wt (Fin.natAdd a i))
    (φ : TensorSpace (fun i : Fin m => wtP (Fin.natAdd a (Fin.castAdd (b + 1) i))) →ₗ[L] L)
    (x : TensorSpace (fun i : Fin a => wtP (Fin.castAdd (m + (b + 1)) i)))
    (c : TensorSpace (fun i : Fin m => wtP (Fin.natAdd a (Fin.castAdd (b + 1) i))))
    (y : TensorSpace (fun i : Fin (b + 1) => wtP (Fin.natAdd a (Fin.natAdd m i))))
    (χ : L) (hχ : RatFunc.bar χ = φ c)
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ G) θ))
    (Y : GFin (tensorProductGrade (cutSuffixGrading Λ G) β))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtL (tensorCongr (funext h₁) x)
          (barOrdinaryWord p wtL))
    (hY : ∀ (q : TensorWord I (b + 1)) (t : Seq δ),
      List.ofFn t.1 = (expandDiv q.blocks).map (Sum.map id (Fin.natAdd a)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading (cutSuffixProjection Q Λ β (e t)))) =
        TensorPairing.orderedFactorwise hR wtR (tensorCongr (funext h₄) y)
          (barOrdinaryWord q wtR))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtL (tensorCongr (funext h₁) x)
        (barOrdinaryWord p wtL) = 0)
    (hY0 : ∀ q : TensorWord I (b + 1), q.content.toMultiset ≠ β →
      TensorPairing.orderedFactorwise hR wtR (tensorCongr (funext h₄) y)
        (barOrdinaryWord q wtR) = 0)
    (w : TensorWord I (a + (b + 1))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    χ * integralLaurentEval (gdimPoly (Graded.idem
      (cutStandardGFin Λ G θ β hQ.klrSymm (X.extTensor Y)).grading
      (TensorProductAlgebra.mk Q Λ (θ + β) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ β) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wt (tensorContractMiddle wtP wt h₁ h₄ φ
        ((tensorSplit wtP).symm (x ⊗ₜ
          (tensorSplit (fun i : Fin (m + (b + 1)) => wtP (Fin.natAdd a i))).symm (c ⊗ₜ y))))
        (barOrdinaryWord w wt) := by
  rw [tensorContractMiddle_tensorSplit_symm, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    ← cutStandardization_word_eq_orderedFactorwise Λ C hQ θ β wt hR X Y highest _ _ hX hY hX0
      hY0 w s ho hw, ← hχ, smul_eq_mul]
  simp only [RingHom.coe_coe, RatFunc.bar_bar]

end Standard

end Categorification.Stendhal.FirstWeight

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance blocksTraceInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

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
local notation "G" => stendhalGradingDatum Λ hP.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hP)
set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (b + 1))))
  (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (2 + (b + 1)) (ν₀ + γ))
set_option hygiene false in
local notation "δ₁" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd 2))
  (stendhalWeight (b + 1) γ)
set_option hygiene false in
local notation "wtX" => fun j : Fin a => wt (Fin.castAdd (2 + (b + 1)) j)
set_option hygiene false in
local notation "wtM" => fun j : Fin (2 + (b + 1)) => wt (Fin.natAdd a j)
set_option hygiene false in
local notation "wtL" => fun j : Fin 2 => wt (Fin.natAdd a (Fin.castAdd (b + 1) j))
set_option hygiene false in
local notation "wtY" => fun j : Fin (b + 1) => wt (Fin.natAdd a (Fin.natAdd 2 j))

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
local notation "sgnT" => ((-1 : RatFunc ℚ) ^ QuantumDual.wordHeight dw₀ *
  (RatFunc.X : RatFunc ℚ) ^ (-coevaluationHeadShift C dw₀))

include hΛc hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.20, trace half on standard classes**
(`𝕋^{λ⁺}_λ` categorifies `id ⊗ qtr_μ ⊗ id`, at ordinary loadings), together with the
coevaluation half on the same standard module. Let `λ⁺ = (λ_1…λ_a; μ, μ*; λ_{a+3}…)` (weights
`wt`, labels `Λ`, `hΛ`, `hwt₀`, `hwt₁`) and `λ = (λ_1…λ_a; λ_{a+3}…)` (weights `wtm`, labels `Λm`;
`h₁`, `h₄`), with `b + 1 ≥ 1` red strands after the pair. Let `L_μ` be the head of the wrap
projective of the coevaluation word of a reduced expression of `w₀` (Lemma 7.3).

1. (Coevaluation half, `blocksStandardization_coevaluationHead_word_eq_orderedFactorwise`.) The
   class of `Z = S^{λ⁺}(X ⊠ L̇_μ ⊠ Y)` is `z = tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))`.
2. (Trace half.) Let `X'`, `Y'` be modules over the blocks of `λ` with the classes `x`, `y`
   (relabelled). By Lemma 7.19 (second half) `𝕋 Z ≅ S^λ(X' ⊠ Y') ⊗ 𝕋_∅(L_μ)` when `X' = X`,
   `Y' = Y`, where `𝕋 = RHom(coe, -)(-s)[h]` with the shift inverse to that of the graded
   coevaluation functor at `L_μ`: `s = 2⟨μ, ρ⟩ + ⟨d⟩` (`coevaluationHeadShift`; Webster prints
   `(2⟨λ, ρ⟩)[-2ρ^∨(λ)]`, where the index must be the inserted weight `μ`) and
   `h = 2ρ^∨(μ)` (`QuantumDual.wordHeight` of the divided coevaluation word). If `χ₀` is the
   graded Euler characteristic of `RHom_{T^{μ,μ*}}(L_μ, L_μ)` at `q = v`, the word character of
   `𝕋 Z` is `(-1)^h v^{-s} χ₀` times that of `S^λ(X' ⊠ Y')`, and it is the form against
   `(id ⊗ qtr_μ ⊗ id) z` (`tensorContractMiddle` with `qtr_μ ∘ Φ`).

**Route hypotheses.** `Φ`, `hΦ`, `hΦP` (Proposition 7.5, convention point (a)) and `hcoev`
(`c` represents `qtr_μ ∘ Φ` through the comparison of the two coproducts, so that `c` is the
class of `L_μ`) are those of the coevaluation half. `hT₀` is the evaluation half of
Proposition 7.5 at the object `L_μ` for Webster's trace `𝕋_∅ = 𝕋^{(μ,μ*)}_∅` with its shift:
`[𝕋_∅(L_μ)] = qtr_μ [L_μ]`, the class of the graded vector space being the conjugate of its
graded dimension. The isomorphism of Lemma 7.19 (second half) is not stated: graded `𝕋` is not
in the library, and part 2 computes the class of its value `S^λ(X' ⊠ Y') ⊗ 𝕋_∅(L_μ)`. Only the
product `(-1)^h v^{-s} χ₀` enters the proof (through `hT₀`); its split into the shift and `χ₀`
records Webster's normalization and has not been checked against a graded `𝕋` (in particular
the direction of the library's grading shift relative to Webster's `(s)` is part of `hT₀`). -/
theorem blocksStandardization_coevaluationHead_trace_word_eq_orderedFactorwise
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hΛ : (Λ ∘ Fin.natAdd a) ∘ Fin.castAdd (b + 1) = Λ₀)
    (hwtL : ∀ r i, ((Λ₀) r i : ℤ) = ((wtL) r).1 (R.coroot i))
    (hwt₀ : (wtL) 0 = μ) (hwt₁ : (wtL) 1 = dualWeight P μ weight hweight hm red hred hlong)
    (Φ : TensorSpace wtL ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (z : TensorSpace wtL),
      Φ (tensorRepresentation wtL u z) = u • Φ z)
    (hΦP : Φ (rightTensorModuleEquiv C hP hR (Λ₀) wtL hwtL (DirectSum.lof (LaurentPolynomial ℤ) _
        (rightTensorProjectiveGroup C hP (Λ₀)) (expandDiv dw₀)
        (K0.of (wrapProjective hP Λc RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight red ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm red hred hlong).1))
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ (G)) θ))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) γ))
    (hhighest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtX) (c : TensorSpace wtL) (y : TensorSpace wtY)
    (hcoev : ∀ z, quantumTrace P hR μ weight hweight hm red hred hlong
        (Φ (tensorCoproductEquiv hR wtL z)) = TensorPairing.orderedFactorwise hR wtL c z)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (2 + (b + 1)))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX))
    (hY : ∀ (p : TensorWord I (b + 1)) (t : Seq δ₁),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.natAdd 2)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading
        (cutSuffixProjection Q (Λ ∘ Fin.natAdd a) γ (e t)))) =
        TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX) = 0)
    (hY0 : ∀ p : TensorWord I (b + 1), p.content.toMultiset ≠ γ →
      TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY) = 0)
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
    (χ₀ : RatFunc ℚ)
    (hT₀ : RatFunc.bar (sgnT * χ₀) = quantumTrace P hR μ weight hweight hm red hred hlong (Φ c)) :
    (∀ (w : TensorWord I (a + (2 + (b + 1)))) (s : Seq (α + δ)) (ho : IsRedOrdered s),
      List.ofFn s.1 = expandDiv w.blocks →
      integralLaurentEval (gdimPoly (Graded.idem
        (blocksStandardGFin hP.klrSymm Λ (G) θ ν₀ γ X
          (middleDotGFin Λ C hP ν₀ (Λ₀) hΛ (coevaluationHeadGFin hP Λc RD highest dw₀)) Y).grading
        (TensorProductAlgebra.mk Q Λ (θ + (ν₀ + γ)) (StendhalAlgebra.e
          (Seq.cast (cutInputWeights_add θ (ν₀ + γ)) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
        TensorPairing.orderedFactorwise hR wt ((tensorSplit wt).symm
          (x ⊗ₜ (tensorSplit wtM).symm (c ⊗ₜ y))) (barOrdinaryWord w wt)) ∧
    (∀ (w : TensorWord I (a + (b + 1))) (s : Seq (αm + δm)) (ho : IsRedOrdered s),
      List.ofFn s.1 = expandDiv w.blocks →
      sgnT * χ₀ * integralLaurentEval (gdimPoly (Graded.idem
        (cutStandardGFin Λm (Gm) θ γ hP.klrSymm (X'.extTensor Y')).grading
        (TensorProductAlgebra.mk Q Λm (θ + γ) (StendhalAlgebra.e
          (Seq.cast (cutInputWeights_add θ γ) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
        TensorPairing.orderedFactorwise hR wtm (tensorContractMiddle wt wtm h₁ h₄
          ((quantumTrace P hR μ weight hweight hm red hred hlong).comp Φ.toLinearMap)
          ((tensorSplit wt).symm (x ⊗ₜ (tensorSplit wtM).symm (c ⊗ₜ y))))
          (barOrdinaryWord w wtm)) :=
  ⟨fun w s ho hw => blocksStandardization_coevaluationHead_word_eq_orderedFactorwise hP Λc RD
      highest hΛc hRD P weight hweight match_weight red hred hlong hR μ hm Λ θ γ wt hΛ hwtL hwt₀
      hwt₁ Φ hΦ hΦP X Y hhighest x c y hcoev hX hY hX0 hY0 w s ho hw,
    fun w s ho hw => cutStandardization_word_mul_eq_orderedFactorwise_tensorContractMiddle Λm C hP
      θ γ wtm hR wt h₁ h₄ _ x c y _ hT₀ X' Y' hhighestm hX' hY' hX'0 hY'0 w s ho hw⟩

end Categorification.Stendhal.CupCap
