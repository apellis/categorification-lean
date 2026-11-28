/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadTraceNormalization
import Categorification.Algebra.Graded.FiniteResolution

/-!
# Finite projective resolutions of `L_μ` and the integral lattice

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.1,
Proposition 7.8 (a finite resolution of `L_μ` by standard modules, so finite projective
dimension), with Proposition 7.5 and Theorem 4.38.

A finite graded projective resolution `P_•` of `L_μ` over `(T^{μ,μ*})ᵒᵖ` exists exactly when the
underlying ungraded module has finite projective dimension
(`exists_resolution_coevaluationHead_of_hasProjectiveDimensionLT`, from
`GFin.exists_resolution_of_hasProjectiveDimensionLT`). Its class `Σ_j (-1)^j [P_j]` lies in the
projective lattice, which `η'` maps into the integral lattice `V_ℤ ⊗ V_ℤ` of tensor products of
the highest-weight lattices; and it maps to the coevaluation vector `c = [L_μ]`
(`coevaluationHead_class_eq_of_resolution`). Hence:

* `CupCap.coevaluationPairVector_mem_integralTensor_of_resolution`,
  `CupCap.coevaluationPairVector_mem_integralTensor_of_hasProjectiveDimensionLT`: **if `L_μ` has
  finite projective dimension, then `c` lies in the integral lattice `integralTensor`**.
* `CupCap.not_hasProjectiveDimensionLT_coevaluationHead`: the contrapositive, an obstruction.
  For `sl₂` and `μ = 2ϖ` the coefficient of `c` on `F v_h ⊗ F v_h` is a unit times `1/[2]`, so
  `c` is not integral and `L_{2ϖ}` has infinite projective dimension (hand computation, not
  formalized here); Webster's printed claim that the terms of the resolution of
  Proposition 7.8 are standard modules (of finite projective dimension) fails there.
* `CupCap.exists_blocksStandardization_coevaluationHead_traceShift_word_eq_orderedFactorwise`,
  `CupCap.exists_blocksStandardization_coevaluationHead_traceFunctional_word_eq_orderedFactorwise`:
  the trace half of Proposition 7.20 on standard classes with the resolution input replaced by
  finite projective dimension of `L_μ`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight CategoryTheory
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance resolutionLatticeInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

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

omit [FiniteDimensional Kf H] in
/-- **A finite graded projective resolution of `L_μ` from finite projective dimension**: if the
ungraded right module `L_μ` over `T^{μ,μ*}` has projective dimension `< n`, then it has a finite
resolution by finitely generated graded projective modules. -/
theorem exists_resolution_coevaluationHead_of_hasProjectiveDimensionLT (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of (Tᵒᵖ) (L₀).carrier) n) :
    ∃ Ps : List (GProj (𝒜₀)), Nonempty (GFin.Resolution (L₀) (Ps.map GProj.toGFin)) :=
  GFin.exists_resolution_of_hasProjectiveDimensionLT n (L₀)
    (hasProjectiveDimensionLT_of_ge _ n (n + 1) (Nat.le_succ n))

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₀) r i : ℤ) = (wt r).1 (R.coroot i))
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

include hΛ hRD match_weight hwt in
/-- **A finite graded projective resolution of `L_μ` forces the coevaluation vector to be
integral** (Webster, arXiv:1309.3796v3, Proposition 7.5 with Theorem 4.38): the class of a
finite resolution lies in the projective lattice, whose image is in the lattice `V_ℤ ⊗ V_ℤ`
(`integralTensor`), and it is `c = coevaluationPairVector`. -/
theorem coevaluationPairVector_mem_integralTensor_of_resolution
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin)) :
    coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁ ∈
      integralTensor wt := by
  rw [← coevaluationHead_class_eq_of_resolution hP Λ RD highest hΛ hRD P weight hweight
    match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ _
    (wrapPairEquiv_tensorRepresentation P weight hweight w hw hlong wt μ hm hwt₀ hwt₁)
    (wrapPairEquiv_wrapProjective hP Λ RD highest P weight hweight w hw hlong hR wt hwt μ hm
      hwt₀ hwt₁) _
    (quantumTrace_wrapPairEquiv_tensorCoproductEquiv P weight hweight w hw hlong hR wt μ hm
      hwt₀ hwt₁) r]
  exact Submodule.coe_mem _

include hΛ hRD match_weight hwt in
/-- **Finite projective dimension of `L_μ` forces the coevaluation vector to be integral**:
if `L_μ` has finite projective dimension over `T^{μ,μ*}`, then
`c = coevaluationPairVector` lies in `integralTensor`. -/
theorem coevaluationPairVector_mem_integralTensor_of_hasProjectiveDimensionLT
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of (Tᵒᵖ) (L₀).carrier) n) :
    coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁ ∈
      integralTensor wt := by
  obtain ⟨Ps, ⟨r⟩⟩ := exists_resolution_coevaluationHead_of_hasProjectiveDimensionLT hP Λ RD
    highest P weight w n h
  exact coevaluationPairVector_mem_integralTensor_of_resolution hP Λ RD highest hΛ hRD P weight
    hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ r

include hΛ hRD match_weight hwt in
/-- **An obstruction to finite projective dimension of `L_μ`**: if the coevaluation vector
`c = coevaluationPairVector` is not in the integral lattice `integralTensor`, then `L_μ` has
infinite projective dimension over `T^{μ,μ*}`, so it has no finite graded projective resolution.
-/
theorem not_hasProjectiveDimensionLT_coevaluationHead
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (hc : coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁ ∉
      integralTensor wt) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of (Tᵒᵖ) (L₀).carrier) n := fun h =>
  hc (coevaluationPairVector_mem_integralTensor_of_hasProjectiveDimensionLT hP Λ RD highest hΛ
    hRD P weight hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ n h)

end Head

section Trace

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
set_option hygiene false in
local notation "sgnT" => ((-1 : RatFunc ℚ) ^ QuantumDual.wordHeight dw₀ *
  (RatFunc.X : RatFunc ℚ) ^ (-coevaluationHeadShift C dw₀))
set_option hygiene false in
local notation "Tᵒᵖ" => (TensorProductAlgebra k Q (Λ₀) ν₀)ᵐᵒᵖ

include hΛc hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.20, trace half on standard classes, with the
trace shift, from finite projective dimension of `L_μ`**: the statement of
`blocksStandardization_coevaluationHead_traceShift_word_eq_orderedFactorwise` holds for some
finite graded projective resolution `P_•` of `L_μ`, given that `L_μ` has finite projective
dimension over `T^{μ,μ*}`.

**Route hypothesis**: `hpd`, finite projective dimension of `L_μ`. It forces the coevaluation
vector to be integral (`coevaluationPairVector_mem_integralTensor_of_hasProjectiveDimensionLT`),
which fails for `sl₂` and `μ = 2ϖ` (hand computation, not formalized); it is expected for
minuscule `μ`, and is not proved here for any `μ`. -/
theorem exists_blocksStandardization_coevaluationHead_traceShift_word_eq_orderedFactorwise
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwtL : ∀ r i, ((Λ₀) r i : ℤ) = ((wtL) r).1 (R.coroot i))
    (hwt₀ : (wtL) 0 = μ) (hwt₁ : (wtL) 1 = dualWeight P μ weight hweight hm red hred hlong)
    (x : TensorSpace wtX) (y : TensorSpace wtY)
    (n : ℕ) (hpd : HasProjectiveDimensionLT (ModuleCat.of (Tᵒᵖ) (L₀).carrier) n)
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
    ∃ Ps : List (GProj (𝒜₀)), Nonempty (GFin.Resolution (L₀) (Ps.map GProj.toGFin)) ∧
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
  obtain ⟨Ps, ⟨r⟩⟩ := exists_resolution_coevaluationHead_of_hasProjectiveDimensionLT hP Λc RD
    highest P weight red n hpd
  exact ⟨Ps, ⟨r⟩, blocksStandardization_coevaluationHead_traceShift_word_eq_orderedFactorwise hP
    Λc RD highest hΛc hRD P weight hweight match_weight red hred hlong hR μ hm θ γ wt hwtL hwt₀
    hwt₁ x y r Λm wtm h₁ h₄ X' Y' hhighestm hX' hY' hX'0 hY'0 w s ho hw⟩

include hΛc hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.20, trace half on standard classes, with `χ₀`
constructed, from finite projective dimension of `L_μ`**: the statement of
`blocksStandardization_coevaluationHead_traceFunctional_word_eq_orderedFactorwise` holds for
some finite graded projective resolution `P_•` of `L_μ`, given that `L_μ` has finite projective
dimension over `T^{μ,μ*}`.

**Route hypotheses**: `Φ`, `hΦ`, `hΦP`, `hcoev` as there, and `hpd`, finite projective dimension
of `L_μ` (false for `sl₂` and `μ = 2ϖ` by a hand computation with
`coevaluationPairVector_mem_integralTensor_of_hasProjectiveDimensionLT`; not proved here for
any `μ`). -/
theorem exists_blocksStandardization_coevaluationHead_traceFunctional_word_eq_orderedFactorwise
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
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
    (x : TensorSpace wtX) (c : TensorSpace wtL) (y : TensorSpace wtY)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wtL z)) =
      TensorPairing.orderedFactorwise hR wtL c z)
    (n : ℕ) (hpd : HasProjectiveDimensionLT (ModuleCat.of (Tᵒᵖ) (L₀).carrier) n)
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
    ∃ Ps : List (GProj (𝒜₀)), Nonempty (GFin.Resolution (L₀) (Ps.map GProj.toGFin)) ∧
      sgnT * rhomEuler hP Λc RD highest P weight red Ps (L₀) * integralLaurentEval (gdimPoly
        (Graded.idem (cutStandardGFin Λm (Gm) θ γ hP.klrSymm (X'.extTensor Y')).grading
        (TensorProductAlgebra.mk Q Λm (θ + γ) (StendhalAlgebra.e
          (Seq.cast (cutInputWeights_add θ γ) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wtm (tensorContractMiddle wt wtm h₁ h₄
        (traceFunctional hR wtL sgnT c)
        ((tensorSplit wt).symm (x ⊗ₜ (tensorSplit wtM).symm (c ⊗ₜ y))))
        (barOrdinaryWord w wtm) := by
  obtain ⟨Ps, ⟨r⟩⟩ := exists_resolution_coevaluationHead_of_hasProjectiveDimensionLT hP Λc RD
    highest P weight red n hpd
  exact ⟨Ps, ⟨r⟩, blocksStandardization_coevaluationHead_traceFunctional_word_eq_orderedFactorwise
    hP Λc RD highest hΛc hRD P weight hweight match_weight red hred hlong hR μ hm θ γ wt hwtL hwt₀
    hwt₁ Φ hΦ hΦP x c y hcoev r Λm wtm h₁ h₄ X' Y' hhighestm hX' hY' hX'0 hY'0 w s ho hw⟩

end Trace

end Categorification.Stendhal.CupCap
