/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.BlocksStandardTraceClass
import Categorification.Algebra.Graded.EulerCharacteristic

/-!
# The trace `𝕋_∅ = RHom(L_μ, -)` on classes

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Definition 7.18 at `λ = ∅` and Proposition 7.20 (trace half), with Proposition 7.5. At `λ = ∅`
the coevaluation bimodule `K^{(μ,μ*)}_∅` is `L_μ` itself, so Webster's trace is
`𝕋_∅ = RHom_{T^{μ,μ*}}(L_μ, -)(-s)[h]`. Its graded Euler characteristic on a finite-dimensional
module `N` is computed from a finite graded projective resolution `P_•` of `L_μ` as
`Σ_j (-1)^j gdim HOM(P_j, N)` (`CupCap.rhomEuler`).

* `CupCap.coevaluationHead_class_eq_of_resolution`: **the class of `L_μ` is `c`**: for every
  finite graded projective resolution `P_•` of `L_μ`, `η' (Σ_j (-1)^j [P_j]) = c`, where `c` is
  the vector of the input `hcoev` of the coevaluation half (`qtr_μ (Φ (Θ z)) = ⟨c, z⟩`).
* `CupCap.rhomEuler_coevaluationHead_eq_classFunctional`: `gdim RHom(L_μ, N) = [N](c)` (the class
  functional of `N` at `c`), and `= B([N], c)` when `N` has a finite projective resolution
  (`rhomEuler_coevaluationHead_eq_orderedForm`).
* `CupCap.rhomEuler_coevaluationHead_self_eq_quantumTrace`: **Proposition 7.5 at the object
  `L_μ` for `RHom(L_μ, -)`**: `gdim RHom(L_μ, L_μ) = qtr_μ (Φ c)` at `q = v`.
* `CupCap.traceFunctional`: the functional `φ_T(y) = \overline{σ B(y, c)}` on `V_{(μ,μ*)}`, with
  `σ = (-1)^h v^{-s}` the shift factor of `𝕋_∅`; `traceFunctional_class`: it is the map induced
  by `𝕋_∅` on classes (the class of a graded vector space being the conjugate of its graded
  dimension).
* `CupCap.hT₀_iff_traceFunctional`: the input `hT₀` of
  `blocksStandardization_coevaluationHead_trace_word_eq_orderedFactorwise`, with `χ₀` the graded
  Euler characteristic of `RHom(L_μ, L_μ)`, holds iff `φ_T (c) = qtr_μ (Φ c)`, iff
  `\overline{σ qtr_μ (Φ c)} = qtr_μ (Φ c)`.
* `CupCap.blocksStandardization_coevaluationHead_traceFunctional_word_eq_orderedFactorwise`:
  **Proposition 7.20, trace half on standard classes with `χ₀` constructed**: the word character
  of `S^λ(X' ⊠ Y') ⊗ 𝕋_∅(L_μ)` is the form against `(id ⊗ φ_T ⊗ id) z`, with no hypothesis on
  `χ₀`; the theorem with `qtr_μ ∘ Φ` in place of `φ_T` is the case `φ_T (c) = qtr_μ (Φ c)`.

The graded `𝕋` is not in the library (`quantumTraceFunctor` is the ungraded right adjoint); the
Euler characteristic is that of Webster's description `RHom(L_μ, -)` computed from a resolution.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance traceEulerInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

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

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₀) r i : ℤ) = (wt r).1 (R.coroot i))
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm w hw hlong))
set_option hygiene false in
local notation "η₀" => rightTensorModuleEquiv C hP hR (Λ₀) wt hwt
set_option hygiene false in
local notation "lof₀" => DirectSum.lof (LaurentPolynomial ℤ) _
  (rightTensorProjectiveGroup C hP (Λ₀)) ν₀
set_option hygiene false in
local notation "cf₀" => classFunctional C hP hR (Λ₀) wt hwt ν₀
set_option hygiene false in
local notation "qtr" => quantumTrace P hR μ weight hweight hm w hw hlong
set_option hygiene false in
local notation "sgnT" => ((-1 : RatFunc ℚ) ^ QuantumDual.wordHeight dw₀ *
  (RatFunc.X : RatFunc ℚ) ^ (-coevaluationHeadShift C dw₀))

/-- **The graded Euler characteristic of `RHom(M, N)`** computed from a list `Ps` of graded
projectives (a resolution of `M`): `Σ_j (-1)^j gdim HOM(P_j, N)` at `q = v`. -/
def rhomEuler (Ps : List (GProj (𝒜₀))) (N : GFin (𝒜₀)) : RatFunc ℚ :=
  altSum (Ps.map fun P' => integralLaurentEval (gdimPoly
    (homGrade (TensorProductAlgebra k Q (Λ₀) ν₀)ᵐᵒᵖ P'.grading N.grading)))

omit [FiniteDimensional Kf H]
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ] in
private theorem coe_altSum_eta (xs : List (DirectSum (Multiset I)
    (rightTensorProjectiveGroup C hP (Λ₀)))) :
    ((η₀ (altSum xs) : integralTensor wt) : TensorSpace wt) =
      altSum (xs.map fun x => (η₀ x : TensorSpace wt)) := by
  induction xs with
  | nil => rw [altSum_nil, map_zero, ZeroMemClass.coe_zero, List.map_nil, altSum_nil]
  | cons x xs ih => rw [altSum_cons, map_sub, Submodule.coe_sub, ih, List.map_cons, altSum_cons]

omit [FiniteDimensional Kf H] in
/-- The class functional of a module with a finite graded projective resolution `P_•` is the
form against `η' (Σ_j (-1)^j [P_j])` (Webster, arXiv:1309.3796v3, Theorem 4.38). -/
theorem classFunctional_eq_orderedForm_of_resolution {N : GFin (𝒜₀)} {Ps : List (GProj (𝒜₀))}
    (r : GFin.Resolution N (Ps.map GProj.toGFin)) :
    cf₀ N = TensorPairing.orderedForm hR wt (η₀ (altSum (Ps.map fun P' => lof₀ (K0.of P')))) := by
  rw [r.eq_altSum (cf₀) (fun e => classFunctional_congr C hP hR (Λ₀) wt hwt ν₀ e)
    (fun S => classFunctional_eq_of_shortExact C hP hR (Λ₀) wt hwt ν₀ S), coe_altSum_eta,
    map_altSum, List.map_map, List.map_map, List.map_map]
  exact congrArg altSum (List.map_congr_left fun P' _ =>
    classFunctional_projective C hP hR (Λ₀) wt hwt ν₀ P')

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ] in
/-- `hcoev` says that `c` represents `qtr_μ ∘ Φ` for Webster's ordered form. -/
theorem orderedForm_eq_quantumTrace_of_hcoev
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs)) (c : TensorSpace wt)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt c z) (y : TensorSpace wt) :
    TensorPairing.orderedForm hR wt c y = qtr (Φ y) := by
  change TensorPairing.orderedFactorwise hR wt c ((tensorCoproductEquiv hR wt).symm y) = _
  rw [← hcoev, LinearEquiv.apply_symm_apply]

include hΛ hRD match_weight in
/-- **The class of `L_μ` is the vector `c` of the coevaluation half** (Webster,
arXiv:1309.3796v3, Proposition 7.5 with Theorem 4.38): for a finite graded projective resolution
`P_•` of `L_μ`, `η' (Σ_j (-1)^j [P_j]) = c`, where `c` is any vector with
`qtr_μ (Φ (Θ z)) = ⟨c, z⟩_factorwise` (`hcoev`). The proof compares the class functional of
`L_μ`, which is `qtr_μ ∘ Φ` (`classFunctional_coevaluationHead_eq_quantumTrace_longest`), with the
form against the resolution class, and uses the nondegeneracy of the form
(Proposition 4.33). -/
theorem coevaluationHead_class_eq_of_resolution
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (η₀ (lof₀ (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1))
    (c : TensorSpace wt)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt c z)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin)) :
    ((η₀ (altSum (Ps.map fun P' => lof₀ (K0.of P'))) : integralTensor wt) : TensorSpace wt) =
      c := by
  have h₁ := classFunctional_eq_orderedForm_of_resolution hP Λ RD highest P weight w hR wt hwt r
  rw [classFunctional_coevaluationHead_eq_quantumTrace_longest hP Λ RD highest hΛ hRD P weight
    hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP] at h₁
  rw [← sub_eq_zero]
  refine (TensorPairing.orderedForm_nondegenerate hR wt).1 _ fun y => ?_
  rw [map_sub, LinearMap.sub_apply, ← h₁, LinearMap.comp_apply,
    orderedForm_eq_quantumTrace_of_hcoev P weight hweight w hw hlong hR wt μ hm Φ c hcoev,
    LinearEquiv.coe_coe, sub_self]

include hΛ hRD match_weight in
/-- **`gdim RHom(L_μ, N)` is the class functional of `N` at `c`**: for a finite graded projective
resolution `P_•` of `L_μ` and any finite-dimensional graded module `N`,
`Σ_j (-1)^j gdim HOM(P_j, N) = [N](c)` at `q = v`. -/
theorem rhomEuler_coevaluationHead_eq_classFunctional
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (η₀ (lof₀ (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1))
    (c : TensorSpace wt)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt c z)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin)) (N : GFin (𝒜₀)) :
    rhomEuler hP Λ RD highest P weight w Ps N =
      cf₀ N c := by
  rw [← coevaluationHead_class_eq_of_resolution hP Λ RD highest hΛ hRD P weight hweight
    match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP c hcoev r, coe_altSum_eta,
    map_altSum, List.map_map, List.map_map, rhomEuler]
  exact congrArg altSum (List.map_congr_left fun P' _ =>
    (classFunctional_of C hP hR (Λ₀) wt hwt ν₀ N P').symm)

include hΛ hRD match_weight in
/-- **`gdim RHom(L_μ, N) = B([N], c)`** for a module `N` with a finite graded projective
resolution `P'_•`, `[N] = η' (Σ_j (-1)^j [P'_j])`. -/
theorem rhomEuler_coevaluationHead_eq_orderedForm
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (η₀ (lof₀ (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1))
    (c : TensorSpace wt)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt c z)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin))
    {N : GFin (𝒜₀)} {Ps' : List (GProj (𝒜₀))} (r' : GFin.Resolution N (Ps'.map GProj.toGFin)) :
    rhomEuler hP Λ RD highest P weight w Ps N = TensorPairing.orderedForm hR wt
      (η₀ (altSum (Ps'.map fun P' => lof₀ (K0.of P')))) c := by
  rw [rhomEuler_coevaluationHead_eq_classFunctional hP Λ RD highest hΛ hRD P weight hweight
    match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP c hcoev r N,
    classFunctional_eq_orderedForm_of_resolution hP Λ RD highest P weight w hR wt hwt r']

include hΛ hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.5 at the object `L_μ`, for `RHom(L_μ, -)`**: the
graded Euler characteristic of `RHom(L_μ, L_μ)`, computed from any finite graded projective
resolution of `L_μ`, is `qtr_μ (Φ c)` at `q = v`, where `c = [L_μ]`
(`coevaluationHead_class_eq_of_resolution`). -/
theorem rhomEuler_coevaluationHead_self_eq_quantumTrace
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (η₀ (lof₀ (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1))
    (c : TensorSpace wt)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt c z)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin)) :
    rhomEuler hP Λ RD highest P weight w Ps (L₀) = qtr (Φ c) := by
  rw [rhomEuler_coevaluationHead_eq_classFunctional hP Λ RD highest hΛ hRD P weight hweight
    match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP c hcoev r (L₀),
    classFunctional_coevaluationHead_eq_quantumTrace_longest hP Λ RD highest hΛ hRD P weight
      hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP]
  rfl

omit [FiniteDimensional Kf H]
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ] in
private theorem bar_mul_orderedForm_smul (σ : RatFunc ℚ) (c : TensorSpace wt) (a : RatFunc ℚ)
    (y : TensorSpace wt) :
    RatFunc.bar (σ * TensorPairing.orderedForm hR wt (a • y) c) =
      a • RatFunc.bar (σ * TensorPairing.orderedForm hR wt y c) := by
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    map_mul]
  change _ * (RatFunc.bar (RatFunc.bar a) * _) = _
  rw [RatFunc.bar_bar]
  ring

omit [FiniteDimensional Kf H]
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ] in
/-- **The functional induced by `𝕋_∅` on classes**: `φ_T(y) = \overline{σ B(y, c)}`, linear in
`y` because the form is conjugate-linear in its first argument. With `σ = (-1)^h v^{-s}` the
shift factor of `𝕋_∅ = RHom(L_μ, -)(-s)[h]` and `c = [L_μ]`, it is the map of `𝕋_∅` on classes
(`traceFunctional_class`). -/
def traceFunctional (σ : RatFunc ℚ) (c : TensorSpace wt) :
    TensorSpace wt →ₗ[RatFunc ℚ] RatFunc ℚ where
  toFun y := RatFunc.bar (σ * TensorPairing.orderedForm hR wt y c)
  map_add' y y' := by rw [map_add, LinearMap.add_apply, mul_add, map_add]
  map_smul' a y := bar_mul_orderedForm_smul hR wt σ c a y

omit [FiniteDimensional Kf H]
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ] in
theorem traceFunctional_apply (σ : RatFunc ℚ) (c y : TensorSpace wt) :
    traceFunctional hR wt σ c y = RatFunc.bar (σ * TensorPairing.orderedForm hR wt y c) := rfl

include hΛ hRD match_weight in
/-- **`𝕋_∅` categorifies `φ_T`** (Webster, arXiv:1309.3796v3, Definition 7.18 at `λ = ∅`): for a
module `N` with a finite graded projective resolution, the class of the graded vector space
`RHom(L_μ, N)` with the shift factor `σ`, namely `\overline{σ gdim RHom(L_μ, N)}`, is
`φ_T [N]`. -/
theorem traceFunctional_class
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (η₀ (lof₀ (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1))
    (c : TensorSpace wt)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt c z)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin))
    (σ : RatFunc ℚ) {N : GFin (𝒜₀)} {Ps' : List (GProj (𝒜₀))}
    (r' : GFin.Resolution N (Ps'.map GProj.toGFin)) :
    RatFunc.bar (σ * rhomEuler hP Λ RD highest P weight w Ps N) =
      traceFunctional hR wt σ c (η₀ (altSum (Ps'.map fun P' => lof₀ (K0.of P')))) := by
  rw [rhomEuler_coevaluationHead_eq_orderedForm hP Λ RD highest hΛ hRD P weight hweight
    match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP c hcoev r r', traceFunctional_apply]

include hΛ hRD match_weight in
/-- **The input `hT₀` of the trace half, with `χ₀` constructed**: for `χ₀ = gdim RHom(L_μ, L_μ)`
(from any finite graded projective resolution of `L_μ`), `hT₀ : \overline{σ χ₀} = qtr_μ (Φ c)`
holds iff `φ_T (c) = qtr_μ (Φ c)`, iff `\overline{σ qtr_μ (Φ c)} = qtr_μ (Φ c)`. -/
theorem hT₀_iff_traceFunctional
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (Φ : TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt),
      Φ (tensorRepresentation wt u x) = u • Φ x)
    (hΦP : Φ (η₀ (lof₀ (K0.of (wrapProjective hP Λ RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm w hw hlong).1))
    (c : TensorSpace wt)
    (hcoev : ∀ z, qtr (Φ (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt c z)
    {Ps : List (GProj (𝒜₀))} (r : GFin.Resolution (L₀) (Ps.map GProj.toGFin))
    (σ : RatFunc ℚ) :
    (RatFunc.bar (σ * rhomEuler hP Λ RD highest P weight w Ps (L₀)) = qtr (Φ c) ↔
      traceFunctional hR wt σ c c = qtr (Φ c)) ∧
    (RatFunc.bar (σ * rhomEuler hP Λ RD highest P weight w Ps (L₀)) = qtr (Φ c) ↔
      RatFunc.bar (σ * qtr (Φ c)) = qtr (Φ c)) := by
  have h := rhomEuler_coevaluationHead_self_eq_quantumTrace hP Λ RD highest hΛ hRD P weight hweight
    match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ Φ hΦ hΦP c hcoev r
  rw [h, traceFunctional_apply,
    orderedForm_eq_quantumTrace_of_hcoev P weight hweight w hw hlong hR wt μ hm Φ c hcoev]
  exact ⟨Iff.rfl, Iff.rfl⟩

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
local notation "sgnT" => ((-1 : RatFunc ℚ) ^ QuantumDual.wordHeight dw₀ *
  (RatFunc.X : RatFunc ℚ) ^ (-coevaluationHeadShift C dw₀))
set_option hygiene false in
local notation "qtr" => quantumTrace P hR μ weight hweight hm red hred hlong

include hΛc hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.20, trace half on standard classes, with `χ₀`
constructed** (ordinary loadings). In the setting of
`blocksStandardization_coevaluationHead_trace_word_eq_orderedFactorwise` (whose coevaluation
half gives the class `z = tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))` of
`S^{λ⁺}(X ⊠ L_μ ⊠ Y)`), let `P_•` be a finite graded projective resolution of `L_μ` and
`χ₀ = gdim RHom(L_μ, L_μ)` its graded Euler characteristic (`rhomEuler`). Then the word
character of `S^λ(X' ⊠ Y') ⊗ 𝕋_∅(L_μ)`, i.e. `(-1)^h v^{-s} χ₀` times that of `S^λ(X' ⊠ Y')`,
is the form against `(id ⊗ φ_T ⊗ id) z`, where `φ_T = traceFunctional` is the map induced by
`𝕋_∅ = RHom(L_μ, -)(-s)[h]` on classes (`traceFunctional_class`). No hypothesis on `χ₀` is
needed: the input `hT₀` of the theorem stated with `qtr_μ ∘ Φ` is the equality
`φ_T (c) = qtr_μ (Φ c)` (`hT₀_iff_traceFunctional`).

**Route hypotheses**: `Φ`, `hΦ`, `hΦP`, `hcoev` as in the coevaluation half (all discharged for
`Φ = wrapPairEquiv`, `c = coevaluationPairVector`), and the resolution `r` of `L_μ` (finite
global dimension of `T^{μ,μ*}`). -/
theorem blocksStandardization_coevaluationHead_traceFunctional_word_eq_orderedFactorwise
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
    sgnT * rhomEuler hP Λc RD highest P weight red Ps (L₀) * integralLaurentEval (gdimPoly
      (Graded.idem (cutStandardGFin Λm (Gm) θ γ hP.klrSymm (X'.extTensor Y')).grading
        (TensorProductAlgebra.mk Q Λm (θ + γ) (StendhalAlgebra.e
          (Seq.cast (cutInputWeights_add θ γ) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wtm (tensorContractMiddle wt wtm h₁ h₄
        (traceFunctional hR wtL sgnT c)
        ((tensorSplit wt).symm (x ⊗ₜ (tensorSplit wtM).symm (c ⊗ₜ y))))
        (barOrdinaryWord w wtm) := by
  have hχ := traceFunctional_class hP Λc RD highest hΛc hRD P weight hweight match_weight red hred
    hlong hR wtL hwtL μ hm hwt₀ hwt₁ Φ hΦ hΦP c hcoev r sgnT r
  rw [coevaluationHead_class_eq_of_resolution hP Λc RD highest hΛc hRD P weight hweight
    match_weight red hred hlong hR wtL hwtL μ hm hwt₀ hwt₁ Φ hΦ hΦP c hcoev r] at hχ
  exact cutStandardization_word_mul_eq_orderedFactorwise_tensorContractMiddle Λm C hP θ γ wtm hR
    wt h₁ h₄ _ x c y _ hχ X' Y' hhighestm hX' hY' hX'0 hY'0 w s ho hw

end Trace

end Categorification.Stendhal.CupCap
