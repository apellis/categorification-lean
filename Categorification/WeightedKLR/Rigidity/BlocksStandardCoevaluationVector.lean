/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.BlocksStandardCoevaluationClass
import Categorification.WeightedKLR.Rigidity.WrapProjectiveClass
import Categorification.WeightedKLR.Rigidity.QuantumCoevaluationTranspose

/-!
# The coevaluation vector in the class of `𝕊^{λ;μ,μ*}(S^κ ⊠ L_μ)`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof
of Proposition 7.20, with the identification of Proposition 7.5 (§7.1) constructed: the class
functional `qtr_μ ∘ Φ` of `L_μ`, read through the comparison `tensorCoproductEquiv` of the two
coproducts, is the componentwise form against a multiple of the coevaluation vector
`coev_μ(1) ∈ V_μ ⊗ V_{μ*}`.

* `QuantumDual.quantumTrace_quasiRAct_tensorBar`: `qtr_μ (Θ (ψ ⊗ ψ) t) = \overline{qtr_μ (t)}`
  (the functional `\overline{qtr_μ ∘ Θ (ψ ⊗ ψ)}` is invariant and takes the value `1` at
  `v_l ⊗ v_h`).
* `QuantumDual.correctedForm_coevaluationElement_left`: `⟨coev_μ(1), t⟩ = \overline{a⁻¹}
  qtr_μ (t)` for the two-factor form of Proposition 4.33, `Θ(v_l^{μ*}) = a v_h^μ`; this is
  the transpose identity `correctedForm_coevaluationElement` with `coev_μ(1)` in the other
  argument.
* `CupCap.coevaluationPairVector`: `c = v^a a · coev_μ(1)` in `TensorSpace (μ, μ*)`, for
  `a = divAngle2 C d` the divided-power shift of the wrap projective (`wrapPairEquiv`).
* `CupCap.quantumTrace_wrapPairEquiv_tensorCoproductEquiv`: the input `hcoev` of the Proposition
  7.20 class identity, `qtr_μ (Φ (Θ z)) = ⟨c, z⟩_factorwise` for `Φ = wrapPairEquiv`.
* `CupCap.blocksStandardization_coevaluationHead_word_eq_orderedFactorwise_coevaluationVector`:
  the class identity of Proposition 7.20 at ordinary loadings with `Φ`, `hΦ`, `hΦP` and `hcoev`
  discharged.

The argument is ours; Webster does not spell out these identities.
-/

noncomputable section

namespace Categorification.Stendhal.QuantumDual

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open scoped TensorProduct

local notation "vQ" => (RatFunc.X : RatFunc ℚ)
local notation "𝕂" => RatFunc ℚ
local instance : NeZero vQ := ⟨RatFunc.X_ne_zero⟩

section Head

variable {I Y : Type*} [Finite I] [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y} (hR : R.IsXRegular) (Λ₁ Λ₂ : Dom R)

local notation "V" => fun w : Dom R => IrreducibleModule R vQ (Subtype.val w)
local notation "b" => tensorBar hR Λ₁ Λ₂
local notation "Θ" => quasiRAct (M₁ := V Λ₁) (isPlusLocallyNilpotent_hw Λ₂)
local notation "act" => TensorModule.act R vQ (V Λ₁) (V Λ₂)

/-- `Θ ∘ (ψ ⊗ ψ)` is `barHom`-semilinear for the action of `U` through the coproduct. -/
theorem quasiRAct_tensorBar_act (u : QuantumGroup R vQ) (z : V Λ₁ ⊗[𝕂] V Λ₂) :
    Θ (b (act u z)) = act (barHom R u) (Θ (b z)) := by
  have e : ∀ y, Θ (b y) = b (TensorPairing.websterTheta hR Λ₁ Λ₂ y) := fun y =>
    (tensorBar_tensorBar hR Λ₁ Λ₂ _).symm
  rw [e, e, TensorPairing.websterTheta_act]
  set W := TensorPairing.websterTheta hR Λ₁ Λ₂ z
  calc b (TensorModule.actPair R vQ (V Λ₁) (V Λ₂) (barComul R u) W) =
        TensorModule.actPair R vQ (V Λ₁) (V Λ₂) (barTensor R (barComul R u)) (b W) :=
        barPair_actPair _ _ _ _ _ _
    _ = act (barHom R u) (b W) := by rw [barTensor_barComul]; rfl

end Head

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
local notation "Θq" => quasiRAct (M₁ := Vμ) (isPlusLocallyNilpotent_hw μs)
local notation "bb" => tensorBar hR μ μs
local notation "qtr" => quantumTrace P hR μ weight hdom hm w hw hlong
local notation "mk" => TensorModule.mk Vμ Vμs

/-- The functional `t ↦ \overline{qtr_μ (Θ (ψ ⊗ ψ) t)}` on `V_μ ⊗ V_{μ*}`. -/
private def barTraceFunctional : TensorModule 𝕂 Vμ Vμs →ₗ[𝕂] 𝕂 where
  toFun t := RatFunc.bar (qtr (mk (Θq (bb ((mk).symm t)))))
  map_add' s t := by simp only [map_add]
  map_smul' c t := by
    rw [map_smul, tensorBar_smul, map_smul, map_smul, map_smul, smul_eq_mul, map_mul,
      RatFunc.bar_bar, RingHom.id_apply, smul_eq_mul]

omit [Finite (P.weylGroup Δ.isGeneralizedCartan_cartanMatrix)] in
/-- **`qtr_μ` is bar-invariant under Lusztig's involution `Θ ∘ (ψ ⊗ ψ)`** of `V_μ ⊗ V_{μ*}`
([Lus] 24.3.2): `qtr_μ (Θ (ψ ⊗ ψ) t) = \overline{qtr_μ (t)}`. -/
theorem quantumTrace_quasiRAct_tensorBar (t : Vμ ⊗[𝕂] Vμs) :
    qtr (mk (Θq (bb t))) = RatFunc.bar (qtr (mk t)) := by
  have hinv : ∀ (u : QuantumGroup R vQ) (s : TensorModule 𝕂 Vμ Vμs),
      barTraceFunctional P hR μ weight hdom hm w hw hlong (u • s) =
        counit R vQ u * barTraceFunctional P hR μ weight hdom hm w hw hlong s := by
    intro u s
    obtain ⟨s, rfl⟩ := (mk).surjective s
    change RatFunc.bar (qtr (mk (Θq (bb ((mk).symm (u • mk s)))))) =
      _ * RatFunc.bar (qtr (mk (Θq (bb ((mk).symm (mk s))))))
    rw [TensorModule.smul_mk, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      quasiRAct_tensorBar_act, ← TensorModule.smul_mk, quantumTrace_smul, counit_barHom, map_mul,
      RatFunc.bar_bar]
  have hl : hwBar hR μ (lowestVector P μ weight w) = lowestVector P μ weight w :=
    Stendhal.bar_dividedLoweringWord μ hR _
  have hb : bb (lowestVector P μ weight w ⊗ₜ IrreducibleModule.hwv R vQ μs.1) =
      lowestVector P μ weight w ⊗ₜ IrreducibleModule.hwv R vQ μs.1 := by
    rw [tensorBar_tmul, hl, hwBar_hwv]
  have hΘ : Θq (lowestVector P μ weight w ⊗ₜ IrreducibleModule.hwv R vQ μs.1) =
      lowestVector P μ weight w ⊗ₜ IrreducibleModule.hwv R vQ μs.1 := by
    have h := TensorPairing.websterTheta_append_highest hR μ μs (lowestVector P μ weight w)
    rw [websterTheta_eq, hb] at h
    rw [← tensorBar_tensorBar hR μ μs (Θq _), h, hb]
  have hval : barTraceFunctional P hR μ weight hdom hm w hw hlong
      (mk (lowestVector P μ weight w ⊗ₜ IrreducibleModule.hwv R vQ μs.1)) = 1 := by
    change RatFunc.bar (qtr (mk (Θq (bb ((mk).symm (mk _)))))) = 1
    rw [LinearEquiv.symm_apply_apply, hb, hΘ, quantumTrace_lowest_hwv, map_one]
  have h := LinearMap.congr_fun (eq_smul_quantumTrace_of_invariant P hR μ weight hdom hm w hw hlong
    _ hinv) (mk t)
  rw [hval, one_smul] at h
  change RatFunc.bar (qtr (mk (Θq (bb ((mk).symm (mk t)))))) = qtr (mk t) at h
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← h, RatFunc.bar_bar]


/-- The tensor product of the Shapovalov forms pairs `coev_μ(1)` with `t` to `a⁻¹ qtr_μ (t)`. -/
private theorem tensorForm_coevaluationElement_left (t : Vμ ⊗[𝕂] Vμs) :
    ((IrreducibleModule.form μ.1 hR hvn_ratFunc).tmul
      (IrreducibleModule.form μs.1 hR hvn_ratFunc)) C t = (aμ)⁻¹ * qtr (mk t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, hs, ht, map_add, map_add, mul_add]
  | tmul x y =>
    rw [← tensorForm_coevaluationElement P hR μ weight hdom hm w hw hlong x y]
    generalize C = z
    induction z using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht, map_add]
    | tmul a b =>
      simp only [LinearMap.BilinForm.tmul, LinearMap.BilinForm.tensorDistrib_tmul,
        TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', smul_eq_mul]
      rw [IrreducibleModule.form_comm _ _ _ a, IrreducibleModule.form_comm _ _ _ b, mul_comm]

/-- **`coev_μ(1)` in the first argument of Webster's two-factor form**:
`⟨coev_μ(1), t⟩ = \overline{a⁻¹} qtr_μ (t)` for the repaired form of Proposition 4.33
(quasi-R intertwiner on the second argument), `Θ(v_l^{μ*}) = a v_h^μ`. -/
theorem correctedForm_coevaluationElement_left (t : Vμ ⊗[𝕂] Vμs) :
    TensorPairing.correctedForm hR μ μs C t = RatFunc.bar (aμ)⁻¹ * qtr (mk t) := by
  change RatFunc.bar (((IrreducibleModule.form μ.1 hR hvn_ratFunc).tmul
      (IrreducibleModule.form μs.1 hR hvn_ratFunc)) C (bb (bb (Θq (bb t))))) = _
  rw [tensorBar_tensorBar, tensorForm_coevaluationElement_left, map_mul,
    quantumTrace_quasiRAct_tensorBar, RatFunc.bar_bar, map_inv₀]

/-- `correctedForm_coevaluationElement_left` for two factors whose weights are equal to `μ`,
`μ*`. -/
theorem correctedForm_coevaluationElement_left_facCongr {Λ₁ Λ₂ : Dom R} (e₁ : Λ₁ = μ)
    (e₂ : Λ₂ = μs) (t : IrreducibleModule R vQ Λ₁.1 ⊗[𝕂] IrreducibleModule R vQ Λ₂.1) :
    TensorPairing.correctedForm hR Λ₁ Λ₂
        (TensorProduct.map (FirstWeight.facCongr e₁.symm).toLinearMap
          (FirstWeight.facCongr e₂.symm).toLinearMap C) t =
      RatFunc.bar (aμ)⁻¹ * qtr (mk (TensorProduct.map (FirstWeight.facCongr e₁).toLinearMap
        (FirstWeight.facCongr e₂).toLinearMap t)) := by
  subst Λ₁ Λ₂
  change TensorPairing.correctedForm hR _ _ (TensorProduct.map LinearMap.id LinearMap.id C) t =
    _ * qtr (mk (TensorProduct.map LinearMap.id LinearMap.id t))
  rw [TensorProduct.map_id, LinearMap.id_apply, LinearMap.id_apply]
  exact correctedForm_coevaluationElement_left P hR _ weight hdom hm w hw hlong t

end Coevaluation

end Categorification.Stendhal.QuantumDual

namespace Categorification.Stendhal.FirstWeight

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop
open scoped TensorProduct

local notation "𝕂" => RatFunc ℚ
local notation "𝕍" => (RatFunc.X : RatFunc ℚ)
local instance : NeZero 𝕍 := ⟨RatFunc.X_ne_zero⟩

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y]
  {C : Categorification.QuantumGroup.CartanDatum I} {R : C.toLusztig.RootDatum Y}

/-- The two splittings of a two-factor tensor product agree. -/
theorem orderedBinaryEquiv_eq_tensorPair [Finite I] (wt : Fin 2 → Dom R) :
    TensorPairing.orderedBinaryEquiv wt = tensorPair wt := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
    TensorPairing.orderedBinaryEquiv_tprod, tensorPair_tprod]

theorem tensorPairModuleEquiv_apply (wt : Fin 2 → Dom R) {a b : Dom R} (h₀ : wt 0 = a)
    (h₁ : wt 1 = b) (y : TensorSpace wt) :
    tensorPairModuleEquiv wt h₀ h₁ y = TensorModule.mk _ _ (TensorProduct.map
      (facCongr h₀).toLinearMap (facCongr h₁).toLinearMap (tensorPair wt y)) := by
  subst h₀ h₁
  change _ = TensorModule.mk _ _ (TensorProduct.map LinearMap.id LinearMap.id _)
  rw [TensorProduct.map_id, LinearMap.id_apply]
  rfl

end Categorification.Stendhal.FirstWeight

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance coevaluationVectorInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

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

set_option hygiene false in
local notation "a₀" =>
  divAngle2 C (coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix)
    weight w)

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (μ : Dom R)
  (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm w hw hlong))
set_option hygiene false in
local notation "aμ" => dualLowestScalar P hR μ weight hweight hm w hw hlong

/-- **The coevaluation vector with Webster's normalization**, `c = v^a a · coev_μ(1)` in
`TensorSpace (μ, μ*)`, where `Θ(v_l^{μ*}) = a v_h^μ` (`dualLowestScalar`, equal to
`(-1)^{2ρ^∨(μ)} v^{-2⟨μ,ρ⟩}` by `dualLowestScalar_eq_webster`) and `v^a`, `a = divAngle2 C d`,
is the normalization of `Φ = wrapPairEquiv`. -/
def coevaluationPairVector (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) : TensorSpace wt :=
  ((RatFunc.X : RatFunc ℚ) ^ (a₀) * aμ) • (tensorPair wt).symm (TensorProduct.map
    (facCongr hwt₀.symm).toLinearMap (facCongr hwt₁.symm).toLinearMap
    ((TensorModule.mk (Vμ) (Vμs)).symm (coevaluationElement P hR μ weight hweight hm w hw hlong)))

/-- **`qtr_μ ∘ Φ` is Webster's form against the coevaluation vector**: for the ordered form of
Proposition 4.33 on `V_μ ⊗ V_{μ*}`, `⟨c, y⟩ = qtr_μ (Φ y)` for `Φ = wrapPairEquiv` and
`c = coevaluationPairVector` (Webster, arXiv:1309.3796v3, proofs of Propositions 7.5 and 7.20). -/
theorem orderedForm_coevaluationPairVector (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) (y : TensorSpace wt) :
    TensorPairing.orderedForm hR wt (coevaluationPairVector P weight hweight w hw hlong hR wt μ hm
      hwt₀ hwt₁) y =
      quantumTrace P hR μ weight hweight hm w hw hlong
        (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁ y) := by
  have ha := dualLowestScalar_ne_zero P hR μ weight hweight hm w hw hlong
  rw [TensorPairing.orderedForm_binary, orderedBinaryEquiv_eq_tensorPair, coevaluationPairVector,
    map_smul, TensorPairing.correctedForm_smul_left, LinearEquiv.apply_symm_apply,
    correctedForm_coevaluationElement_left_facCongr P hR μ weight hweight hm w hw hlong hwt₀ hwt₁,
    wrapPairEquiv_apply, map_smul, tensorPairModuleEquiv_apply, smul_eq_mul, map_mul, map_zpow₀,
    RatFunc.bar_X, inv_zpow', map_inv₀, ← mul_assoc, mul_assoc _ (RatFunc.bar aμ),
    mul_inv_cancel₀ ((map_ne_zero RatFunc.bar).2 ha), mul_one]

/-- **The input `hcoev` of Proposition 7.20** (Webster, arXiv:1309.3796v3, §7.3): through the
comparison `Θ = tensorCoproductEquiv` of the two coproducts, `qtr_μ ∘ Φ` is the componentwise
form against the coevaluation vector, `qtr_μ (Φ (Θ z)) = ⟨c, z⟩_factorwise`. -/
theorem quantumTrace_wrapPairEquiv_tensorCoproductEquiv (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) (z : TensorSpace wt) :
    quantumTrace P hR μ weight hweight hm w hw hlong
        (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁
          (tensorCoproductEquiv hR wt z)) =
      TensorPairing.orderedFactorwise hR wt
        (coevaluationPairVector P weight hweight w hw hlong hR wt μ hm hwt₀ hwt₁) z := by
  rw [← orderedForm_coevaluationPairVector]
  unfold TensorPairing.orderedForm
  rw [LinearMap.compl₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end Pair

end Categorification.Stendhal.CupCap

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance blocksCoevaluationVectorInst : NeZero (RatFunc.X : RatFunc ℚ) :=
  ⟨RatFunc.X_ne_zero⟩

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

include hΛc hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.20, class identity of
`S^{λ;μ,μ*}(S^κ ⊠ L_μ)`**, with the identification of Proposition 7.5 and the coevaluation
transposition constructed: in `blocksStandardization_coevaluationHead_word_eq_orderedFactorwise`
take `Φ = wrapPairEquiv` (`v^{-a}` times the natural identification, so that `Φ [P⁰] = v_l ⊗ v_h`
for the unshifted wrap projective) and `c = coevaluationPairVector = v^a a · coev_μ(1)`,
`Θ(v_l^{μ*}) = a v_h^μ`, `a = (-1)^{2ρ^∨(μ)} v^{-2⟨μ,ρ⟩}` (`dualLowestScalar_eq_webster`).
If the word characters of `X` and `Y` are the componentwise forms against `x` and `y`, the word
character of `𝕊(X ⊠ L̇_μ ⊠ Y)` is the componentwise form against `x ⊗ c ⊗ y`: the class of
`L_μ` enters as the coevaluation vector, as in Webster's `(id ⊗ coev_μ ⊗ id)[S^κ]`. -/
theorem blocksStandardization_coevaluationHead_word_eq_orderedFactorwise_coevaluationVector
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hΛ : (Λ ∘ Fin.natAdd a) ∘ Fin.castAdd (b + 1) = Λ₀)
    (hwtL : ∀ r i, ((Λ₀) r i : ℤ) = ((wtL) r).1 (R.coroot i))
    (hwt₀ : (wtL) 0 = μ) (hwt₁ : (wtL) 1 = dualWeight P μ weight hweight hm red hred hlong)
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ (G)) θ))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) γ))
    (hhighest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtX) (y : TensorSpace wtY)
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
    (w : TensorWord I (a + (2 + (b + 1)))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (blocksStandardGFin hP.klrSymm Λ (G) θ ν₀ γ X
        (middleDotGFin Λ C hP ν₀ (Λ₀) hΛ (coevaluationHeadGFin hP Λc RD highest dw₀)) Y).grading
      (TensorProductAlgebra.mk Q Λ (θ + (ν₀ + γ)) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ (ν₀ + γ)) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wt ((tensorSplit wt).symm
        (x ⊗ₜ (tensorSplit wtM).symm
          (coevaluationPairVector P weight hweight red hred hlong hR (wtL) μ hm hwt₀ hwt₁ ⊗ₜ y)))
        (barOrdinaryWord w wt) :=
  blocksStandardization_coevaluationHead_word_eq_orderedFactorwise hP Λc RD highest hΛc hRD P
    weight hweight match_weight red hred hlong hR μ hm Λ θ γ wt hΛ hwtL hwt₀ hwt₁
    (wrapPairEquiv P weight hweight red hred hlong (wtL) μ hm hwt₀ hwt₁)
    (wrapPairEquiv_tensorRepresentation P weight hweight red hred hlong (wtL) μ hm hwt₀ hwt₁)
    (wrapPairEquiv_wrapProjective hP Λc RD highest P weight hweight red hred hlong hR (wtL) hwtL μ
      hm hwt₀ hwt₁) X Y hhighest x
    (coevaluationPairVector P weight hweight red hred hlong hR (wtL) μ hm hwt₀ hwt₁) y
    (quantumTrace_wrapPairEquiv_tensorCoproductEquiv P weight hweight red hred hlong hR (wtL) μ hm
      hwt₀ hwt₁) hX hY hX0 hY0 w s ho hw

end Categorification.Stendhal.CupCap
