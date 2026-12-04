/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutFirstRed
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMackeyPass
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutResTensorHom
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonLinear

/-!
# The trace mate on the suffix of a leading Mackey generator

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19. Evaluate the Hom form
of the exchange map on a standardization unit acted on by a suffix shuffle, and
on the reflected cap generator at the first tail red. The result acts on the plus
standardization unit by the remaining suffix crossings, the red crossings and the
window passage, with one inverse coefficient from (7.27) for each outgoing strand.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

/- Library-suggestion triggers are computed for every theorem when a module is written. For
the statements of this chain (deeply nested dependent types) that computation takes many minutes
per theorem, so declarations with a `CupCap` name component are kept out of premise selection.
This affects only suggestion tools, not elaboration or checking. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "CupCap"

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA MulOpposite InductionAlong TensorRepresented DG
open scoped TensorProduct DG.TensorProductOver.RightAction

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower

universe u

private def endCornerUnitEquiv {k : Type*} {R V : Type u} [CommRing k] [Ring R]
    [AddCommGroup V] [Module k V] {ψ : R →ₙ+* Module.End k V} {ε : Module.End k V}
    {hcomm : ∀ r, ε * ψ r = ψ r * ε} {hone : ψ 1 * ε = ε} (u : kˣ) :
    EndCornerPart ψ ε hcomm hone ≃ₗ[R] EndCornerPart ψ ε hcomm hone := by
  let e : V ≃ₗ[k] V := LinearEquiv.smulOfUnit u
  have he (v : V) : ε (e v) = e (ε v) := by
    change ε ((u : k) • v) = (u : k) • ε v
    exact ε.map_smul (u : k) v
  have hi (v : V) : ε (e.symm v) = e.symm (ε v) := by
    change ε (((u⁻¹ : kˣ) : k) • v) = ((u⁻¹ : kˣ) : k) • ε v
    exact ε.map_smul ((u⁻¹ : kˣ) : k) v
  exact
    { toFun := fun x => EndCornerPart.mk (e x.val) ((he x.val).trans (congrArg e x.prop))
      invFun := fun x =>
        EndCornerPart.mk (e.symm x.val) ((hi x.val).trans (congrArg e.symm x.prop))
      left_inv := fun x => EndCornerPart.ext (e.symm_apply_apply x.val)
      right_inv := fun x => EndCornerPart.ext (e.apply_symm_apply x.val)
      map_add' := fun x y => EndCornerPart.ext (e.map_add x.val y.val)
      map_smul' := fun r x => EndCornerPart.ext ((ψ r).map_smul (u : k) x.val).symm }

private theorem cutLayerIndexCast_mk {I k : Type*} [DecidableEq I] [CommRing k]
    {a r : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
    {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
    {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
    [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]
    {n n' c : ℕ} (hn : n = n') (x : CutStandard Q Λ θ β N)
    (hx : x ∈ cutMackeyFilt Q Λ θ β N n c)
    (hx' : x ∈ cutMackeyFilt Q Λ θ β N n' c) :
    cutLayerIndexCast Q Λ θ β N hn c (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨x, hx'⟩ := by
  subst n'
  rfl

variable {I k : Type} [DecidableEq I] [Field k] {ℓ j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

open Classical in
/-- The inverse cup scalars for the outgoing part of the leading cut datum
give a unit for a whole loading in the trace square of Webster v3, Lemma 7.19. -/
def leadingTraceRescale (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))
    (s : Seq (stendhalWeight ℓ (θ + γ))) : kˣ :=
  if hs : PrefixInFirstBlock j hj θ s then
    ((cutLeadingQuad j hj θ γ s hs).1.γ.map
      (Sum.elim (fun i => (hκ i).unit⁻¹) (fun _ => 1))).prod
  else 1

/-- The field scalar underlying the loading unit is the product over the
outgoing weight, as in the first-red passage calculation. -/
theorem leadingTraceRescale_val (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hs : PrefixInFirstBlock j hj θ s) :
    (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k) =
      ((cutLeadingQuad j hj θ γ s hs).1.γ.map
        (Sum.elim (fun i => Ring.inverse (cupScalar Q ν₀ i)) (fun _ => 1))).prod := by
  rw [leadingTraceRescale, dite_eq_left hs]
  change Units.coeHom k (_ : kˣ) = _
  rw [map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  exact Multiset.map_congr rfl fun x _ => by
    rcases x with i | i
    · change (↑((hκ i).unit⁻¹) : k) = Ring.inverse (cupScalar Q ν₀ i)
      exact (Ring.inverse_unit (hκ i).unit).symm.trans
        (congrArg Ring.inverse (hκ i).unit_spec)
    · rfl

set_option hygiene false in
local notation "Dc" => cutFactorAlgebra Q (cutLabels j hj Λ) θ γ
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "m" => Multiset.card (stendhalWeight ℓ (θ + γ))
set_option hygiene false in
local notation "windowWidth" => Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Rp" =>
  KLRAlgebra k (stendhalQ Q (plusLabels Λ Λc j hj)) (stendhalWeight (ℓ + 2) ((θ + γ) + ν₀))
set_option hygiene false in
local notation "E" s:max =>
  KLRAlgebra.eSum (stendhalQ Q (plusLabels Λ Λc j hj))
    (insertSet (j := j) (hj := hj) (ν₀ := ν₀) s (midPos j s) (midPos_le j s))
set_option hygiene false in
local notation "C" => midCross j hj Q Λ Λc (θ + γ) ν₀
set_option hygiene false in
local notation "botp" => botMap k Q Λ Λc j hj (θ + γ) ν₀
set_option hygiene false in
local notation "mkp" => TensorProductAlgebra.mk Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "top" => tensorOfKLR Q Λ (θ + γ)

variable (hQ : KLRSymm Q) (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

set_option hygiene false in
local notation "Lc" => CapCoef Q Λc ν₀ L'
set_option hygiene false in
local notation "Kb" => KappaKb j hj Q Λ Λc θ γ ν₀ L'
set_option hygiene false in
local notation "Sb" => KappaS j hj Q Λ θ γ hQ
set_option hygiene false in
local notation "Spb" => KappaSp j hj Q Λ Λc θ γ ν₀ hQ
set_option hygiene false in
local notation "U" y:max v:max =>
  kSrcUnit j hj Q Λ Λc θ γ ν₀ Dc hQ L'
    (show BlocksOneStepInput Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
      (PlusInput Q Λ Λc j hj θ ν₀ γ (MidSpect (k := k) Dc L')) from midSpectTmul (k := k) y v)

variable {hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : Lc), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0}
  (hR : MidKLRRel j hj Q Λ Λc (θ + γ) ν₀ Lc hL)
  (hP : PullOff k Q Λc ν₀ Lc) (hPL : PullOffLeft k Q Λc ν₀ Lc)
  (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))

set_option hygiene false in
local notation "κc" => (kappaCut j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ).toAddMonoidHom
set_option hygiene false in
local notation "hκc" => kappaCut_smul j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ
set_option hygiene false in
local notation "hκcr" => kappaCut_op_smul j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
private theorem midKLRAct_ψw_tmul (σ : List ℕ) (Z : Rp) (v : Lc) :
    midKLRAct hR (ψw σ) (Ind.tmul (midGen j hj Q Λ Λc (θ + γ) ν₀ (botp Z)) v) =
      Ind.tmul (midGen j hj Q Λ Λc (θ + γ) ν₀ (botp ((σ.map C).prod * Z))) v := by
  induction σ with
  | nil => simp only [ψw_nil, map_one, Module.End.one_apply, List.map_nil, List.prod_nil, one_mul]
  | cons q σ ih =>
    rw [ψw_cons, map_mul, Module.End.mul_apply, ih, midKLRAct_ψ, midEnd_tmul_midGen Lc hL,
      ← map_mul, List.map_cons, List.prod_cons, mul_assoc]

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
private theorem midCapModelEquiv_at_firstRed (s : Seq (stendhalWeight ℓ (θ + γ))) (v : Lc) :
    ofMidBimod Lc hL hR (midCapModelEquiv hP hPL hκ hR (capElt 1 s (midCPos j s) v 1)) =
      Ind.tmul (midGen j hj Q Λ Λc (θ + γ) ν₀ (botp (E s))) v := by
  rw [capElt_one_one_mid, midCapModelEquiv_mk]
  change midCapImage Lc (s, midCPos j s) v = _
  rw [midCapImage_of_le s (midCPos j s) v le_rfl]
  change midCapScalar j Q ν₀ s (midPos j s) •
    Ind.tmul (midGen j hj Q Λ Λc (θ + γ) ν₀ (botp (midCapBot j hj Q Λ Λc ν₀ s (midPos j s) le_rfl))) v = _
  rw [midCapScalar_self, one_smul, midCapBot, Nat.sub_self, passU_zero, mul_one,
    (KLRAlgebra.eSum_idem _).eq]

/-- On a unit of partial standardization, the inverse cup comparison evaluates the
factored suffix at the cap generator in loading `s`. All three crossing factors
act on the coefficient in the Stendhal quotient of the plus algebra. -/
theorem kPsiLift_suffix_firstRed (s : Seq (stendhalWeight ℓ (θ + γ))) (ρ : List ℕ) (d p : ℕ)
    (hpos : p = midPos j s) (hρ : ∀ q ∈ ρ, p < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, (wordProd m ρ.reverse • s).lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a))
    (y : Dc) (v : L') :
    kPsiLift Dc hQ hR hP hPL hκ
        (top (ψw (ρ ++ List.range' p d)) • kCutUnit j hj Q Λ θ γ Dc hQ y)
        (capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v)) =
      mkp (botp ((∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
        (E s * ψw (List.map (· + windowWidth) ρ) * (ψw (List.range' (p + windowWidth) d) * ψw (blockPassWord p d windowWidth))))) • U y v := by
  let u : KCutSrc j hj Q Λ Λc θ γ ν₀ Dc hQ L' := U y v
  rw [kPsiLift_smul]
  change cutStandardLift Q (cutLabels j hj Λ) θ γ (kCapFamily Dc hQ hR hP hPL hκ)
    (isCutInputHom_kCapFamily Dc hQ hR hP hPL hκ)
    (cutStandardUnit Q (cutLabels j hj Λ) θ γ Dc y) _ = _
  rw [cutStandardLift_unit]
  let σ := ρ ++ List.range' p d
  let r : CapTilde k Q Λ Λc j hj (θ + γ) ν₀ Lc :=
    capElt 1 s (midCPos j s) (toCapCoef v) 1
  let w : Rp := (∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
    (E s * ψw (List.map (· + windowWidth) ρ) *
      (ψw (List.range' (p + windowWidth) d) * ψw (blockPassWord p d windowWidth)))
  change kCapLin Dc hQ hR hP hPL hκ y
    (op (top (ψw σ)) • toRefl r) = mkp (botp w) • u
  refine (kCapLin_op_mk_smul Dc hQ hR hP hPL hκ y (ψw σ) r).trans ?_
  have hr : ofMidBimod Lc hL hR (midCapModelEquiv hP hPL hκ hR r) =
      Ind.tmul (midGen j hj Q Λ Λc (θ + γ) ν₀ (botp (E s))) (toCapCoef v) :=
    midCapModelEquiv_at_firstRed L' hR hP hPL hκ s (toCapCoef v)
  rw [hr, hflip_ψw, midKLRAct_ψw_tmul L' hR]
  exact (kModelMap_tmul_midGen Dc hQ y ((σ.reverse.map C).prod * E s) (toCapCoef v)).trans
    (congrArg (fun z : Rp => mkp (botp z) • u)
      (hflip_midCross_suffix_firstRed_pass ρ d p s hpos hρ i hb hi))

private abbrev plusFactorNonAssocSemiring : NonAssocSemiring PF := Semiring.toNonAssocSemiring

attribute [local instance high] plusFactorNonAssocSemiring

private abbrev plusFactorSemiring : Semiring PF := Ring.toSemiring

attribute [local instance high] plusFactorSemiring

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
private theorem window_smul_capCoe_unit (s : Seq (stendhalWeight ℓ (θ + γ))) (v : L') :
    windowHomAt j hj Q Λ Λc θ γ ν₀ s (redOrderedKLR k Q Λc ν₀) •
      toReflectedCap ((capCoeEquiv hR hP hPL hκ).symm
        (Ind.tmul (unitGen (capCoeOp k Q Λ Λc j hj (θ + γ) ν₀)) (toCapCoef v))) =
      capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v) := by
  rw [smul_toReflectedCap]
  apply congrArg toReflectedCap
  apply (capCoeEquiv hR hP hPL hκ).injective
  rw [map_smul, LinearEquiv.apply_symm_apply, Ind.smul_tmul]
  change Ind.tmul _ _ = midModelQuotEquiv Lc (midBimodQuotEquiv hL hR
    (capModelQuotEquiv hP hPL hκ hR (Submodule.Quotient.mk (capElt 1 s (midCPos j s) (toCapCoef v) 1))))
  rw [capModelQuotEquiv_mk, midBimodQuotEquiv_mk, midModelQuotEquiv_mk,
    midCapModelEquiv_at_firstRed L' hR hP hPL hκ, indQuotHom_tmul]
  apply congrArg (fun z => Ind.tmul z (toCapCoef v))
  apply Subtype.ext
  change tensorFlipRingEquiv (Q := Q) (Λ := plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
      (windowHomAt j hj Q Λ Λc θ γ ν₀ s (redOrderedKLR k Q Λc ν₀)) *
      op (mkp (midStendhal j hj Q Λ Λc (θ + γ) ν₀ 1)) =
    op (mkp (midStendhal j hj Q Λ Λc (θ + γ) ν₀ 1 * botp (E s)))
  rw [windowHomAt_apply, tensorFlipRingEquiv_tensorOfKLR_insertMap, hflip_redOrderedKLR]
  change op (mkp (botp (insertMap (j := j) (hj := hj) Q Λ Λc s (midPos j s) (midPos_le j s)
      (redOrderedKLR k Q Λc ν₀)))) * _ = _
  rw [botMap_insertMap_redOrderedKLR, ← op_mul, map_mul]

set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "Kσ" => ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ Lc
set_option hygiene false in
local notation "PTE" X:max => plusTensorEquiv (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
/-- The component at a loading of the cap Hom adjunction evaluates an actual reflected
cap generator there. In the induced quotient this generator is the image of the
unit generator under the single-loading window idempotent. -/
theorem capHomPlusPiEquiv_capGen (X : Type) [AddCommGroup X] [Module PF X]
    (f : Kσ →ₗ[Tp] DG.TensorProductOver PF Spb X) (s : Seq (stendhalWeight ℓ (θ + γ))) (v : L') :
    (capHomPlusPiEquiv hQ L' hR hP hPL hκ X f s (toWindowCoef v)).val =
      (PTE X) (f (capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v))) := by
  let r : Kσ := toReflectedCap ((capCoeEquiv hR hP hPL hκ).symm
    (Ind.tmul (unitGen (capCoeOp k Q Λ Λc j hj (θ + γ) ν₀)) (toCapCoef v)))
  let e := windowHomAt j hj Q Λ Λc θ γ ν₀ s (redOrderedKLR k Q Λc ν₀)
  change plusActionCast j hj Q Λ Λc θ γ ν₀ _ hQ e ((PTE X) (f r)) = _
  have h : e • r = capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v) :=
    window_smul_capCoe_unit L' hR hP hPL hκ s v
  exact (plusTensorEquiv_smul (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X e (f r)).symm.trans <|
      congrArg (PTE X) ((f.map_smul e r).symm.trans (congrArg f h))

private theorem kPsi_kappaLeft_tmul_symm (r : Kσ) (n : KCutStd j hj Q Λ θ γ Dc hQ) :
    kPsi Dc hQ hR hP hPL hκ (kappaLeft j hj Q Λ Λc θ γ ν₀ hQ L'
      (DG.TensorProductOver.tmul (TensorProductAlgebra k Q Λ (θ + γ)) r
        ((kappaSEquiv j hj Q Λ θ γ hQ).symm n))) = kPsiLift Dc hQ hR hP hPL hκ n r := by
  let e := kappaSEquiv j hj Q Λ θ γ hQ
  let t (a : KCutStd j hj Q Λ θ γ Dc hQ) : KCutTarget j hj Q Λ Λc θ γ ν₀ Dc hQ L' :=
    BalancedTensor.tmul r a
  let Ψ := kPsi Dc hQ hR hP hPL hκ
  have hleft : kappaLeft j hj Q Λ Λc θ γ ν₀ hQ L'
      (DG.TensorProductOver.tmul (TensorProductAlgebra k Q Λ (θ + γ)) r (e.symm n)) =
        t (e (e.symm n)) := kappaLeft_tmul j hj Q Λ Λc θ γ ν₀ hQ L' r (e.symm n)
  have ht : t (e (e.symm n)) = t n := congrArg t (e.apply_symm_apply n)
  have hΨ : Ψ (t n) = kPsiLift Dc hQ hR hP hPL hκ n r := rfl
  exact (congrArg Ψ (hleft.trans ht)).trans hΨ

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. The Hom mate on a pure tensor
with suffix diagram and coefficient map `g`, evaluated at a reflected cap generator.
The right side is the explicit plus diagram transported by Eilenberg–Watts and
`id ⊗ g`. This is the cap-side generator calculation before projecting to the leading
Mackey layer. -/
theorem mateTheta_suffix_firstRed (X : Type) [AddCommGroup X] [Module PF X]
    (g : TensorMate.KbHom Dc PF Kb X) (s : Seq (stendhalWeight ℓ (θ + γ)))
    (ρ : List ℕ) (d p : ℕ) (hpos : p = midPos j s) (hρ : ∀ q ∈ ρ, p < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, (wordProd m ρ.reverse • s).lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a))
    (y : Dc) (v : L') :
    TensorMate.mateTheta Dc κc hκc hκcr X (DG.TensorProductOver.tmul Dc
        ((kappaSEquiv j hj Q Λ θ γ hQ).symm
          (top (ψw (ρ ++ List.range' p d)) • kCutUnit j hj Q Λ θ γ Dc hQ y)) g)
        (capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v)) =
      TensorMate.postMap Spb g.toLin (kappaRight j hj Q Λ Λc θ γ ν₀ hQ L'
        (mkp (botp ((∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
          (E s * ψw (List.map (· + windowWidth) ρ) * (ψw (List.range' (p + windowWidth) d) * ψw (blockPassWord p d windowWidth))))) • U y v)) := by
  rw [TensorMate.mateTheta_tmul, TensorMate.thetaGen_apply]
  change TensorMate.postMap Spb g.toLin (kappaCut j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ
    (DG.TensorProductOver.tmul _ _ _)) = _
  rw [kappaCut_apply]
  apply congrArg (TensorMate.postMap Spb g.toLin)
  apply congrArg (kappaRight j hj Q Λ Λc θ γ ν₀ hQ L')
  exact (kPsi_kappaLeft_tmul_symm hQ L' hR hP hPL hκ _ _).trans
    (kPsiLift_suffix_firstRed hQ L' hR hP hPL hκ s ρ d p hpos hρ i hb hi y v)

section LeadingGenerators

variable (X : Type) [AddCommGroup X] [Module PF X]

set_option hygiene false in
local notation "Xw" => PlusWrap Q Λ Λc j hj θ ν₀ γ
  (ModuleCat.of (plusFactorAlgCat Q Λ Λc j hj θ ν₀ γ) X)
set_option hygiene false in
local notation "Rx" => PlusRes j hj Q Λ Λc θ γ ν₀ Xw
set_option hygiene false in
local notation "G" => TensorMate.KbHom Dc PF Kb X
set_option hygiene false in
local notation "F" => kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ
set_option hygiene false in
local notation "SC" a:max y:max => (kappaSEquiv j hj Q Λ θ γ hQ).symm
  (a • kCutUnit j hj Q Λ θ γ Dc hQ y)
set_option hygiene false in
local notation "Δ" => cutResTensorHom (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X
set_option hygiene false in
local notation "Πc" => cutResLoadingHomEquiv (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ (WindowCoef Q Λc ν₀ L')
set_option hygiene false in
local notation "Πp" => capHomPlusCut hQ L' hR hP hPL hκ X
set_option hygiene false in
local notation "Θ" => TensorMate.mateTheta Dc κc hκc hκcr X
set_option hygiene false in
local notation "coef" g:max y:max v:max => (g (show Kb from midSpectTmul (k := k) y v) : X)
set_option hygiene false in
local notation "normPass" s:max ρ:max p:max d:max i:max =>
  mkp (botp ((∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
    (E s * ψw (List.map (· + windowWidth) ρ) * (ψw (List.range' (p + windowWidth) d) * ψw (blockPassWord p d windowWidth)))))

set_option hygiene false in
local notation "WTop" s:max hsr:max => plusWindowTopCutEquiv
  (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)
  Xw hQ s (fun _ ha _ hu => red_lt_of_lt_midPos hsr hu ha)
  (stendhalQ_symm Q (cutLabels j hj Λ) hQ) (stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ) hsr

/-- Transport through the plus Eilenberg–Watts equivalence and the postcomposition
map evaluates the coefficient on the standardization unit. The original plus diagram
acts on this same unit in the target module. -/
theorem plusTensorEquiv_postMap_kappaRight_unit (g : G) (a : Tp) (y : Dc) (v : L') :
    (PTE X) (TensorMate.postMap Spb g.toLin
      (kappaRight j hj Q Λ Λc θ γ ν₀ hQ L' (a • U y v))) =
      plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ a
        (plusStandardUnit (N := Xw) hQ (coef g y v)) := by
  let u : KCutSrc j hj Q Λ Λc θ γ ν₀ Dc hQ L' := U y v
  let r := kappaRight j hj Q Λ Λc θ γ ν₀ hQ L'
  let post := TensorMate.postMap Spb g.toLin
  let act := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ a
  change (PTE X) (post (r (a • u))) = act _
  refine (congrArg (fun z => (PTE X) (post z)) (r.map_smul a u)).trans ?_
  refine (congrArg (PTE X) (TensorMate.postMap_smul (Sp := Spb) g.toLin a (r u))).trans ?_
  refine (plusTensorEquiv_smul (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X a (post (r u))).trans ?_
  refine congrArg act ?_
  let hF := isTensorRepresented_kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ
  let B := ModuleCat.of (plusFactorAlgCat Q Λ Λc j hj θ ν₀ γ) Kb
  let Y := ModuleCat.of (plusFactorAlgCat Q Λ Λc j hj θ ν₀ γ) X
  let f : B ⟶ Y := ModuleCat.ofHom g.toLin
  let b := (kappaSpEquivOf j hj Q Λ Λc θ γ ν₀ hQ L' B
    (kbWrapEquiv j hj Q Λ Λc θ γ ν₀ L')).symm u
  let t := (ewEquiv F hF B).symm b
  change ewEquiv F hF Y (DG.TensorProductOver.map LinearMap.id f.hom t) = _
  exact (ewEquiv_natural F hF f t).symm.trans
    (congrArg ((F).map f).hom ((ewEquiv F hF B).apply_symm_apply b))

/-- On the cut side of the Hom square the coefficient of a pure generator is
`g(y ⊠ v)`. The cut diagram acts on the standardization unit with that coefficient
before projection to the loading. -/
theorem cutResLoadingHomEquiv_tmul_unit (g : G) (a : TensorProductAlgebra k Q Λ (θ + γ))
    (y : Dc) (v : L') (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) :
    (Πc (Δ (DG.TensorProductOver.tmul Dc (SC a y) g)) s (toWindowCoef v)).val =
      cutResProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
        (ν₀ := ν₀) Xw hQ s (show KCutStd j hj Q Λ θ γ Rx hQ from
          a • kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v)) := by
  apply congrArg (cutResProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s)
  let z : Rx := kbUnitEval (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) L' X g v
  have hy : y • z = (show Rx from coef g y v) := by
    change (plusOuterIncl j hj Q Λ Λc θ γ ν₀ y • coef g (1 : Dc) v : X) = _
    rw [← LinearMap.map_smul, plusOuterIncl_smul_midSpectTmul, mul_one]
  change ((kappaSFunctor j hj Q Λ θ γ hQ).map (rmul (ModuleCat.of Dc Rx) z)).hom
    (SC a y) = _
  rw [map_smul, map_smul]
  exact congrArg (fun b : Rx => (a • kCutUnit j hj Q Λ θ γ Rx hQ b :
    KCutStd j hj Q Λ θ γ Rx hQ)) hy

/-- The leading quotient sends the Hom mate on a factored suffix to the class of
the normalized plus diagram on the coefficient `g(y ⊠ v)`. In particular the window
component is fixed before passage to the quotient. -/
theorem capHomPlusCut_mateTheta_suffix_firstRed (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (ρ : List ℕ) (d p : ℕ) (hpos : p = midPos j s) (hρ : ∀ q ∈ ρ, p < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, (wordProd m ρ.reverse • s).lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a))
    (y : Dc) (v : L') :
    let a := top (ψw (ρ ++ List.range' p d))
    let e := windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (redOrderedKLR k Q Λc ν₀)
    let w := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ (normPass s ρ p d i)
      (plusStandardUnit (N := Xw) hQ (coef g y v))
    e w = w ∧
      Πp (Θ (DG.TensorProductOver.tmul Dc (SC a y) g)) ⟨s, hsr⟩ (toWindowCoef v) =
        (WTop s hsr)
          (Submodule.Quotient.mk (EndCornerPart.mk (e w) (windowEndAt_redOrdered_idem Xw hQ s w))) := by
  intro a e w
  let f := Θ (DG.TensorProductOver.tmul Dc (SC a y) g)
  let x := capHomPlusPiEquiv hQ L' hR hP hPL hκ X f s (toWindowCoef v)
  have hx : x.val = w :=
    (capHomPlusPiEquiv_capGen hQ L' hR hP hPL hκ X f s v).trans <|
      (congrArg (PTE X) (mateTheta_suffix_firstRed hQ L' hR hP hPL hκ X g s ρ d p hpos hρ
        i hb hi y v)).trans (plusTensorEquiv_postMap_kappaRight_unit hQ L' X g _ y v)
  have hw : e w = w := hx ▸ x.prop
  refine ⟨hw, ?_⟩
  change (WTop s hsr) (Submodule.Quotient.mk x) = _
  apply congrArg (WTop s hsr)
  apply congrArg Submodule.Quotient.mk
  exact EndCornerPart.ext (hx.trans hw.symm)

/-- The leading cut component of the Hom mate of `t` at a red-ordered loading depends on `t`
only through the value of `Θ t` on the reflected cap generator of that loading (Webster v3,
proof of Lemma 7.19, trace half). -/
theorem capHomPlusCut_mateTheta_eq_of_capGen (t₁ t₂ : DG.TensorProductOver Dc Sb G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s) (v : L')
    (h : Θ t₁ (capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v)) =
      Θ t₂ (capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v))) :
    Πp (Θ t₁) ⟨s, hsr⟩ (toWindowCoef v) = Πp (Θ t₂) ⟨s, hsr⟩ (toWindowCoef v) := by
  let f₁ := Θ t₁
  let f₂ := Θ t₂
  let x₁ := capHomPlusPiEquiv hQ L' hR hP hPL hκ X f₁ s (toWindowCoef v)
  let x₂ := capHomPlusPiEquiv hQ L' hR hP hPL hκ X f₂ s (toWindowCoef v)
  have hx : x₁.val = x₂.val :=
    (capHomPlusPiEquiv_capGen hQ L' hR hP hPL hκ X f₁ s v).trans <|
      (congrArg (PTE X) h).trans (capHomPlusPiEquiv_capGen hQ L' hR hP hPL hκ X f₂ s v).symm
  change (WTop s hsr) (Submodule.Quotient.mk x₁) = (WTop s hsr) (Submodule.Quotient.mk x₂)
  apply congrArg (WTop s hsr)
  apply congrArg Submodule.Quotient.mk
  exact EndCornerPart.ext hx

/-- With no outgoing strands and the identity suffix word, the normalized passage
in the trace mate of Webster v3, Lemma 7.19 is the red-ordered window idempotent. -/
theorem normPass_identity (s : Seq (stendhalWeight ℓ (θ + γ))) (p : ℕ) (i : Fin 0 → I) :
    normPass s [] p 0 i = windowHomAt j hj Q Λ Λc θ γ ν₀ s (redOrderedKLR k Q Λc ν₀) := by
  rw [windowHomAt_apply]
  change _ = mkp (botp (insertMap (j := j) (hj := hj) Q Λ Λc s (midPos j s)
    (midPos_le j s) (redOrderedKLR k Q Λc ν₀)))
  rw [botMap_insertMap_redOrderedKLR]
  simp only [Fin.prod_univ_zero, List.map_nil, List.range'_zero, blockPassWord,
    List.flatMap_nil, ψw_nil, mul_one, one_smul]

/-- The identity suffix in the trace mate sends the unit coefficient to its
red-ordered window projection before applying the top-window comparison. -/
theorem capHomPlusCut_mateTheta_identity (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s) (y : Dc) (v : L') :
    let e := windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (redOrderedKLR k Q Λc ν₀)
    let u := plusStandardUnit (N := Xw) hQ (coef g y v)
    Πp (Θ (DG.TensorProductOver.tmul Dc (SC (top (ψw [])) y) g)) ⟨s, hsr⟩
        (toWindowCoef v) =
      (WTop s hsr) (Submodule.Quotient.mk
        (EndCornerPart.mk (e u) (windowEndAt_redOrdered_idem Xw hQ s u))) := by
  intro e u
  have h := (capHomPlusCut_mateTheta_suffix_firstRed hQ L' hR hP hPL hκ X g
    s hsr [] 0 (midPos j s) rfl (by simp) Fin.elim0 (fun a => Fin.elim0 a)
    (fun a => Fin.elim0 a) y v).2
  have hn : plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ
      (normPass s [] (midPos j s) 0 (Fin.elim0 : Fin 0 → I)) u = e u :=
    congrArg (fun z => plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ z u)
      (normPass_identity s (midPos j s) Fin.elim0)
  refine h.trans ?_
  exact congrArg (fun t => (WTop s hsr) (Submodule.Quotient.mk t))
    (EndCornerPart.ext ((congrArg e hn).trans (windowEndAt_redOrdered_idem Xw hQ s u)))


set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ Xw) hQ

/-- Reading an affine diagram in the three plus blocks gives the same action
as its image in the original Stendhal algebra. -/
private theorem plusActionCast_affineCast (z : Rp) :
    plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ (mkp (botp z)) =
      cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
        (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
          (windowAffineCast j hj Q Λ Λc θ γ ν₀ z)) := by
  let z' := windowAffineCast j hj Q Λ Λc θ γ ν₀ z
  have h0 : castLabelsTensorProductAlgebra Q (plusBlock_card j hj) (plusLabels Λ Λc j hj)
      (θ + (ν₀ + γ)) (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) z') =
      (castTensorProductAlgebra Q (plusLabels Λ Λc j hj) (plusWeight_eq θ γ ν₀)).symm
        (tensorOfKLR Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀) z) := by
    rw [castTensorProductAlgebra_symm_apply, castTensorProductAlgebra_mk]
    change castLabelsTensorProductAlgebra Q (plusBlock_card j hj) (plusLabels Λ Λc j hj)
        (θ + (ν₀ + γ)) (tensorOfKLR Q (plusBlockLabels Λ Λc j hj) (θ + (ν₀ + γ))
          (castKLR _ (cutInputWeights_add θ (ν₀ + γ)) z')) = _
    refine (castLabelsTensorProductAlgebra_tensorOfKLR Q (plusBlock_card j hj)
      (plusLabels Λ Λc j hj) _ _).trans ?_
    exact congrArg (tensorOfKLR Q (plusLabels Λ Λc j hj) (θ + (ν₀ + γ)))
      ((congrArg (castLabelsKLR Q (plusBlock_card j hj) (plusLabels Λ Λc j hj) (θ + (ν₀ + γ)))
        (AlgEquiv.apply_symm_apply _ _)).trans (AlgEquiv.apply_symm_apply _ _))
  have he := AlgEquiv.symm_apply_apply (castLabelsTensorProductAlgebra Q (plusBlock_card j hj)
    (plusLabels Λ Λc j hj) (θ + (ν₀ + γ))) (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ
      (ν₀ + γ) z')
  exact (congrArg (plusStandardAction Q Λ Λc j hj θ ν₀ γ Xw hQ) h0.symm).trans
    (congrArg (blocksStandardAction Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
      (PlusInput Q Λ Λc j hj θ ν₀ γ Xw) hQ) he)

/-- A fixed window component of the normalized trace passage is the loaded
suffix word followed by the rectangular Mackey passage, with the original
normalization scalar. Here `ρ` is the residual word in suffix coordinates. -/
theorem normPass_at_windowLoading (s : Seq (stendhalWeight ℓ (θ + γ)))
    (w : Seq (stendhalWeight 2 ν₀)) (ρ : List ℕ) (d : ℕ) (i : Fin d → I)
    (u : PlusStandard Q Λ Λc j hj θ ν₀ γ Xw hQ) :
    let p := midPos j s
    let c := ∏ a, Ring.inverse (cupScalar Q ν₀ (i a))
    windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (e w)
      (plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ (normPass s (shiftWord p ρ) p d i) u) =
      c • cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
        (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
          (e (windowLoading j hj θ γ ν₀ s w) *
            ψw (shiftWord (p + windowWidth) (ρ ++ List.range' 0 d)) *
            ψw (blockPassWord p d windowWidth))) u := by
  intro p c
  let P := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ
  let l := insertSeq (j := j) (hj := hj) s p (midPos_le j s) (Seq.map (cupColour j hj) w)
  let σ := shiftWord (p + windowWidth) (ρ ++ List.range' 0 d)
  let τ := blockPassWord p d windowWidth
  have hE : (e l : Rp) * E s = e l := by
    rw [e_mul_eSum]
    exact ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hWord : (ψw (List.map (· + windowWidth) (shiftWord p ρ)) : Rp) *
      (ψw (List.range' (p + windowWidth) d) * ψw τ) = ψw σ * ψw τ := by
    rw [← mul_assoc, ← ψw_append, shiftWord_suffix_firstRed]
  have hScale : (P (normPass s (shiftWord p ρ) p d i)) u =
      c • P (mkp (botp (E s * (ψw σ * ψw τ)))) u := by
    have h1 : (c • (E s * ψw (List.map (· + windowWidth) (shiftWord p ρ)) *
        (ψw (List.range' (p + windowWidth) d) * ψw τ)) : Rp) = c • (E s * (ψw σ * ψw τ)) :=
      congrArg (c • ·) ((mul_assoc _ _ _).trans (congrArg (E s * ·) hWord))
    refine (congrArg (fun z => P (mkp (botp z)) u) h1).trans ?_
    have e1 := (botp).toLinearMap.map_smul c (E s * (ψw σ * ψw τ))
    have e2 := (mkp).toLinearMap.map_smul c (botp (E s * (ψw σ * ψw τ)))
    have e3 := P.toLinearMap.map_smul c (mkp (botp (E s * (ψw σ * ψw τ))))
    exact (congrArg (fun z => P (mkp z) u) e1).trans
      ((congrArg (fun z => P z u) e2).trans (LinearMap.congr_fun e3 u))
  have hc_e : windowAffineCast j hj Q Λ Λc θ γ ν₀ (e l) = e (windowLoading j hj θ γ ν₀ s w) := by
    rw [← windowAffine_e (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) s w, windowAffine_eq_cast, insertMap_e]
  have hc_word (L : List ℕ) :
      windowAffineCast j hj Q Λ Λc θ γ ν₀ (ψw L) = ψw L := by
    induction L with
    | nil => rw [ψw_nil, map_one, ψw_nil]
    | cons q L ih => rw [ψw_cons, map_mul, windowAffineCast_ψ, ih, ψw_cons]
  have hcast : windowAffineCast j hj Q Λ Λc θ γ ν₀ (e l * (ψw σ * ψw τ)) =
      e (windowLoading j hj θ γ ν₀ s w) * ψw σ * ψw τ := by
    rw [map_mul, map_mul, hc_e, hc_word, hc_word, mul_assoc]
  have hW : windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (e w) = P (mkp (botp (e l))) :=
    congrArg (fun z => P (tensorOfKLR Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀) z))
      (insertMap_e (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) s (midPos_le j s) w)
  have hprod : (e l : Rp) * (E s * (ψw σ * ψw τ)) = e l * (ψw σ * ψw τ) := by
    rw [← mul_assoc, hE]
  refine (congrArg (windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (e w)) hScale).trans ?_
  refine ((windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (e w)).map_smul c _).trans ?_
  refine congrArg (c • ·) ?_
  refine (LinearMap.congr_fun hW _).trans ?_
  refine (LinearMap.congr_fun (map_mul P _ _) u).symm.trans ?_
  refine (congrArg (fun z => P z u) (map_mul mkp _ _).symm).trans ?_
  refine (congrArg (fun z => P (mkp z) u) (map_mul botp _ _).symm).trans ?_
  refine (congrArg (fun z => P (mkp (botp z)) u) hprod).trans ?_
  refine (LinearMap.congr_fun (plusActionCast_affineCast hQ X (e l * (ψw σ * ψw τ))) u).trans ?_
  exact congrArg (fun z => cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
    (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) z) u) hcast

/-- Webster v3, Lemma 7.19, trace half. The normalized Hom square on a generator
is equivalent to comparing two explicit classes in the cut Mackey layer, with
coefficient `g(y ⊠ v)` on both sides. The left class is the window quotient of the
residual, first-red and rectangular crossings on the plus unit. The right class is the
cut loading projection of the original suffix on the cut unit. -/
theorem mateTheta_leading_suffix_firstRed_iff (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (ρ : List ℕ) (d p : ℕ) (hpos : p = midPos j s) (hρ : ∀ q ∈ ρ, p < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, (wordProd m ρ.reverse • s).lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a))
    (y : Dc) (v : L') :
    let c := ∏ a, Ring.inverse (cupScalar Q ν₀ (i a))
    let a := top (ψw (ρ ++ List.range' p d))
    let t := DG.TensorProductOver.tmul Dc (SC a y) g
    let e := windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (redOrderedKLR k Q Λc ν₀)
    let w := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ (normPass s ρ p d i)
      (plusStandardUnit (N := Xw) hQ (coef g y v))
    (Πp (Θ t) ⟨s, hsr⟩ (toWindowCoef v)).val = c • (Πc (Δ t) ⟨s, hsr⟩ (toWindowCoef v)).val ↔
      ((WTop s hsr) (Submodule.Quotient.mk
        (EndCornerPart.mk (e w) (windowEndAt_redOrdered_idem Xw hQ s w)))).val =
      c • cutResProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
        (ν₀ := ν₀) Xw hQ ⟨s, hsr⟩ (show KCutStd j hj Q Λ θ γ Rx hQ from
          a • kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v)) := by
  intro c a t e w
  have hp := (capHomPlusCut_mateTheta_suffix_firstRed hQ L' hR hP hPL hκ X g s hsr ρ d p hpos hρ
    i hb hi y v).2
  have hc := cutResLoadingHomEquiv_tmul_unit hQ L' X g a y v ⟨s, hsr⟩
  exact Iff.of_eq (congrArg₂ (fun x z => x = c • z) (congrArg EndCornerPart.val hp) hc)

private theorem iff_eq_smul_congr {α β : Type*} [SMul β α] (A : α) (c : β) {x y : α}
    (h : x = y) : (A = c • x ↔ A = c • y) :=
  h ▸ Iff.rfl

private theorem firstRedSuffix_shiftWord (p d : ℕ) (ρ : List ℕ)
    (hρ : ∀ a ∈ ρ, p ≤ a) :
    shiftWord p (ρ.map (· - p) ++ List.range' 0 d) = ρ ++ List.range' p d := by
  rw [shiftWord, List.map_append, List.map_map, List.map_add_range', add_zero]
  congr 1
  calc
    ρ.map ((p + ·) ∘ (· - p)) = ρ.map id := by
      apply List.map_congr_left
      intro a ha
      have h := hρ a ha
      change p + (a - p) = a
      omega
    _ = ρ := List.map_id ρ

local notation "cutHeadWeight" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
local notation "cutTailWeight" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (ℓ - j) γ)
local notation "firstRedSuffix" s:max ρ:max d:max =>
  List.map (· - midPos j s) ρ ++ List.range' 0 d

/-- For a genuine suffix shuffle at an admissible loading, the cut class in
the normalized Hom comparison is the pure Mackey class with coefficient
`g(y ⊠ v)`. This is the cut arm in the trace half of Webster v3, Lemma 7.19. -/
theorem mateTheta_leading_suffix_firstRed_pure_iff (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (hs : PrefixInFirstBlock j hj θ s) (ρ : List ℕ) (d : ℕ)
    (hρ : ∀ q ∈ ρ, midPos j s < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, midPos j s + 1 + a.val < m)
    (hi : ∀ a : Fin d,
      (wordProd m ρ.reverse • s).lbl ⟨midPos j s + 1 + a.val, hb a⟩ = .inl (i a))
    (hw : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s)
      (midPos j s) (midPos_le_card_cut (j := j) s)).card (firstRedSuffix s ρ d))
    (u : Shuffle (Seq.card_add' cutHeadWeight cutTailWeight))
    (hu : u.1 = (wordProd (cutHeadWeight + cutTailWeight).card
      (ρ ++ List.range' (midPos j s) d))⁻¹) (y : Dc) (v : L') :
    let p := midPos j s
    let c := ∏ a, Ring.inverse (cupScalar Q ν₀ (i a))
    let a := top (ψw (ρ ++ List.range' p d))
    let t := DG.TensorProductOver.tmul Dc (SC a y) g
    let e := windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (redOrderedKLR k Q Λc ν₀)
    let w := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ (normPass s ρ p d i)
      (plusStandardUnit (N := Xw) hQ (coef g y v))
    (Πp (Θ t) ⟨s, hsr⟩ (toWindowCoef v)).val = c • (Πc (Δ t) ⟨s, hsr⟩ (toWindowCoef v)).val ↔
      ((WTop s hsr) (Submodule.Quotient.mk
        (EndCornerPart.mk (e w) (windowEndAt_redOrdered_idem Xw hQ s w)))).val =
      c • cutResSuffixLayerValue (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
        (θ := θ) (γ := γ) (ν₀ := ν₀) Xw ⟨s, hsr⟩ hs (firstRedSuffix s ρ d) u
        (show Rx from coef g y v) := by
  intro p c a t e w
  have hshift := firstRedSuffix_shiftWord p d ρ (fun b hb' => (hρ b hb').1.le)
  have hu' : u.1 = (wordProd (cutHeadWeight + cutTailWeight).card
      (shiftWord p (firstRedSuffix s ρ d)))⁻¹ :=
    hu.trans (congrArg (fun w' => (wordProd (cutHeadWeight + cutTailWeight).card w')⁻¹) hshift.symm)
  have hc := cutResProj_suffixShuffle_kCutUnit (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
    (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ ⟨s, hsr⟩ hs
    (firstRedSuffix s ρ d) hw u hu' (show Rx from coef g y v)
  have hc' : cutResProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
      (ν₀ := ν₀) Xw hQ ⟨s, hsr⟩ (show KCutStd j hj Q Λ θ γ Rx hQ from
        a • kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v)) =
      cutResSuffixLayerValue (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
        (θ := θ) (γ := γ) (ν₀ := ν₀) Xw ⟨s, hsr⟩ hs (firstRedSuffix s ρ d) u
        (show Rx from coef g y v) :=
    (congrArg (fun w' => cutResProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ ⟨s, hsr⟩ (show KCutStd j hj Q Λ θ γ Rx hQ from
        top (ψw w') • kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v))) hshift.symm).trans hc.symm
  exact (mateTheta_leading_suffix_firstRed_iff hQ L' hR hP hPL hκ X g s hsr ρ d p rfl
    hρ i hb hi y v).trans (iff_eq_smul_congr _ c hc')

/-- `mateTheta_leading_suffix_firstRed_pure_iff` with the local suffix word, the
crossing diagram and the scalar given as variables with defining equations. -/
theorem mateTheta_leading_suffix_firstRed_pure_iff_of_eq (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (hs : PrefixInFirstBlock j hj θ s) (ρ : List ℕ) (d : ℕ)
    (hρ : ∀ q ∈ ρ, midPos j s < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, midPos j s + 1 + a.val < m)
    (hi : ∀ a : Fin d,
      (wordProd m ρ.reverse • s).lbl ⟨midPos j s + 1 + a.val, hb a⟩ = .inl (i a))
    (w : List ℕ) (hlw : firstRedSuffix s ρ d = w)
    (hw : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s)
      (midPos j s) (midPos_le_card_cut (j := j) s)).card w)
    (u : Shuffle (Seq.card_add' cutHeadWeight cutTailWeight))
    (hu : u.1 = (wordProd (cutHeadWeight + cutTailWeight).card
      (ρ ++ List.range' (midPos j s) d))⁻¹)
    (a : TensorProductAlgebra k Q Λ (θ + γ))
    (ha : top (ψw (ρ ++ List.range' (midPos j s) d)) = a)
    (c : k) (hc : ∏ b, Ring.inverse (cupScalar Q ν₀ (i b)) = c) (y : Dc) (v : L') :
    let t := DG.TensorProductOver.tmul Dc (SC a y) g
    let e := windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (redOrderedKLR k Q Λc ν₀)
    let z := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ (normPass s ρ (midPos j s) d i)
      (plusStandardUnit (N := Xw) hQ (coef g y v))
    ((Πp (Θ t) ⟨s, hsr⟩ (toWindowCoef v)).val = c • (Πc (Δ t) ⟨s, hsr⟩ (toWindowCoef v)).val ↔
      ((WTop s hsr) (Submodule.Quotient.mk
        (EndCornerPart.mk (e z) (windowEndAt_redOrdered_idem Xw hQ s z)))).val =
      c • cutResSuffixLayerValue (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
        (θ := θ) (γ := γ) (ν₀ := ν₀) Xw ⟨s, hsr⟩ hs w u
        (show Rx from coef g y v)) := by
  subst hlw ha hc
  exact mateTheta_leading_suffix_firstRed_pure_iff hQ L' hR hP hPL hκ X g s hsr hs ρ d hρ i hb
    hi hw u hu y v

/-- For the supported cut shuffle in Webster v3, §7.3, proof of Lemma 7.19,
the normalized Hom square is equivalent to the comparison of the plus passage
with the pure cut Mackey class. The normalization scalar is the field value
of `leadingTraceRescale`. The remaining diagrammatic input is the equality of
these two classes, with the same coefficient on both sides. -/
theorem mateTheta_leading_supportedShuffle_iff (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (hs : PrefixInFirstBlock j hj θ s) (hr : j < ℓ)
    (u : Shuffle (Seq.card_add' cutHeadWeight cutTailWeight)) (y : Dc) (v : L')
    (hx : concatIdem (Q := stendhalQ Q (cutLabels j hj Λ)) (u.1 • cutLoading j hj θ γ s) •
      (show CutInput Q (cutLabels j hj Λ) θ γ Rx from coef g y v) ≠ 0) :
    let p := midPos j s
    let d := (cutLeadingQuad j hj θ γ s hs).1.γ.card
    let c := (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k)
    let a := top (ψw (shufWord u).reverse)
    let t := DG.TensorProductOver.tmul Dc (SC a y) g
    let er := windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s (redOrderedKLR k Q Λc ν₀)
    ∃ (ρ : List ℕ) (i : Fin d → I),
      IsReduced (Seq.suffixWt (cutLoading j hj θ γ s)
        (midPos j s) (midPos_le_card_cut (j := j) s)).card (ρ ++ List.range' 0 d) ∧
      u.1 = (wordProd (cutHeadWeight + cutTailWeight).card
        (shiftWord p (ρ ++ List.range' 0 d)))⁻¹ ∧
      (∏ b, Ring.inverse (cupScalar Q ν₀ (i b))) = c ∧
      let z := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ (normPass s (shiftWord p ρ) p d i)
        (plusStandardUnit (N := Xw) hQ (coef g y v))
      ((Πp (Θ t) ⟨s, hsr⟩ (toWindowCoef v)).val = c • (Πc (Δ t) ⟨s, hsr⟩ (toWindowCoef v)).val ↔
        ((WTop s hsr) (Submodule.Quotient.mk
          (EndCornerPart.mk (er z) (windowEndAt_redOrdered_idem Xw hQ s z)))).val =
        c • cutResSuffixLayerValue (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
          (θ := θ) (γ := γ) (ν₀ := ν₀) Xw ⟨s, hsr⟩ hs (ρ ++ List.range' 0 d) u
          (show Rx from coef g y v)) := by
  intro p d c a t er
  let x : CutInput Q (cutLabels j hj Λ) θ γ Rx := coef g y v
  have hδ : 0 < Multiset.card cutTailWeight := by
    simp [stendhalWeight]
    omega
  have hn : (cutHeadWeight + cutTailWeight).card = m := by
    rw [cutInputWeights_add]
    simp [stendhalWeight, Nat.add_sub_of_le hj]
  have H1 := cutLoading_supportedShuffle_firstRedFactor Xw s hs hr hδ u x hx
  obtain ⟨ρ, _h0, hred, hρ, _hb0, hu, hKLR⟩ := H1
  have H2 := cutLoading_supportedShuffle_firstRedColours Xw s hsr hs hδ ρ hred.validWord u hu
    x hx (fun b => Ring.inverse (cupScalar Q ν₀ b))
  obtain ⟨i, hb, hi, hp⟩ := H2
  have hc : (∏ b, Ring.inverse (cupScalar Q ν₀ (i b))) = c :=
    hp.trans (leadingTraceRescale_val hκ s hs).symm
  have hρ' (b : ℕ) (hb' : b ∈ shiftWord p ρ) : p < b ∧ b + 1 < m := by
    rw [← hn]
    exact hρ b hb'
  have hshift : shiftWord p (ρ ++ List.range' 0 d) =
      shiftWord p ρ ++ List.range' p d := by
    simp only [shiftWord, List.map_append, List.map_add_range', Nat.add_zero]
  have hlocal : firstRedSuffix s (shiftWord p ρ) d = ρ ++ List.range' 0 d := by
    change List.map (· - p) (shiftWord p ρ) ++ List.range' 0 d = _
    simp only [shiftWord, List.map_map, Function.comp_def, Nat.add_sub_cancel_left, List.map_id']
  have hu' : u.1 = (wordProd (cutHeadWeight + cutTailWeight).card
      (shiftWord p ρ ++ List.range' p d))⁻¹ :=
    hu.trans (congrArg (fun w => (wordProd (cutHeadWeight + cutTailWeight).card w)⁻¹) hshift)
  have ha : a = top (ψw (shiftWord p ρ ++ List.range' p d)) := by
    change top (ψw (shufWord u).reverse) = _
    rw [← castCut_affine_ψw (Λ := Λ) (hj := hj) (θ := θ) (γ := γ) (shufWord u).reverse,
      hKLR, hshift, castCut_affine_ψw]
  refine ⟨ρ, i, hred, hu, hc, ?_⟩
  exact mateTheta_leading_suffix_firstRed_pure_iff_of_eq hQ L' hR hP hPL hκ X g s hsr hs
    (shiftWord p ρ) d hρ' i hb hi (ρ ++ List.range' 0 d) hlocal hred.validWord u hu' a ha.symm
    c hc y v

/-- Webster v3, §7.3, proof of Lemma 7.19. If the prefix cannot come from the
first block, the leading cut corner vanishes. The normalized Hom square then
commutes at this loading for every input and every scalar. -/
theorem mateTheta_leading_of_not_prefixInFirstBlock (t : DG.TensorProductOver Dc Sb G)
    (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s})
    (hn : ¬ PrefixInFirstBlock j hj θ s.1) (c : k) (v : WindowCoef Q Λc ν₀ L') :
    (Πp (Θ t) s v).val = c • (Πc (Δ t) s v).val := by
  let A := CutWindowLayerCorner (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s.1
  have h := subsingleton_range_cutWindowCorner (Q := Q) (Λ := Λ) (Λc := Λc)
    (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s.1
    (stendhalQ_symm Q (cutLabels j hj Λ) hQ) (fun _ ha _ hu => red_lt_of_lt_midPos s.2 hu ha)
    s.2 hn (tensorOfKLR Q Λc ν₀ (redOrderedKLR k Q Λc ν₀))
  have er := cutWindowRedOrderedRangeEquiv (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s.1
  have hr := er.toEquiv.subsingleton_congr.mp h
  have e := cutWindowLayerCornerRangeEquiv (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s.1
  have : Subsingleton A := e.toEquiv.subsingleton_congr.mp hr
  have hz (x : A) : EndCornerPart.val x = 0 :=
    (congrArg EndCornerPart.val (Subsingleton.elim x 0)).trans EndCornerPart.val_zero
  have hp := hz (Πp (Θ t) s v)
  have hc := hz (Πc (Δ t) s v)
  exact hp.trans (((congrArg (fun z => c • z) hc).trans (smul_zero c)).symm)

set_option hygiene false in
local notation:max "CutCorner" s:max => CutWindowLayerCorner (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s
set_option hygiene false in
local notation:max "CutProj" s:max => cutResProj (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s
set_option hygiene false in
local notation:max "WindowProj" s:max w:max => cutWindowCorner Λ Λc (Q := Q)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s (tensorOfKLR Q Λc ν₀ (e w))
set_option hygiene false in
local notation "FirstWeight" => (stendhalWeight j θ).map
  (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
set_option hygiene false in
local notation:max "CutUnit" x:max => kCutUnit j hj Q Λ θ γ Rx hQ (show Rx from x)

open Classical in
private theorem cutCorner_val_eq_of_windowProj (s : Seq (stendhalWeight ℓ (θ + γ)))
    (x y : CutCorner s)
    (h : ∀ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w},
      WindowProj s w.1 x.val = WindowProj s w.1 y.val) :
    x.val = y.val := by
  have hS := cutWindowCorner_sum (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) Xw hQ s
  have hR := cutWindowCorner_redOrdered (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) Xw hQ s
  have hsum (z : CutCorner s) :
      (∑ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}, WindowProj s w.1) z.val =
        z.val :=
    (LinearMap.congr_fun (hS.symm.trans hR) z.val).trans z.prop
  have hxy : (∑ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}, WindowProj s w.1) x.val =
      (∑ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}, WindowProj s w.1) y.val := by
    simp only [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun w _ => h w
  exact (hsum x).symm.trans (hxy.trans (hsum y))

set_option hygiene false in
local notation "PlusBlocks" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ Xw) hQ
set_option hygiene false in
local notation:max "WE" s:max => windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s
set_option hygiene false in
local notation:max "WL" s:max g:max => windowLayerAct j hj Q Λ Λc θ γ ν₀ Xw hQ s g windowWidth

private theorem windowTopCut_fullPrefix_unit_proj (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hsr : IsRedOrdered s) (h : PrefixInFirstBlock j hj θ s)
    (hfull : midPos j s = Multiset.card FirstWeight)
    (w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}) (x : X) :
    let u := plusStandardUnit (N := Xw) hQ x
    let er := WE s (redOrderedKLR k Q Λc ν₀)
    WindowProj s w.1 ((WTop s hsr) (Submodule.Quotient.mk
        (EndCornerPart.mk (er u) (windowEndAt_redOrdered_idem Xw hQ s u)))).val =
      WindowProj s w.1 (CutProj ⟨s, hsr⟩ (CutUnit x)) := by
  classical
  intro up er
  let hs : ∀ a : Fin m, a.val < midPos j s → ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j :=
    fun _ ha _ hu => red_lt_of_lt_midPos hsr hu ha
  let hsc := stendhalQ_symm Q (cutLabels j hj Λ) hQ
  let hsp := stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ
  have HH := windowCommonCornerEquivOfBlock_fullPrefix_unit (ν₀ := ν₀)
    Xw hQ s hs h hsc hsp hfull hsr w.1 w.2 (show Xw from x)
  obtain ⟨hp, hc, hblock⟩ := HH
  let ep : EndCornerPart (WE s) er (windowEndAt_comm Xw hQ s)
      (windowEndAt_one_mul Xw hQ s) :=
    EndCornerPart.mk (er up) (windowEndAt_redOrdered_idem Xw hQ s up)
  have hproj := plusWindowTopCutEquiv_mk_proj (ν₀ := ν₀) Xw hQ s hs hsc hsp hsr w ep
  have hEq := windowCommonCornerEquiv_of_prefixInFirstBlock Xw hQ s hs h hsc hsp w.1 hsr w.2
  have hN := card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s
  have hC := Seq.card_prefixWt (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut s)
  let uc := CutUnit x
  have hp' : up ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (midPos j s + windowWidth) windowWidth :=
    (congrArg (fun n => up ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp n
      windowWidth) hN).mpr hp
  have hc' : uc ∈ cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx (midPos j s) 0 :=
    (congrArg (fun n => uc ∈ cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx n 0) hC).mp hc
  let bp := cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) PlusBlocks hN windowWidth
  let bc := cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0
  have hplus : bp.symm (Submodule.Quotient.mk ⟨up, hp⟩) = Submodule.Quotient.mk ⟨up, hp'⟩ :=
    bp.symm_apply_eq.mpr (cutLayerIndexCast_mk hN up hp' hp).symm
  have hcut : bc (Submodule.Quotient.mk ⟨uc, hc⟩) = Submodule.Quotient.mk ⟨uc, hc'⟩ :=
    cutLayerIndexCast_mk hC uc hc hc'
  have hred : (e w.1 : KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)) *
      redOrderedKLR k Q Λc ν₀ = e w.1 := by
    change (e w.1 : KLRAlgebra k (stendhalQ Q Λc) _) * KLRAlgebra.eSum _
      (Finset.univ.filter fun z => IsRedOrdered z) = _
    rw [e_mul_eSum]
    exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
  have hact : WL s (redOrderedKLR k Q Λc ν₀) (Submodule.Quotient.mk ⟨up, hp'⟩) =
      Submodule.Quotient.mk ⟨ep.val, plusWindowCornerFilt_top Xw hQ hsp s hs ep⟩ := rfl
  have hclass : Submodule.Quotient.mk ⟨ep.val, plusWindowCornerFilt_top Xw hQ hsp s hs ep⟩ =
      WL s (redOrderedKLR k Q Λc ν₀) (bp.symm (Submodule.Quotient.mk ⟨up, hp⟩)) :=
    hact.symm.trans (congrArg (WL s (redOrderedKLR k Q Λc ν₀)) hplus.symm)
  have hwindow : WL s (e w.1)
      (Submodule.Quotient.mk ⟨ep.val, plusWindowCornerFilt_top Xw hQ hsp s hs ep⟩) =
      WL s (e w.1) (bp.symm (Submodule.Quotient.mk ⟨up, hp⟩)) :=
    (congrArg (WL s (e w.1)) hclass).trans
      ((windowLayerAct_mul Xw hQ s (e w.1) (redOrderedKLR k Q Λc ν₀) windowWidth _).trans
        (congrArg (fun g => WL s g (bp.symm (Submodule.Quotient.mk ⟨up, hp⟩))) hred))
  let p : LinearMap.range (WL s (e w.1)) :=
    ⟨_, LinearMap.mem_range_self _
      (Submodule.Quotient.mk ⟨ep.val, plusWindowCornerFilt_top Xw hQ hsp s hs ep⟩)⟩
  let p' : LinearMap.range (WL s (e w.1)) :=
    ⟨_, LinearMap.mem_range_self _ (bp.symm (Submodule.Quotient.mk ⟨up, hp⟩))⟩
  have hcoord := congrArg
    (fun z => (windowCommonCornerEquivOfBlock Xw hQ s hs h hsc hsp w.1 hsr w.2 z).1)
    (show p = p' from Subtype.ext hwindow)
  refine hproj.trans ((congrArg (fun φ => (φ p).1) hEq).trans (hcoord.trans (hblock.trans ?_)))
  let cl := cutLayerAct (Λ := cutLabels j hj Λ) hQ (N := Rx)
    (preservesMackeyFilt_e (Q := stendhalQ Q (cutLabels j hj Λ)) (n := midPos j s)
      (n'' := Multiset.card FirstWeight) (cutLoading j hj θ γ s)) 0
  have hcp : cl (Submodule.Quotient.mk ⟨uc, hc'⟩) = CutProj ⟨s, hsr⟩ uc :=
    (cutLoadingProj_apply Xw hQ s hsr uc).symm
  let act := plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) Xw (tensorOfKLR Q Λc ν₀ (e w.1))
  have hW (z) : WindowProj s w.1 z = cutStandardLayerMap act (midPos j s) 0 (cl z) := rfl
  have hfin : cutStandardLayerMap act (midPos j s) 0 (cl (Submodule.Quotient.mk ⟨uc, hc'⟩)) =
      cutStandardLayerMap act (midPos j s) 0 (cl (CutProj ⟨s, hsr⟩ uc)) :=
    congrArg _ (hcp.trans (cutResProj_fixed Xw hQ ⟨s, hsr⟩ uc).symm)
  exact (congrArg (WindowProj s w.1) hcut).trans ((hW _).trans (hfin.trans (hW _).symm))

/-- At a full prefix, the trace Hom square commutes on the unit generator in the
identity-shuffle coordinate. This is the crossing-free generator in Webster v3,
§7.3, proof of Lemma 7.19. -/
theorem mateTheta_leading_identity_fullPrefix (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (h : PrefixInFirstBlock j hj θ s) (hfull : midPos j s = Multiset.card FirstWeight)
    (y : Dc) (v : L') :
    let t := DG.TensorProductOver.tmul Dc (SC (top (ψw [])) y) g
    (Πp (Θ t) ⟨s, hsr⟩ (toWindowCoef v)).val =
      (Πc (Δ t) ⟨s, hsr⟩ (toWindowCoef v)).val := by
  intro t
  have hp := capHomPlusCut_mateTheta_identity hQ L' hR hP hPL hκ X g s hsr y v
  have hc := cutResLoadingHomEquiv_tmul_unit hQ L' X g (top (ψw [])) y v ⟨s, hsr⟩
  have h1 : top (ψw []) = 1 := by simp only [ψw_nil, tensorOfKLR, map_one]
  have hu1 : (show KCutStd j hj Q Λ θ γ Rx hQ from
      top (ψw []) • kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v)) =
      kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v) := by
    rw [h1, one_smul]
  refine cutCorner_val_eq_of_windowProj hQ X s _ _ fun w => ?_
  exact (congrArg (fun z : CutCorner s => WindowProj s w.1 z.val) hp).trans
    ((windowTopCut_fullPrefix_unit_proj hQ X s hsr h hfull w (coef g y v)).trans
      ((congrArg (fun z => WindowProj s w.1 (CutProj ⟨s, hsr⟩ z)) hu1.symm).trans
        (congrArg (WindowProj s w.1) hc.symm)))

/-- The leading Hom square proves bijectivity of the trace mate if, at each loading,
the two maps agree up to multiplication by a scalar unit. The right orthogonality
hypothesis is the one required to pass to the leading layers of the cap side of
Webster v3, §7.3, proof of Lemma 7.19. -/
theorem mateTheta_bijective_of_normalized_leading_square
    (hlay : ∀ s : Seq (stendhalWeight ℓ (θ + γ)), IsRedOrdered s →
      HeadLayersRightOrthogonal (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
        (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s (WindowCoef Q Λc ν₀ L'))
    (c : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s} → kˣ)
    (hsquare : ∀ (t : DG.TensorProductOver Dc Sb G) s (v : WindowCoef Q Λc ν₀ L'),
      (Πp (Θ t) s v).val = (c s : k) • (Πc (Δ t) s v).val) :
    Function.Bijective Θ := by
  let Rw := KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
  let H (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) :=
    WindowCoef Q Λc ν₀ L' →ₗ[Rw] CutCorner s.1
  let rescale : (∀ s, H s) ≃+ (∀ s, H s) :=
    AddEquiv.piCongrRight fun s => linearMapCongrRightAdd (endCornerUnitEquiv (c s))
  have hcap := capHomPlusCut_bijective hQ L' hR hP hPL hκ X hlay
  have hcut := cutResLoadingTensorHom_bijective (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
    (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' (X := X)
  have hcomp : Πp ∘ Θ = fun t => rescale (Πc (Δ t)) := by
    funext t s
    apply LinearMap.ext
    intro v
    exact EndCornerPart.ext (hsquare t s v)
  exact (hcap.of_comp_iff' Θ).mp ((congrArg Function.Bijective hcomp).mpr
    (rescale.bijective.comp hcut))

end LeadingGenerators

end Categorification.Stendhal.CupCap
