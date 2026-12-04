/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMateSuffix
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutCapHomAdd

/-!
# The normalized trace square on every input

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. At a red-ordered loading
`s` whose prefix lies in the first block, the Hom mate and the cut class of every element of
`S ⊗_D Hom(K_b, X)` agree in the leading cut corner up to the normalization scalar
`leadingTraceRescale s`.

Both sides at `s` depend only on `e(s) n` for the `S`-factor `n` (`e(s)` selects the cap
generator at `s`, and the cut projection absorbs `e(s)`). The shuffle decomposition of the
standardization writes `e(s) n` as a sum of suffix generators `e(s) ψ(u)⁻¹ 1 ⊗ x_u`, whose
coefficients may be replaced by their component at the inverse-shuffled loading. Such a
generator is either supported, and then `mateTheta_leading_supportedShuffle` applies, or has
coefficient `g(x_u ⊠ v) = 0`, and then both classes vanish.

## Main results

* `Stendhal.CupCap.capHomPlusCut_mateTheta_e_smul`, `Stendhal.CupCap.cutResLoadingHomEquiv_e_smul`:
  both sides at `s` see only `e(s) n`.
* `Stendhal.CupCap.mateTheta_leading_square_of_prefixInFirstBlock`: the normalized square at
  such a loading, for every input.
-/


set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA MulOpposite InductionAlong TensorRepresented DG
open scoped TensorProduct DG.TensorProductOver.RightAction

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower

variable {I k : Type} [DecidableEq I] [Field k] {ℓ j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}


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


set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ Xw) hQ
set_option hygiene false in
local notation "cutHeadWeight" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "cutTailWeight" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (ℓ - j) γ)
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
local notation:max "WE" s:max => windowEndAt j hj Q Λ Λc θ γ ν₀ Xw hQ s
set_option hygiene false in
local notation:max "WL" s:max g:max => windowLayerAct j hj Q Λ Λc θ γ ν₀ Xw hQ s g windowWidth
set_option hygiene false in
local notation "CutRes" s:max hsr:max h:max ρ:max u:max x:max =>
  cutResSuffixLayerValue (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) Xw ⟨s, hsr⟩ h ρ u (show Rx from x)
set_option hygiene false in
local notation "plusGen" s:max h:max w:max ρ:max x:max =>
  cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
    (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
      (e (windowLoading j hj θ γ ν₀ s w) * ψw (shiftWord (midPos j s + windowWidth) ρ) *
        ψw (blockPassWord (midPos j s) (cutLeadingQuad j hj θ γ s h).1.γ.card windowWidth)))
    (plusStandardUnit (N := Xw) hQ x)


set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "Kσ" => ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ Lc
set_option hygiene false in
local notation "PTE" X:max => plusTensorEquiv (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X
set_option hygiene false in
local notation "κS" => kappaSEquiv j hj Q Λ θ γ hQ
set_option hygiene false in
local notation "KD" => KCutStd j hj Q Λ θ γ Dc hQ
set_option hygiene false in
local notation "capG" s:max v:max =>
  capGen j hj Q Λ Λc (θ + γ) ν₀ s (midCPos j s) (toCapCoef v)
set_option hygiene false in
local notation "tm" n:max g:max => DG.TensorProductOver.tmul Dc ((κS).symm n) g

/- The same instance path for the semiring of the plus factor algebra as in
`CupCapTraceCutMatePass` (the ring structure, rather than the algebra one), so that the types
of its statements unify with the Hom mate without unfolding the Stendhal quotient. -/
private abbrev plusFactorNonAssocSemiring : NonAssocSemiring PF := Semiring.toNonAssocSemiring

attribute [local instance high] plusFactorNonAssocSemiring

private abbrev plusFactorSemiring : Semiring PF := Ring.toSemiring

attribute [local instance high] plusFactorSemiring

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

/-- The inverse cup comparison sends a crossing word on a unit of partial
standardization, evaluated at the cap generator in loading `s`, to a multiple
of the plus unit with the same coefficient. Webster v3, §7.3, proof of Lemma 7.19. -/
theorem kPsiLift_ψw_kCutUnit_capGen (s : Seq (stendhalWeight ℓ (θ + γ))) (σ : List ℕ)
    (y : Dc) (v : L') :
    ∃ a : Tp, kPsiLift Dc hQ hR hP hPL hκ (top (ψw σ) • kCutUnit j hj Q Λ θ γ Dc hQ y)
        (capG s v) = a • U y v := by
  refine ⟨mkp (botp (hflip ((σ.reverse.map C).prod * E s))), ?_⟩
  rw [kPsiLift_smul]
  change cutStandardLift Q (cutLabels j hj Λ) θ γ (kCapFamily Dc hQ hR hP hPL hκ)
    (isCutInputHom_kCapFamily Dc hQ hR hP hPL hκ)
    (cutStandardUnit Q (cutLabels j hj Λ) θ γ Dc y) _ = _
  rw [cutStandardLift_unit]
  let r : CapTilde k Q Λ Λc j hj (θ + γ) ν₀ Lc :=
    capElt 1 s (midCPos j s) (toCapCoef v) 1
  change kCapLin Dc hQ hR hP hPL hκ y (op (top (ψw σ)) • toRefl r) = _
  refine (kCapLin_op_mk_smul Dc hQ hR hP hPL hκ y (ψw σ) r).trans ?_
  have hr : ofMidBimod Lc hL hR (midCapModelEquiv hP hPL hκ hR r) =
      Ind.tmul (midGen j hj Q Λ Λc (θ + γ) ν₀ (botp (E s))) (toCapCoef v) :=
    midCapModelEquiv_at_firstRed L' hR hP hPL hκ s (toCapCoef v)
  rw [hr, hflip_ψw, midKLRAct_ψw_tmul L' hR]
  exact kModelMap_tmul_midGen Dc hQ y _ (toCapCoef v)

private theorem kPsi_kappaLeft_tmul_symm (r : Kσ) (n : KD) :
    kPsi Dc hQ hR hP hPL hκ (kappaLeft j hj Q Λ Λc θ γ ν₀ hQ L'
      (DG.TensorProductOver.tmul (TensorProductAlgebra k Q Λ (θ + γ)) r
        ((κS).symm n))) = kPsiLift Dc hQ hR hP hPL hκ n r := by
  let t (a : KD) : KCutTarget j hj Q Λ Λc θ γ ν₀ Dc hQ L' := BalancedTensor.tmul r a
  have hleft : kappaLeft j hj Q Λ Λc θ γ ν₀ hQ L'
      (DG.TensorProductOver.tmul (TensorProductAlgebra k Q Λ (θ + γ)) r ((κS).symm n)) =
        t ((κS) ((κS).symm n)) := kappaLeft_tmul j hj Q Λ Λc θ γ ν₀ hQ L' r ((κS).symm n)
  have ht : t ((κS) ((κS).symm n)) = t n := congrArg t ((κS).apply_symm_apply n)
  exact congrArg (kPsi Dc hQ hR hP hPL hκ) (hleft.trans ht)

/-- The Hom mate of a pure tensor, evaluated at a reflected cap element. -/
theorem mateTheta_tmul_symm_apply (g : G) (n : KD) (r : Kσ) :
    Θ (tm n g) r = TensorMate.postMap Spb g.toLin
      (kappaRight j hj Q Λ Λc θ γ ν₀ hQ L' (kPsiLift Dc hQ hR hP hPL hκ n r)) := by
  rw [TensorMate.mateTheta_tmul, TensorMate.thetaGen_apply]
  change TensorMate.postMap Spb g.toLin (kappaCut j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ
    (DG.TensorProductOver.tmul _ _ _)) = _
  rw [kappaCut_apply]
  apply congrArg (TensorMate.postMap Spb g.toLin)
  apply congrArg (kappaRight j hj Q Λ Λc θ γ ν₀ hQ L')
  exact kPsi_kappaLeft_tmul_symm hQ L' hR hP hPL hκ r n

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
private theorem op_top_e_smul_capGen (s : Seq (stendhalWeight ℓ (θ + γ))) (v : L') :
    (op (top (e s)) • capG s v : Kσ) = capG s v :=
  (op_e_smul_capGen (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (ν₀ := ν₀) s s
    (midCPos j s) (toCapCoef v)).trans (ite_eq_left rfl)

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. The plus side of the Hom square at
a loading `s` sees the `S`-factor only through `e(s)`. -/
theorem capHomPlusCut_mateTheta_e_smul (g : G) (n : KD) (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hsr : IsRedOrdered s) (v : L') :
    Πp (Θ (tm (top (e s) • n) g)) ⟨s, hsr⟩ (toWindowCoef v) =
      Πp (Θ (tm n g)) ⟨s, hsr⟩ (toWindowCoef v) := by
  refine capHomPlusCut_mateTheta_eq_of_capGen hQ L' hR hP hPL hκ X _ _ s hsr v ?_
  refine (mateTheta_tmul_symm_apply hQ L' hR hP hPL hκ X g _ _).trans ?_
  refine Eq.trans ?_ (mateTheta_tmul_symm_apply hQ L' hR hP hPL hκ X g _ _).symm
  rw [kPsiLift_smul, op_top_e_smul_capGen L']

/-- The cut side of the Hom square at a loading is the cut projection of the image of
the `S`-factor under the map induced by `y ↦ y • g(1 ⊠ v)`. -/
theorem cutResLoadingHomEquiv_tmul_symm (g : G) (n : KD)
    (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) (v : L') :
    (Πc (Δ (tm n g)) s (toWindowCoef v)).val =
      CutProj s (((kappaSFunctor j hj Q Λ θ γ hQ).map (rmul (ModuleCat.of Dc Rx)
        (kbUnitEval (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
          (ν₀ := ν₀) L' X g v))).hom ((κS).symm n)) := by
  apply congrArg (CutProj s)
  rfl

/-- The cut projection at a loading absorbs the idempotent of that loading. -/
theorem cutResProj_top_e_smul (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s})
    (x : KCutStd j hj Q Λ θ γ Rx hQ) :
    CutProj s (top (e s.1) • x) = CutProj s x := by
  change cutLoadingProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
      (ν₀ := ν₀) Xw hQ s.1 s.2
      (kCutStdAction j hj Q Λ θ γ Rx hQ (top (e s.1)) x) =
    cutLoadingProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
      (ν₀ := ν₀) Xw hQ s.1 s.2 x
  refine (congrArg (cutLoadingProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) Xw hQ s.1 s.2) (LinearMap.congr_fun (kCutStdAction_e Rx hQ s.1) x)).trans ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (cutLoadingAct_idem (Q := Q) (Λ := Λ)
    (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s.1 x))

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. The cut side of the Hom square at
a loading `s` sees the `S`-factor only through `e(s)`. -/
theorem cutResLoadingHomEquiv_e_smul (g : G) (n : KD)
    (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) (v : L') :
    (Πc (Δ (tm (top (e s.1) • n) g)) s (toWindowCoef v)).val =
      (Πc (Δ (tm n g)) s (toWindowCoef v)).val := by
  refine (cutResLoadingHomEquiv_tmul_symm hQ L' X g _ s v).trans
    (Eq.trans ?_ (cutResLoadingHomEquiv_tmul_symm hQ L' X g n s v).symm)
  let φ := ((kappaSFunctor j hj Q Λ θ γ hQ).map (rmul (ModuleCat.of Dc Rx)
    (kbUnitEval (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
      (ν₀ := ν₀) L' X g v))).hom
  let y : KCutStd j hj Q Λ θ γ Rx hQ := φ ((κS).symm n)
  have hy : φ ((κS).symm (top (e s.1) • n)) = top (e s.1) • y :=
    (congrArg φ (LinearEquiv.map_smul (κS).symm _ n)).trans (LinearMap.map_smul φ _ _)
  exact (congrArg (fun z => CutProj s z) hy).trans (cutResProj_top_e_smul hQ X s y)

/-- The leading cut component of the Hom mate is additive in its input. -/
theorem capHomPlusCut_mateTheta_add (t₁ t₂ : DG.TensorProductOver Dc Sb G)
    (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) (w : WindowCoef Q Λc ν₀ L') :
    Πp (Θ (t₁ + t₂)) s w = Πp (Θ t₁) s w + Πp (Θ t₂) s w :=
  (congrArg (fun f => Πp f s w) (AddMonoidHom.map_add _ t₁ t₂)).trans
    (LinearMap.congr_fun (congrFun (capHomPlusCut_add hQ L' hR hP hPL hκ X (Θ t₁) (Θ t₂)) s) w)

/-- The leading cut component of the Hom mate vanishes on the zero input. -/
theorem capHomPlusCut_mateTheta_zero
    (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) (w : WindowCoef Q Λc ν₀ L') :
    Πp (Θ 0) s w = 0 :=
  (congrArg (fun f => Πp f s w) (AddMonoidHom.map_zero _)).trans
    (LinearMap.congr_fun (congrFun (capHomPlusCut_zero hQ L' hR hP hPL hκ X) s) w)

/-- The normalized Hom square at a loading and a coefficient, for one input. -/
def LeadingSquareAt (c : k) (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s})
    (v : L') (t : DG.TensorProductOver Dc Sb G) : Prop :=
  (Πp (Θ t) s (toWindowCoef v)).val = c • (Πc (Δ t) s (toWindowCoef v)).val

theorem leadingSquareAt_zero (c : k) (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s})
    (v : L') : LeadingSquareAt hQ L' hR hP hPL hκ X c s v 0 := by
  unfold LeadingSquareAt
  refine (congrArg Subtype.val (capHomPlusCut_mateTheta_zero hQ L' hR hP hPL hκ X s
    (toWindowCoef v))).trans ?_
  have h0 : Πc (Δ 0) = 0 := (congrArg Πc (AddMonoidHom.map_zero _)).trans (AddEquiv.map_zero _)
  refine Eq.trans ?_ (congrArg (fun z => c • (z s (toWindowCoef v)).val) h0).symm
  exact (smul_zero c).symm

theorem leadingSquareAt_add (c : k) (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s})
    (v : L') (t₁ t₂ : DG.TensorProductOver Dc Sb G)
    (h₁ : LeadingSquareAt hQ L' hR hP hPL hκ X c s v t₁)
    (h₂ : LeadingSquareAt hQ L' hR hP hPL hκ X c s v t₂) :
    LeadingSquareAt hQ L' hR hP hPL hκ X c s v (t₁ + t₂) := by
  unfold LeadingSquareAt at h₁ h₂ ⊢
  refine (congrArg Subtype.val (capHomPlusCut_mateTheta_add hQ L' hR hP hPL hκ X t₁ t₂ s
    (toWindowCoef v))).trans ?_
  have hΔ : Πc (Δ (t₁ + t₂)) = Πc (Δ t₁) + Πc (Δ t₂) :=
    (congrArg Πc (AddMonoidHom.map_add _ _ _)).trans (AddEquiv.map_add _ _ _)
  refine Eq.trans ?_ (congrArg (fun z => c • (z s (toWindowCoef v)).val) hΔ).symm
  exact (congrArg₂ (· + ·) h₁ h₂).trans (smul_add c _ _).symm

/-- The coefficient map `y ↦ g(y ⊠ v)` intertwines the action of the input algebra of the
cut. -/
theorem coef_concatIdem_smul (g : G) (w : Seq (cutHeadWeight + cutTailWeight)) (x : Dc)
    (v : L') :
    (show CutInput Q (cutLabels j hj Λ) θ γ Rx from
      coef g (show Dc from concatIdem (Q := stendhalQ Q (cutLabels j hj Λ)) w •
        (show CutInput Q (cutLabels j hj Λ) θ γ Dc from x)) v) =
      concatIdem (Q := stendhalQ Q (cutLabels j hj Λ)) w •
        (show CutInput Q (cutLabels j hj Λ) θ γ Rx from coef g x v) := by
  let d : Dc := cutInputMap Q (cutLabels j hj Λ) θ γ (concatIdem w)
  change (g (show Kb from midSpectTmul (k := k) (d * x) v) : X) =
    (plusOuterIncl j hj Q Λ Λc θ γ ν₀ d • (g (show Kb from midSpectTmul (k := k) x v) : X))
  rw [← plusOuterIncl_smul_midSpectTmul]
  exact g.toLin.map_smul _ _

theorem leadingSquareAt_e_smul_iff (c : k) (g : G) (n : KD)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s) (v : L') :
    LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v (tm (top (e s) • n) g) ↔
      LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v (tm n g) := by
  unfold LeadingSquareAt
  exact Iff.of_eq (congrArg₂ (fun a b => a = c • b)
    (congrArg Subtype.val (capHomPlusCut_mateTheta_e_smul hQ L' hR hP hPL hκ X g n s hsr v))
    (cutResLoadingHomEquiv_e_smul hQ L' X g n ⟨s, hsr⟩ v))

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. The normalized square at a loading
whose prefix lies in the first block, on a suffix generator `ψ(u)⁻¹ 1 ⊗ x` with any
coefficient `x`. Either `x` is supported at the inverse-shuffled loading, and
`mateTheta_leading_supportedShuffle` applies, or `g(x' ⊠ v) = 0` for its component `x'`
there, and both classes vanish. -/
theorem leadingSquareAt_shuffle (g : G) (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hsr : IsRedOrdered s) (hs : PrefixInFirstBlock j hj θ s) (hr : j < ℓ)
    (u : Shuffle (Seq.card_add' cutHeadWeight cutTailWeight)) (x : Dc) (v : L') :
    LeadingSquareAt hQ L' hR hP hPL hκ X
      (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k) ⟨s, hsr⟩ v
      (tm (top (ψw (shufWord u).reverse) • kCutUnit j hj Q Λ θ γ Dc hQ x) g) := by
  let c : k := (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k)
  let l := cutLoading j hj θ γ s
  let w := (shufWord u).reverse
  let ε := concatIdem (Q := stendhalQ Q (cutLabels j hj Λ)) (u.1 • l)
  let y : Dc := ε • (show CutInput Q (cutLabels j hj Λ) θ γ Dc from x)
  have hinv : (wordProd (cutHeadWeight + cutTailWeight).card w)⁻¹ • l = u.1 • l := by
    rw [wordProd_reverse, inv_inv, (shufWord_spec u).2]
  have hxy : concatIdem (Q := stendhalQ Q (cutLabels j hj Λ))
        ((wordProd (cutHeadWeight + cutTailWeight).card w)⁻¹ • l) •
        (show CutInput Q (cutLabels j hj Λ) θ γ Dc from x) =
      concatIdem (Q := stendhalQ Q (cutLabels j hj Λ))
        ((wordProd (cutHeadWeight + cutTailWeight).card w)⁻¹ • l) •
        (show CutInput Q (cutLabels j hj Λ) θ γ Dc from y) := by
    rw [hinv]
    change ε • (show CutInput Q (cutLabels j hj Λ) θ γ Dc from x) =
      ε • ε • (show CutInput Q (cutLabels j hj Λ) θ γ Dc from x)
    rw [smul_smul, (concatIdem_idem (Q := stendhalQ Q (cutLabels j hj Λ)) (u.1 • l)).eq]
  have hmul (z : Dc) : (top (e s) • (top (ψw w) • kCutUnit j hj Q Λ θ γ Dc hQ z) : KD) =
      top (e s * ψw w) • (show KD from
        cutStandardUnit Q (cutLabels j hj Λ) θ γ Dc z) := by
    rw [← mul_smul]
    simp only [tensorOfKLR, map_mul]
    rfl
  have he : (top (e s) • (top (ψw w) • kCutUnit j hj Q Λ θ γ Dc hQ x) : KD) =
      top (e s) • (top (ψw w) • kCutUnit j hj Q Λ θ γ Dc hQ y) := by
    exact (hmul x).trans <| (kCutStd_smul_e_mul_ψw_unit Dc hQ s w x).trans <|
      (cutStandardAction_loadedWord_unit_eq_of_projection hQ l w x y hxy).trans
        ((hmul y).trans (kCutStd_smul_e_mul_ψw_unit Dc hQ s w y)).symm
  suffices key : LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v
      (tm (top (ψw w) • kCutUnit j hj Q Λ θ γ Dc hQ y) g) by
    have h1 := (leadingSquareAt_e_smul_iff hQ L' hR hP hPL hκ X c g _ s hsr v).mpr key
    exact (leadingSquareAt_e_smul_iff hQ L' hR hP hPL hκ X c g _ s hsr v).mp
      ((congrArg (fun n => LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v (tm n g)) he).mpr h1)
  by_cases hx : ε • (show CutInput Q (cutLabels j hj Λ) θ γ Rx from coef g y v) ≠ 0
  · exact mateTheta_leading_supportedShuffle hQ L' hR hP hPL hκ X g s hsr hs hr u y v hx
  have hεy : ε • (show CutInput Q (cutLabels j hj Λ) θ γ Rx from coef g y v) =
      (show CutInput Q (cutLabels j hj Λ) θ γ Rx from coef g y v) := by
    rw [coef_concatIdem_smul L' X g (u.1 • l) x v, smul_smul,
      (concatIdem_idem (Q := stendhalQ Q (cutLabels j hj Λ)) (u.1 • l)).eq]
  have hcoef : (coef g y v : X) = 0 := hεy.symm.trans (not_not.mp hx)
  let f := Θ (tm (top (ψw w) • kCutUnit j hj Q Λ θ γ Dc hQ y) g)
  obtain ⟨a, ha⟩ := kPsiLift_ψw_kCutUnit_capGen hQ L' hR hP hPL hκ s w y v
  have hz : capHomPlusPiEquiv hQ L' hR hP hPL hκ X f s (toWindowCoef v) = 0 := by
    apply EndCornerPart.ext
    refine (capHomPlusPiEquiv_capGen hQ L' hR hP hPL hκ X f s v).trans ?_
    refine (congrArg (PTE X) ((mateTheta_tmul_symm_apply hQ L' hR hP hPL hκ X g _ _).trans
      (congrArg (fun z => TensorMate.postMap Spb g.toLin
        (kappaRight j hj Q Λ Λc θ γ ν₀ hQ L' z)) ha))).trans ?_
    refine (plusTensorEquiv_postMap_kappaRight_unit hQ L' X g a y v).trans ?_
    exact (congrArg (fun z => plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ a
      (plusStandardUnit (N := Xw) hQ z)) hcoef).trans
        ((congrArg _ (LinearMap.map_zero _)).trans (LinearMap.map_zero _))
  have hp : Πp f ⟨s, hsr⟩ (toWindowCoef v) = 0 := by
    change (WTop s hsr) (Submodule.Quotient.mk
      (capHomPlusPiEquiv hQ L' hR hP hPL hκ X f s (toWindowCoef v))) = 0
    refine (congrArg (fun z => (WTop s hsr) (Submodule.Quotient.mk z)) hz).trans ?_
    exact (congrArg (WTop s hsr) (Submodule.Quotient.mk_zero _)).trans (LinearEquiv.map_zero _)
  have hc0 := (cutResLoadingHomEquiv_tmul_unit hQ L' X g (top (ψw w)) y v ⟨s, hsr⟩).trans <|
    (congrArg (fun z => cutResProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) Xw hQ ⟨s, hsr⟩ (show KCutStd j hj Q Λ θ γ Rx hQ from
        top (ψw w) • kCutUnit j hj Q Λ θ γ Rx hQ z)) hcoef).trans <|
    (congrArg (cutResProj (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) Xw hQ ⟨s, hsr⟩)
      ((congrArg (fun z : KCutStd j hj Q Λ θ γ Rx hQ => top (ψw w) • z)
        (LinearMap.map_zero (kCutUnit j hj Q Λ θ γ Rx hQ))).trans
        (smul_zero (M := TensorProductAlgebra k Q Λ (θ + γ))
          (A := KCutStd j hj Q Λ θ γ Rx hQ) _))).trans
      (AddMonoidHom.map_zero _)
  exact (congrArg Subtype.val hp).trans ((smul_zero c).symm.trans (congrArg (c • ·) hc0.symm))

/-- The normalized square at a loading holds for every input once it holds on the suffix
generators `ψ(u)⁻¹ 1 ⊗ x` of every shuffle `u`: both sides see the `S`-factor only through
`e(s)`, which decomposes into such generators. -/
theorem leadingSquareAt_of_shuffle (c : k) (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hsr : IsRedOrdered s) (v : L')
    (hgen : ∀ (g : G) (u : Shuffle (Seq.card_add' cutHeadWeight cutTailWeight)) (x : Dc),
      LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v
        (tm (top (ψw (shufWord u).reverse) • kCutUnit j hj Q Λ θ γ Dc hQ x) g))
    (t : DG.TensorProductOver Dc Sb G) :
    LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v t := by
  induction t using DG.TensorProductOver.induction_on with
  | zero => exact leadingSquareAt_zero hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v
  | add t₁ t₂ h₁ h₂ => exact leadingSquareAt_add hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v t₁ t₂ h₁ h₂
  | tmul b g =>
    obtain ⟨n, rfl⟩ := (κS).symm.surjective b
    refine (leadingSquareAt_e_smul_iff hQ L' hR hP hPL hκ X c g n s hsr v).mp ?_
    obtain ⟨x, hx⟩ := cutStandardAction_e_eq_sum_shuffle hQ (cutLoading j hj θ γ s)
      (show CutStandard Q (cutLabels j hj Λ) θ γ Dc from n)
    have hn : (top (e s) • n : KD) = ∑ u, top (e s) • (top (ψw (shufWord u).reverse) •
        kCutUnit j hj Q Λ θ γ Dc hQ (x u)) := by
      refine (congrArg (fun φ => φ n) (kCutStdAction_e Dc hQ s)).trans
        (hx.trans (Finset.sum_congr rfl fun u _ => ?_))
      have hm : (top (e s) • (top (ψw (shufWord u).reverse) •
          kCutUnit j hj Q Λ θ γ Dc hQ (x u)) : KD) =
          top (e s * ψw (shufWord u).reverse) • (show KD from
            cutStandardUnit Q (cutLabels j hj Λ) θ γ Dc (x u)) := by
        rw [← mul_smul]
        simp only [tensorOfKLR, map_mul]
        rfl
      exact (hm.trans (kCutStd_smul_e_mul_ψw_unit Dc hQ s _ (x u))).symm
    refine (congrArg (fun n => LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v (tm n g)) hn).mpr
      ?_
    refine Finset.sum_induction _ (fun n => LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v
      (tm n g)) (fun n₁ n₂ h₁ h₂ => ?_) ?_ (fun u _ => ?_)
    · change LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v
        (DG.TensorProductOver.tmul Dc ((κS).symm (n₁ + n₂)) g)
      rw [map_add, DG.TensorProductOver.add_tmul]
      exact leadingSquareAt_add hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v _ _ h₁ h₂
    · change LeadingSquareAt hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v
        (DG.TensorProductOver.tmul Dc ((κS).symm 0) g)
      rw [map_zero, DG.TensorProductOver.zero_tmul]
      exact leadingSquareAt_zero hQ L' hR hP hPL hκ X c ⟨s, hsr⟩ v
    · exact (leadingSquareAt_e_smul_iff hQ L' hR hP hPL hκ X c g _ s hsr v).mpr (hgen g u (x u))

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. At a red-ordered loading whose prefix
lies in the first block, with red strands after the cut, the Hom mate and the cut class of
every input agree in the leading cut corner up to the normalization scalar
`leadingTraceRescale s`. -/
theorem mateTheta_leading_square_of_prefixInFirstBlock (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hsr : IsRedOrdered s) (hs : PrefixInFirstBlock j hj θ s) (hr : j < ℓ) (v : L')
    (t : DG.TensorProductOver Dc Sb G) :
    LeadingSquareAt hQ L' hR hP hPL hκ X
      (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k) ⟨s, hsr⟩ v t :=
  leadingSquareAt_of_shuffle hQ L' hR hP hPL hκ X _ s hsr v
    (fun g u x => leadingSquareAt_shuffle hQ L' hR hP hPL hκ X g s hsr hs hr u x v) t

omit [DecidableEq I] in
/-- A shuffle of two blocks whose second block is empty is the identity. -/
theorem shuffle_eq_one_of_right_zero {n n' N : ℕ} {h : n + n' = N} (u : Shuffle h)
    (h0 : n' = 0) : u.1 = 1 := by
  have hm (z : Fin N) : z.val < n := by omega
  have hmono : StrictMono (u.1⁻¹ : Equiv.Perm (Fin N)) := by
    intro z z' hz
    exact u.2.1 (show (⟨z.val, hm z⟩ : Fin n) < ⟨z'.val, hm z'⟩ from hz)
  have he := Subsingleton.elim (hmono.orderIsoOfSurjective _ u.1⁻¹.surjective)
    (OrderIso.refl _)
  have hinv : u.1⁻¹ = 1 := by
    ext x
    exact congrArg Fin.val (congrArg (fun φ : Fin N ≃o Fin N => φ x) he)
  exact inv_eq_one.mp hinv

omit [DecidableEq I] in
/-- At the last cut `j = ℓ`, a loading whose prefix lies in the first block has no strands
after the cut. -/
theorem card_cutTailWeight_eq_zero (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hs : PrefixInFirstBlock j hj θ s) (hr : ¬ j < ℓ) :
    Multiset.card cutTailWeight = 0 ∧
      midPos j s = Multiset.card ((stendhalWeight j θ).map
        (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))) := by
  have hjl : j = ℓ := le_antisymm hj (not_lt.mp hr)
  have hmid : midPos j s = Multiset.card (stendhalWeight ℓ (θ + γ)) := by
    unfold midPos
    rw [dite_eq_right hr]
  have hle := Multiset.card_le_card hs
  rw [Seq.card_prefixWt, hmid] at hle
  simp only [Multiset.card_map, stendhalWeight, Multiset.card_add, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.card_add] at hle ⊢
  rw [hmid]
  simp only [stendhalWeight, Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]
  subst hjl
  omega

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. At the last cut `j = ℓ`, a loading
whose prefix lies in the first block is a full prefix, and the Hom square at it commutes
for every input. -/
theorem mateTheta_leading_square_of_prefixInFirstBlock_last
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (hs : PrefixInFirstBlock j hj θ s) (hr : ¬ j < ℓ) (v : L')
    (t : DG.TensorProductOver Dc Sb G) :
    LeadingSquareAt hQ L' hR hP hPL hκ X 1 ⟨s, hsr⟩ v t := by
  obtain ⟨h0, hfull⟩ := card_cutTailWeight_eq_zero s hs hr
  refine leadingSquareAt_of_shuffle hQ L' hR hP hPL hκ X _ s hsr v (fun g u x => ?_) t
  have hu : shufWord u = [] := by
    unfold shufWord
    rw [shuffle_eq_one_of_right_zero u h0]
    exact canWord_one _
  have key : ∀ w : List ℕ, w = [] → LeadingSquareAt hQ L' hR hP hPL hκ X 1 ⟨s, hsr⟩ v
      (tm (top (ψw w.reverse) • kCutUnit j hj Q Λ θ γ Dc hQ x) g) := by
    rintro w rfl
    exact (mateTheta_leading_identity_fullPrefix hQ L' hR hP hPL hκ X g s hsr hs hfull x v).trans
      (one_smul k _).symm
  exact key _ hu

/-- The normalization scalar of the trace square at a loading. -/
def traceSquareScalar (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) : kˣ :=
  if j < ℓ then leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s.1 else 1

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. The normalized Hom square commutes at
every red-ordered loading, for every input. -/
theorem mateTheta_normalized_leading_square (t : DG.TensorProductOver Dc Sb G)
    (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) (v : WindowCoef Q Λc ν₀ L') :
    (Πp (Θ t) s v).val = (traceSquareScalar (Q := Q) (θ := θ) (γ := γ) (ν₀ := ν₀) (hj := hj)
      hκ s : k) • (Πc (Δ t) s v).val := by
  obtain ⟨s, hsr⟩ := s
  by_cases hs : PrefixInFirstBlock j hj θ s
  · by_cases hr : j < ℓ
    · have hsc : (traceSquareScalar (Q := Q) (θ := θ) (γ := γ) (ν₀ := ν₀) (hj := hj) hκ
          ⟨s, hsr⟩ : k) = (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k) :=
        congrArg Units.val (ite_eq_left hr)
      exact (mateTheta_leading_square_of_prefixInFirstBlock hQ L' hR hP hPL hκ X s hsr hs hr
        v t).trans (congrArg (fun a : k => a • (Πc (Δ t) ⟨s, hsr⟩ v).val) hsc).symm
    · have hsc : (traceSquareScalar (Q := Q) (θ := θ) (γ := γ) (ν₀ := ν₀) (hj := hj) hκ
          ⟨s, hsr⟩ : k) = 1 :=
        (congrArg Units.val (ite_eq_right hr)).trans Units.val_one
      exact (mateTheta_leading_square_of_prefixInFirstBlock_last hQ L' hR hP hPL hκ X s hsr
        hs hr v t).trans (congrArg (fun a : k => a • (Πc (Δ t) ⟨s, hsr⟩ v).val) hsc).symm
  · exact mateTheta_leading_of_not_prefixInFirstBlock hQ L' hR hP hPL hκ X t ⟨s, hsr⟩ hs _ v

/-- **Webster v3, §7.3, Lemma 7.19, trace half at the cut.** The Hom mate
`S ⊗_D Hom(K_b, X) → Hom_{T⁺}(K^σ, S₊ ⊗_E X)` is bijective, under the route hypothesis
`hlay` (right orthogonality of the head layers at every red-ordered loading) and the route
hypotheses of the reflected cap adjunction. -/
theorem mateTheta_bijective
    (hlay : ∀ s : Seq (stendhalWeight ℓ (θ + γ)), IsRedOrdered s →
      HeadLayersRightOrthogonal (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
        (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ s (WindowCoef Q Λc ν₀ L')) :
    Function.Bijective Θ :=
  mateTheta_bijective_of_normalized_leading_square hQ L' hR hP hPL hκ X hlay
    (traceSquareScalar (Q := Q) (θ := θ) (γ := γ) (ν₀ := ν₀) (hj := hj) hκ)
    (mateTheta_normalized_leading_square hQ L' hR hP hPL hκ X)

end LeadingGenerators

end Categorification.Stendhal.CupCap
