/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMatePass
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowSuffix

/-!
# The normalized trace square on a supported suffix generator

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. For a red-ordered loading
`s` whose prefix lies in the first block and a cut shuffle `u` supported on the coefficient
`g(y ⊠ v)`, the Hom mate of the generator `(ψ(u)⁻¹ · 1) ⊗ g` and the cut class of the same
generator agree in the leading cut corner up to the normalization scalar
`leadingTraceRescale s`.

The plus side is computed by `normPass_at_windowLoading` window by window; the comparison of
each window component with the cut class is `windowCommonCornerEquivOfBlock_suffix`.

## Main results

* `Stendhal.CupCap.windowTopCut_suffix_proj`: the window components of the plus class.
* `Stendhal.CupCap.mateTheta_leading_supportedShuffle`: the normalized square on a supported
  suffix generator.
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

open Classical in
private theorem cutCorner_val_eq_smul_of_windowProj (s : Seq (stendhalWeight ℓ (θ + γ)))
    (x y : CutCorner s) (c : k)
    (h : ∀ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w},
      WindowProj s w.1 x.val = c • WindowProj s w.1 y.val) :
    x.val = c • y.val := by
  have hS := cutWindowCorner_sum (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) Xw hQ s
  have hR := cutWindowCorner_redOrdered (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) Xw hQ s
  have hsum (z : CutCorner s) :
      (∑ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}, WindowProj s w.1) z.val =
        z.val :=
    (LinearMap.congr_fun (hS.symm.trans hR) z.val).trans z.prop
  have hxy : (∑ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}, WindowProj s w.1) x.val =
      c • (∑ w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}, WindowProj s w.1) y.val := by
    simp only [LinearMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => h w
  exact (hsum x).symm.trans (hxy.trans (congrArg (c • ·) (hsum y)))

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. On a supported suffix generator,
each red-ordered window component of the plus class of the normalized passage is the
normalization scalar times the window component of the pure cut suffix class. -/
theorem windowTopCut_suffix_proj (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hsr : IsRedOrdered s) (h : PrefixInFirstBlock j hj θ s)
    (w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}) (ρ : List ℕ)
    (i : Fin (cutLeadingQuad j hj θ γ s h).1.γ.card → I)
    (hρ : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s)
      (midPos_le_card_cut (j := j) s)).card
      (ρ ++ List.range' 0 (cutLeadingQuad j hj θ γ s h).1.γ.card))
    (u : Shuffle (Seq.card_add' cutHeadWeight cutTailWeight))
    (hu : u.1 = (wordProd (cutHeadWeight + cutTailWeight).card
      (shiftWord (midPos j s) (ρ ++ List.range' 0 (cutLeadingQuad j hj θ γ s h).1.γ.card)))⁻¹)
    (x : X)
    (hx : concatIdem (Q := stendhalQ Q (cutLabels j hj Λ)) (u.1 • cutLoading j hj θ γ s) •
      (show CutInput Q (cutLabels j hj Λ) θ γ Rx from x) ≠ 0) :
    WindowProj s w.1 ((WTop s hsr) (Submodule.Quotient.mk
        (EndCornerPart.mk ((WE s (redOrderedKLR k Q Λc ν₀))
          (plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ
            (normPass s (shiftWord (midPos j s) ρ) (midPos j s)
              (cutLeadingQuad j hj θ γ s h).1.γ.card i)
            (plusStandardUnit (N := Xw) hQ x)))
          (windowEndAt_redOrdered_idem Xw hQ s _)))).val =
      (∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
        WindowProj s w.1 (CutRes s hsr h (ρ ++ List.range' 0
          (cutLeadingQuad j hj θ γ s h).1.γ.card) u x) := by
  classical
  let d := (cutLeadingQuad j hj θ γ s h).1.γ.card
  let c := ∏ a, Ring.inverse (cupScalar Q ν₀ (i a))
  let z := plusActionCast j hj Q Λ Λc θ γ ν₀ Xw hQ
    (normPass s (shiftWord (midPos j s) ρ) (midPos j s) d i) (plusStandardUnit (N := Xw) hQ x)
  let er := WE s (redOrderedKLR k Q Λc ν₀)
  let hs : ∀ a : Fin m, a.val < midPos j s → ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j :=
    fun _ ha _ hu => red_lt_of_lt_midPos hsr hu ha
  let hsc := stendhalQ_symm Q (cutLabels j hj Λ) hQ
  let hsp := stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ
  have HB := windowCommonCornerEquivOfBlock_suffix Xw hQ s hs h hsc hsp hsr w.1 w.2
    (ρ ++ List.range' 0 d) hρ u hu (show Xw from x) hx
  obtain ⟨hup, hblock⟩ := HB
  let ep : EndCornerPart (WE s) er (windowEndAt_comm Xw hQ s)
      (windowEndAt_one_mul Xw hQ s) :=
    EndCornerPart.mk (er z) (windowEndAt_redOrdered_idem Xw hQ s z)
  have hproj := plusWindowTopCutEquiv_mk_proj (ν₀ := ν₀) Xw hQ s hs hsc hsp hsr w ep
  have hEq := windowCommonCornerEquiv_of_prefixInFirstBlock Xw hQ s hs h hsc hsp w.1 hsr w.2
  have hred : (e w.1 : KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)) *
      redOrderedKLR k Q Λc ν₀ = e w.1 := by
    change (e w.1 : KLRAlgebra k (stendhalQ Q Λc) _) * KLRAlgebra.eSum _
      (Finset.univ.filter fun z => IsRedOrdered z) = _
    rw [e_mul_eSum]
    exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
  have hpass : WE s (e w.1) z = c • plusGen s h w.1 (ρ ++ List.range' 0 d) x :=
    normPass_at_windowLoading hQ X s w.1 ρ d i (plusStandardUnit (N := Xw) hQ x)
  have hval : WE s (e w.1) ep.val = c • plusGen s h w.1 (ρ ++ List.range' 0 d) x :=
    (LinearMap.congr_fun (map_mul (WE s) (e w.1) (redOrderedKLR k Q Λc ν₀)) z).symm.trans
      ((congrArg (fun g => WE s g z) hred).trans hpass)
  let P := plusGen s h w.1 (ρ ++ List.range' 0 d) x
  let A := cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (midPos j s + windowWidth) windowWidth
  let B := cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (midPos j s + windowWidth) windowWidth
  have hmem : c • P ∈ A := Submodule.smul_mem _ c hup
  let z0 : SubLayer A B :=
    Submodule.Quotient.mk (⟨ep.val, plusWindowCornerFilt_top Xw hQ hsp s hs ep⟩ : A)
  have hstep : WL s (e w.1) z0 = (Submodule.Quotient.mk (⟨c • P, hmem⟩ : A) : SubLayer A B) :=
    congrArg Submodule.Quotient.mk (Subtype.ext hval)
  have hsmul : (Submodule.Quotient.mk (⟨c • P, hmem⟩ : A) : SubLayer A B) =
      c • (Submodule.Quotient.mk (⟨P, hup⟩ : A) : SubLayer A B) :=
    Submodule.Quotient.mk_smul _ c (⟨P, hup⟩ : A)
  have hidem : WL s (e w.1) (WL s (e w.1) z0) = WL s (e w.1) z0 :=
    (windowLayerAct_mul Xw hQ s (e w.1) (e w.1) windowWidth z0).trans
      (congrArg (fun g => WL s g z0) (e_mul_self w.1))
  have hA : WL s (e w.1) z0 = c • WL s (e w.1) (Submodule.Quotient.mk ⟨P, hup⟩) :=
    hidem.symm.trans ((congrArg (WL s (e w.1)) (hstep.trans hsmul)).trans
      ((WL s (e w.1)).map_smul c _))
  let EB := windowCommonCornerEquivOfBlock Xw hQ s hs h hsc hsp w.1 hsr w.2
  let t0 : LinearMap.range (WL s (e w.1)) :=
    ⟨WL s (e w.1) (Submodule.Quotient.mk ⟨P, hup⟩), LinearMap.mem_range_self _ _⟩
  have ht : (⟨WL s (e w.1) z0, LinearMap.mem_range_self _ _⟩ :
      LinearMap.range (WL s (e w.1))) = c • t0 := Subtype.ext hA
  have hcoord : (EB ⟨WL s (e w.1) z0, LinearMap.mem_range_self _ _⟩).1 = c • (EB t0).1 :=
    (congrArg (fun t => (EB t).1) ht).trans (congrArg Subtype.val (EB.map_smul c t0))
  refine hproj.trans ?_
  refine ((congrArg (fun φ => (φ ⟨WL s (e w.1) z0, LinearMap.mem_range_self _ _⟩).1)
    hEq).trans ?_)
  refine hcoord.trans ?_
  exact congrArg (c • ·) hblock

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. For a cut shuffle `u` supported on
the coefficient `g(y ⊠ v)`, the normalized Hom square commutes on the generator
`(ψ(u)⁻¹ · 1) ⊗ g` at the loading `s`, with the scalar `leadingTraceRescale s`. -/
theorem mateTheta_leading_supportedShuffle (g : G)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (hs : PrefixInFirstBlock j hj θ s) (hr : j < ℓ)
    (u : Shuffle (Seq.card_add' cutHeadWeight cutTailWeight)) (y : Dc) (v : L')
    (hx : concatIdem (Q := stendhalQ Q (cutLabels j hj Λ)) (u.1 • cutLoading j hj θ γ s) •
      (show CutInput Q (cutLabels j hj Λ) θ γ Rx from coef g y v) ≠ 0) :
    (Πp (Θ (DG.TensorProductOver.tmul Dc (SC (top (ψw (shufWord u).reverse)) y) g))
        ⟨s, hsr⟩ (toWindowCoef v)).val =
      (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k) •
        (Πc (Δ (DG.TensorProductOver.tmul Dc (SC (top (ψw (shufWord u).reverse)) y) g))
          ⟨s, hsr⟩ (toWindowCoef v)).val := by
  let p := midPos j s
  let d := (cutLeadingQuad j hj θ γ s hs).1.γ.card
  let c := (leadingTraceRescale (j := j) (hj := hj) (θ := θ) hκ s : k)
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
  have ha : top (ψw (shufWord u).reverse) = top (ψw (shiftWord p ρ ++ List.range' p d)) :=
    (castCut_affine_ψw (Λ := Λ) (hj := hj) (θ := θ) (γ := γ) (shufWord u).reverse).symm.trans <|
      (congrArg (fun z => castLabelsTensorProductAlgebra Q (Nat.add_sub_of_le hj) Λ (θ + γ)
        (affineToTensor Q (cutLabels j hj Λ) θ γ z)) hKLR).trans <|
        (congrArg (fun w => castLabelsTensorProductAlgebra Q (Nat.add_sub_of_le hj) Λ (θ + γ)
          (affineToTensor Q (cutLabels j hj Λ) θ γ (ψw w : KLRAlgebra k
          (stendhalQ Q (cutLabels j hj Λ)) (cutHeadWeight + cutTailWeight)))) hshift).trans
          (castCut_affine_ψw (Λ := Λ) (hj := hj) (θ := θ) (γ := γ) _)
  refine (congrArg (fun a => (Πp (Θ (DG.TensorProductOver.tmul Dc (SC a y) g))
        ⟨s, hsr⟩ (toWindowCoef v)).val =
      c • (Πc (Δ (DG.TensorProductOver.tmul Dc (SC a y) g)) ⟨s, hsr⟩ (toWindowCoef v)).val)
    ha).mpr ?_
  have hPlus := (capHomPlusCut_mateTheta_suffix_firstRed hQ L' hR hP hPL hκ X g s hsr
    (shiftWord p ρ) d p rfl hρ' i hb hi y v).2
  refine (congrArg (fun z => z.val) hPlus).trans ?_
  apply cutCorner_val_eq_smul_of_windowProj hQ X s
  intro w
  have hcc := cutResLoadingHomEquiv_tmul_unit hQ L' X g
    (top (ψw (shiftWord p ρ ++ List.range' p d))) y v ⟨s, hsr⟩
  have hk := cutResProj_suffixShuffle_kCutUnit (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
    (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Xw hQ ⟨s, hsr⟩ hs
    (ρ ++ List.range' 0 d) hred.validWord u hu (show Rx from coef g y v)
  have hk' : CutProj ⟨s, hsr⟩ (show KCutStd j hj Q Λ θ γ Rx hQ from
      top (ψw (shiftWord p ρ ++ List.range' p d)) • kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v)) =
      CutRes s hsr hs (ρ ++ List.range' 0 d) u (coef g y v) :=
    (congrArg (fun w' => CutProj ⟨s, hsr⟩ (show KCutStd j hj Q Λ θ γ Rx hQ from
      top (ψw w') • kCutUnit j hj Q Λ θ γ Rx hQ (coef g y v))) hshift.symm).trans hk.symm
  have hW := windowTopCut_suffix_proj hQ X s hsr hs w ρ i hred.validWord u hu (coef g y v) hx
  refine hW.trans ((congrArg (fun t : k => t • WindowProj s w.1
    (CutRes s hsr hs (ρ ++ List.range' 0 d) u (coef g y v))) hc).trans ?_)
  exact congrArg (fun z => c • WindowProj s w.1 z) (hcc.trans hk').symm

end LeadingGenerators

end Categorification.Stendhal.CupCap
