/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyOuterConj
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyWindowPieces

/-!
# Ext vanishing from the cap coefficients to the lower head-strand layers

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: the window corner
of the outer Mackey layer `c < N` of `𝕊(S_+ X)` at the end of the window is the direct sum of
its parts on the suffix-fixed terms. On a term whose suffix is not the common suffix `t₀` of the
window loadings the window acts by zero, and on the others, moved to the cut `|ν|`
(`windowCutAct_outerMap`), all Ext groups from the cap coefficients to its corner vanish
(`kerKilled_endCornerSub_range_window`). So they vanish on the window corners of the outer layers
`c < N` (`kerKilled_windowLayerCorner`), hence on the head-strand layers `m ≥ 1`
(`allExtVanish_headLayer`). In particular these layers are right orthogonal to the cap
coefficients (`isRightOrthogonal_headLayer`), and the route hypothesis `HeadLayersRightOrthogonal`
holds for them (`headLayersRightOrthogonal_windowCoef`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

/- See `CupCapHeadLayerMackeyInnerPieces`. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "CupCap"

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA IsRightOrthogonal
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Lp" => plusBlockLabels Λ Λc j hj
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "nCut" => midPos j s + Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "N" => Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "oC" => Sum.map (id : I → I) (Fin.cast (plusBlock_card j hj).symm) ∘ oldColour j hj
set_option hygiene false in
local notation "πW" => (Seq.prefixWt s (midPos j s) (midPos_le j s)).map oC
set_option hygiene false in
local notation "WW" => (stendhalWeight 2 ν₀).map (windowColour j hj)
set_option hygiene false in
local notation "νP" => windowPrefixWt j hj ν₀ s
set_option hygiene false in
local notation "νS" => windowSuffixWt j hj s

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower
  botNModuleRight botNModuleRight_isScalarTower mackeySpectatorModule mackeySpectator_isScalarTower

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "OI" c:max => CutOuterIndex (a := j) (b := 2 + (ℓ - j)) θ (ν₀ + γ) νP νS c

set_option hygiene false in
local notation:max "LC[" c "]" => cutLayerCast Q Lp θ (ν₀ + γ) Bp
  (card_windowPrefixWt (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) s).symm c

set_option hygiene false in
local notation "V" c:max => SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp nCut c)
  (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp nCut c)

set_option hygiene false in
local notation "Y" c:max => SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp (Multiset.card νP) c)
  (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp (Multiset.card νP) c)

set_option hygiene false in
local notation "f" p:max => cutInputOrderedOuterMap Q Lp θ (ν₀ + γ) Bp (Sigma.fst p)
  (Sigma.snd p) (windowPrefixWt_add_windowSuffixWt s)

set_option hygiene false in
local notation:max "χ[" c "]" => windowCutAct j hj Q Λ Λc θ γ ν₀ X hQ s c
set_option hygiene false in
local notation:max "fO[" p "]" => cutInputOrderedOuterMap Q Lp θ (ν₀ + γ) Bp (Sigma.fst p)
  (Sigma.snd p) (windowPrefixWt_add_windowSuffixWt s)
set_option hygiene false in
local notation "eR" => redOrderedKLR k Q Λc ν₀
set_option hygiene false in
local notation:max "PC[" c ", " p "]" => cutOuterPiece Q Lp θ (ν₀ + γ) Bp c
  (windowPrefixWt_add_windowSuffixWt s) (Sigma.fst p) (Sigma.snd p)


set_option hygiene false in
local notation "WE" => windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s
set_option hygiene false in
local notation:max "ψV[" c "]" => windowLayerHomAt j hj Q Λ Λc θ γ ν₀ X hQ s c
set_option hygiene false in
local notation "π" => (stendhalOfKLR Q Λc ν₀).toRingHom
set_option hygiene false in
local notation "hπ" => stendhalOfKLR_surjective Q Λc ν₀
set_option hygiene false in
local notation "hE" => windowEndAt_ker_smul (j := j) (hj := hj) (Q := Q) (Λ := Λ)
  (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s
set_option hygiene false in
local notation:max "GV[" c "]" => cutMackeyFilt Q Lp θ (ν₀ + γ) Bp nCut c
set_option hygiene false in
local notation:max "FV[" c "]" => cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp nCut c
set_option hygiene false in
local notation:max "hG[" c "]" =>
  fun g _ hv => plusMackeyFilt_insertMap j hj Q Λ Λc θ γ ν₀ hQ X s g (c := c) hv
set_option hygiene false in
local notation:max "hF[" c "]" => fun (g : Rw) v hv => windowEndAt_mem_lower X hQ s c g v hv
set_option hygiene false in
local notation "AE" => AllExtVanish (StendhalAlgebra k Q Λc ν₀) (WindowCoef Q Λc ν₀ L')
set_option hygiene false in
local notation "hAE" => AllExtVanish.extensionClosed (StendhalAlgebra k Q Λc ν₀)
  (WindowCoef Q Λc ν₀ L')
set_option hygiene false in
local notation "good" p:max => windowSuffixLoading j hj θ γ ν₀ s = seqCast p.1.val.h₂ p.2

theorem windowLayerHomAt_comm (c : ℕ) (g : Rw) : ψV[c] eR * ψV[c] g = ψV[c] g * ψV[c] eR :=
  subLayerHom_comm _ _ _ eR (windowEndAt_comm X hQ s) g

theorem windowLayerHomAt_one_mul (c : ℕ) : ψV[c] 1 * ψV[c] eR = ψV[c] eR :=
  subLayerHom_one_mul _ _ _ eR (windowEndAt_one_mul X hQ s)

/-- The kernel of `W → T̃^{μ μ*}` kills the window corner of the layer `c`. -/
theorem windowLayerHomAt_ker_smul (c : ℕ) (a : Rw) (ha : π a = 0)
    (x : EndCornerPart ψV[c] (ψV[c] eR) (windowLayerHomAt_comm X hQ s c)
      (windowLayerHomAt_one_mul X hQ s c)) : a • x = 0 :=
  layerCorner_ker_smul WE eR redOrderedKLR_mul_self (windowEndAt_comm X hQ s)
    (windowEndAt_one_mul X hQ s) π hE _ _ a ha x

/-- The kernel of `W → T̃^{μ μ*}` kills the window corner of the layer `c` moved to the cut. -/
theorem windowCutAct_ker_smul (c : ℕ) (a : Rw) (ha : π a = 0)
    (x : EndCornerPart χ[c] (χ[c] eR) (windowCutAct_comm X hQ s c)
      (windowCutAct_one_mul X hQ s c)) : a • x = 0 :=
  conjEnd_ker_smul ψV[c] (LC[c]).symm eR (windowLayerHomAt_comm X hQ s c)
    (windowLayerHomAt_one_mul X hQ s c) π (windowLayerHomAt_ker_smul X hQ s c) a ha x

/-- The window idempotent kills a suffix-fixed term whose suffix is not the common suffix of
the window loadings. -/
theorem windowLayerHomAt_idem_eq_zero (c : ℕ) (p : OI c) (hp : ¬ good p) :
    ∀ y ∈ windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c p, ψV[c] eR y = 0 := by
  intro y hy
  have hy' : (LC[c]).symm y ∈ LinearMap.range fO[p] :=
    (windowOuterPiece_map_symm X hQ s c p).le (Submodule.mem_map_of_mem hy)
  obtain ⟨v, hv⟩ := hy'
  have h0 : χ[c] eR (fO[p] v) = 0 :=
    (windowCutAct_outerMap X hQ s c eR p v).trans (ite_eq_right_iff.2 fun h => (hp h).elim)
  have e1 : (LC[c]).symm (ψV[c] eR y) = 0 :=
    (conjEnd_apply_map ψV[c] (LC[c]).symm eR y).symm.trans
      ((congrArg (χ[c] eR) hv).symm.trans h0)
  exact (LinearEquiv.map_eq_zero_iff _).1 e1

variable {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc ν₀) L']

/-- **All Ext groups from the cap coefficients to the window corner of a suffix-fixed term with
the common suffix vanish** (Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half):
moved to the cut `|ν|`, it is the corner of the image of the term
(`kerKilled_endCornerSub_range_window`). -/
theorem layerPieceCornerSatisfies_windowOuterPiece (c : ℕ) (hc : c < N) (p : OI c)
    (hp : good p)
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    LayerPieceCornerSatisfies WE eR redOrderedKLR_mul_self (windowEndAt_comm X hQ s)
      (windowEndAt_one_mul X hQ s) π hπ hE (Orth := AE)
      (G := GV[c]) (F := FV[c]) hG[c] hF[c]
      (windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c p)
      (fun g _ hy => windowLayerAct_mem_windowOuterPiece X hQ s g c p hy) :=
  kerKilled_endCornerSub_of_conj ψV[c] (LC[c]).symm eR (windowLayerHomAt_comm X hQ s c)
    (windowLayerHomAt_one_mul X hQ s c) π hπ (windowLayerHomAt_ker_smul X hQ s c) hAE
    (fun g _ hy => windowLayerAct_mem_windowOuterPiece X hQ s g c p hy)
    (windowCutAct_mem_range X hQ s c p) (windowOuterPiece_map_symm X hQ s c p)
    (kerKilled_endCornerSub_range_window Q θ (ν₀ + γ) Bp p.1 p.2
      (windowPrefixWt_add_windowSuffixWt s) hQ (p := πW) p.1.val.h₁ χ[c]
      (fun g => e (windowPrefixLoading j hj s) ⊗ₜ windowElement j hj Q Λ Λc ν₀ g)
      (fun g v => (windowCutAct_outerMap X hQ s c g p v).trans
        ((ite_eq_left_iff.2 fun hn => (hn hp).elim).trans
          (congrArg (fun z => fO[p] (z • v))
            (castAlg_symm_castAlg_eq (Q := Sp) p.1.val.h₁ rfl p.1.val.h₁.symm _))))
      (windowPrefixLoading j hj s) (fun _ => rfl) (windowCutAct_comm X hQ s c)
      (windowCutAct_one_mul X hQ s c) (windowCutAct_ker_smul X hQ s c) hc hL')

/-- **All Ext groups from the cap coefficients to the window corner of the outer Mackey layer
`c < N` at the end of the window vanish** (Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19,
trace half): it is the direct sum of its parts on the suffix-fixed terms, which are zero or have
this property (`layerPieceCornerSatisfies_windowOuterPiece`). -/
theorem kerKilled_windowLayerCorner (c : ℕ) (hc : c < N)
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    LayerCornerSatisfies WE eR redOrderedKLR_mul_self (windowEndAt_comm X hQ s)
      (windowEndAt_one_mul X hQ s) π hπ hE (Orth := AE)
      (G := GV[c]) (F := FV[c]) hG[c] hF[c] := by
  classical
  exact kerKilled_layerCorner_of_pieces WE eR redOrderedKLR_mul_self (windowEndAt_comm X hQ s)
    (windowEndAt_one_mul X hQ s) π hπ hE hAE (G := GV[c]) (F := FV[c]) hG[c] hF[c]
    (windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c)
    (fun p g _ hy => windowLayerAct_mem_windowOuterPiece X hQ s g c p hy)
    (fun p => good p) (iSupIndep_windowOuterPiece X hQ s c)
    (fun v => windowLayerAct_mem_iSup_windowOuterPiece X hQ s eR c v)
    (fun p hp => windowLayerHomAt_idem_eq_zero X hQ s c p hp)
    (fun p hp => layerPieceCornerSatisfies_windowOuterPiece X hQ s c hc p hp hL')

/-- **All Ext groups from the cap coefficients to the head-strand layers `m ≥ 1` of `e'_s S_+(X)`
vanish** (Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half): for `m ≤ N`
the layer is the window corner of the outer Mackey layer `N - m`
(`headLayerCutMackeyCornerEquiv`, `kerKilled_windowLayerCorner`), and beyond it is zero. -/
theorem allExtVanish_headLayer (m : ℕ) (hm : 1 ≤ m)
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    letI := headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m
    AE (headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m) := by
  by_cases hmN : m ≤ N
  · exact ExtensionClosed.kerKilled_of_linearEquiv hAE _ _
      (headLayerCutMackeyCornerEquiv X hQ s m hmN).symm
      (kerKilled_windowLayerCorner X hQ s (N - m) (by omega) hL')
  · let _ := headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m
    have hbot : plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s m = ⊥ := by
      rw [plusHeadFilt, show N + 1 - m = 0 by omega, cutMackeyFiltLower_zero]
    have hF : endCornerSub _ _ (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)
        (plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s m) (plusHeadFilt_action X hQ s m) = ⊥ := by
      refine le_antisymm (fun x hx => ?_) bot_le
      have hx' : x.val ∈ plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s m := hx
      rw [hbot] at hx'
      exact (Submodule.mem_bot _).2 (EndCornerPart.ext ((Submodule.mem_bot k).1 hx'))
    have : Subsingleton (headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m) := by
      exact Submodule.subsingleton_iff_eq_bot.2
        ((congrArg (Submodule.map _) hF).trans (Submodule.map_bot _))
    exact ExtensionClosed.of_subsingleton hAE

/-- **The head-strand layers `m ≥ 1` of `e'_s S_+(X)` are right orthogonal to the cap
coefficients** (Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half): all Ext
groups from the cap coefficients to them vanish (`allExtVanish_headLayer`). -/
theorem isRightOrthogonal_headLayer (m : ℕ) (hm : 1 ≤ m)
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    letI := headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m
    IsRightOrthogonal (StendhalAlgebra k Q Λc ν₀) (WindowCoef Q Λc ν₀ L')
      (headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m) := by
  let _ := headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
    (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m
  have h : AE (headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m) := allExtVanish_headLayer X hQ s m hm hL'
  exact AllExtVanish.isRightOrthogonal h

/-- **The route hypothesis `HeadLayersRightOrthogonal` holds for the cap coefficients**
(Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half): the head-strand layers
from the first on are right orthogonal over `T̃^{μ μ*}` (`isRightOrthogonal_headLayer`). -/
theorem headLayersRightOrthogonal_windowCoef
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    HeadLayersRightOrthogonal (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s (WindowCoef Q Λc ν₀ L') :=
  headLayersRightOrthogonal_of_stendhal X hQ s fun m hm =>
    isRightOrthogonal_headLayer X hQ s m hm hL'

open CategoryTheory CategoryTheory.Abelian in
/-- **The projection of the window corner of `S₊ X` to its leading quotient induces a bijection
on every Ext group from the cap coefficients** (Webster, arXiv:1309.3796v3, §7.3, proof of
Lemma 7.19, trace half, Claim B): all Ext groups from the cap coefficients to the lower
head-strand layers vanish (`allExtVanish_headLayer`). No route hypothesis. -/
theorem plusWindowCorner_ext_bijective_windowCoef (n : ℕ)
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    letI := windowCornerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s
    Function.Bijective ((Ext.mk₀ (ModuleCat.ofHom (headFiltStendhal (j := j) (hj := hj) (Q := Q)
      (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s 1).mkQ)).postcomp
      (ModuleCat.of (StendhalAlgebra k Q Λc ν₀) (WindowCoef Q Λc ν₀ L')) (add_zero n)) :=
  plusWindowCorner_ext_bijective X hQ s n fun m hm _ =>
    ⟨allExtVanish_headLayer X hQ s m hm hL' n, allExtVanish_headLayer X hQ s m hm hL' (n + 1)⟩

end Categorification.Stendhal.CupCap
