/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowConcatAffine

/-!
# The action of the window algebra through the common span map

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the `W`-linearity
of (T)).

Let `g` be an element of the affine KLR algebra of `(μ, μ*)`. On the identity-shuffle span at
the cut of `S_cut(Res X)`, let `g` act by the window factor `ε` of its middle-block reading,
followed by `e(l) = e(pre l) ⊗ e(suf l)` for the cut loading `l`. The common span map
`windowCommonSpanMap` (`Φ⋆`) carries this action to the action of the window `ι_s(g)` on the
layer `N` of the induced model of `S_+(X)` (`windowCommonSpanMap_window_smul`). The proof
transports the window part of (T_w) (`leadingTopOneSpanEquiv_head_window_smul`) to the common
datum, applies the left linearity of `Ξ` (`indMackeyLeftMap_smul`), and identifies the
concatenation with `ι_s(g)` (`windowConcatElement_eq_windowAffine`).

Webster's proof does not spell this out. No new hypothesis.

## Main results

* `Stendhal.CupCap.leadingSpanLayerMapOf_apply`,
  `Stendhal.CupCap.leadingTopOneOf_head_window_smul`,
  `Stendhal.CupCap.windowAffine_mem_mackeyFilt_common`,
  `Stendhal.CupCap.windowCommonSpanMap_window_smul`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

section Generic

variable {R V M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M₁]
  [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- `mapEquivSubtypeMap` of a composite `f(p) ≃ p ≃ p₂ ≃ g(p₂)` is `g ∘ L`. -/
theorem mapEquivSubtypeMap_trans_apply (p : Submodule R V) (f : V →ₗ[R] M₁)
    (hf : Function.Injective f) (p₂ : Submodule R M₃) (g : M₃ →ₗ[R] M₂)
    (hg : Function.Injective g) (L : p ≃ₗ[R] p₂) (y : p) :
    mapEquivSubtypeMap p f hf (p₂.map g)
        ((Submodule.equivMapOfInjective f hf p).symm.trans
          (L.trans (Submodule.equivMapOfInjective g hg p₂))) y = g (L y) := by
  rw [mapEquivSubtypeMap_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply]
  rfl

end Generic

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "φ" => cutToPlusColour (I := I) j hj
set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δP" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) (ν₀ + γ))
set_option hygiene false in
local notation "αC" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δC" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (ℓ - j) γ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)

variable {ν ν' : Multiset (I ⊕ Fin (j + (2 + (ℓ - j))))}

omit [DecidableEq I] in
/-- `leadingQuad_α_eq_map` for top weights equal to those of the window loading. -/
theorem leadingQuad_α_eq_map_of_eq (s : Seq (stendhalWeight ℓ (θ + γ)))
    (w : Seq (stendhalWeight 2 ν₀))
    (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
    (hν : ν = Seq.prefixWt (windowLoading j hj θ γ ν₀ s w)
        (midPos j s + Multiset.card (stendhalWeight 2 ν₀)) (midPos_add_le_card (hj := hj) s))
    (hν' : ν' = Seq.suffixWt (windowLoading j hj θ γ ν₀ s w)
        (midPos j s + Multiset.card (stendhalWeight 2 ν₀)) (midPos_add_le_card (hj := hj) s))
    (q : MackeyQuad ν ν' αP δP) (hq : q.β = (stendhalWeight 2 ν₀).map (windowColour j hj))
    (q' : MackeyQuad (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
        (midPos_le_card_cut s))
      (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut s)) αC δC)
    (hq' : q'.β = 0) : q'.α.map φ = q.α := by
  subst hν hν'
  exact leadingQuad_α_eq_map s w hs q hq q' hq'

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Yc" => CutInput Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
set_option hygiene false in
local notation "Nₒ" => CutInput Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
  (BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ)
set_option hygiene false in
local notation "Inner" => CutInput Q (blocksTailLabels (plusBlockLabels Λ Λc j hj)) ν₀ γ
  (BlocksInner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X))

variable {ν ν' : Multiset (I ⊕ Fin (j + (2 + (ℓ - j))))}
  {μ μ' : Multiset (I ⊕ Fin (j + (ℓ - j)))}

/-- `leadingSpanLayerMapOf` is `Ξ_q ∘ leadingTopOneOf`. -/
theorem leadingSpanLayerMapOf_apply (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (q : {q : MackeyQuad ν ν' αP δP // Multiset.card q.β = Multiset.card (stendhalWeight 2 ν₀)})
    (hsum : αP + δP = ν + ν') (hq : q.1.β = (stendhalWeight 2 ν₀).map (windowColour j hj))
    (q' : {q' : MackeyQuad μ μ' αC δC // Multiset.card q'.β = 0}) (hsum' : αC + δC = μ + μ')
    (hγ : q'.1.γ.map φ = q.1.γ) (hδ : q'.1.δ.map φ = q.1.δ)
    (hmem : ∀ x : Inner,
      x ∈ botBlocksCorner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
        (PlusInput Q Λ Λc j hj θ ν₀ γ X) q.1 ↔
      innerToRes j hj Q Λ Λc θ γ ν₀ X x ∈ botCorner Sc q'.1 Yc)
    (hg : ∀ (t : TensorKLR Sc q'.1.γ q'.1.δ) (n : botCorner Sc q'.1 Yc),
      (plusBotCornerEquivOf X hQ q.1 hq q'.1 hmem).symm (t • n) =
        tensorRelabel (cutPlusRelabel j hj Q Λ Λc hγ) (cutPlusRelabel j hj Q Λ Λc hδ) t •
          (plusBotCornerEquivOf X hQ q.1 hq q'.1 hmem).symm n)
    (y : mackeyTopOneSpan (Q := Sc) q'.1 Yc) :
    leadingSpanLayerMapOf X hQ hsc hsp q hsum hq q' hsum' hγ hδ hmem hg y =
      indMackeyLeftMap (Q := Sp) hsum Nₒ q.1 q.2
        (leadingTopOneOf X hQ q.1 hq q'.1 hγ hδ hmem hg y : MackeyLeftInd Sp Nₒ q.1) := by
  exact mapEquivSubtypeMap_trans_apply (mackeyTopOneSpan (Q := Sc) q'.1 Yc)
    (indMackeyLeftMap (Q := Sc) hsum' Yc q'.1 q'.2)
    (indMackeyLeftMap_injective_of_klrSymm _ Yc hsc q') (mackeyTopOneSpan (Q := Sp) q.1 Nₒ)
    (indMackeyLeftMap (Q := Sp) hsum Nₒ q.1 q.2)
    (indMackeyLeftMap_injective_of_klrSymm hsum Nₒ hsp q)
    (leadingTopOneOf X hQ q.1 hq q'.1 hγ hδ hmem hg) y

/-- **(T_w), window part, for any top weights equal to those of the window loading**:
`leadingTopOneSpanEquiv_head_window_smul` for `leadingTopOneOf`. -/
theorem leadingTopOneOf_head_window_smul (s : Seq (stendhalWeight ℓ (θ + γ)))
    (w : Seq (stendhalWeight 2 ν₀))
    (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
    (hν : ν = Seq.prefixWt (windowLoading j hj θ γ ν₀ s w)
        (midPos j s + Multiset.card (stendhalWeight 2 ν₀)) (midPos_add_le_card (hj := hj) s))
    (hν' : ν' = Seq.suffixWt (windowLoading j hj θ γ ν₀ s w)
        (midPos j s + Multiset.card (stendhalWeight 2 ν₀)) (midPos_add_le_card (hj := hj) s))
    (q : MackeyQuad ν ν' αP δP) (hq : q.β = (stendhalWeight 2 ν₀).map (windowColour j hj))
    (q' : MackeyQuad (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
        (midPos_le_card_cut s))
      (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut s)) αC δC)
    (hq' : q'.β = 0) (hγ : q'.γ.map φ = q.γ) (hδ : q'.δ.map φ = q.δ)
    (hmem : ∀ x : Inner,
      x ∈ botBlocksCorner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
        (PlusInput Q Λ Λc j hj θ ν₀ γ X) q ↔
      innerToRes j hj Q Λ Λc θ γ ν₀ X x ∈ botCorner Sc q' Yc)
    (hg : ∀ (t : TensorKLR Sc q'.γ q'.δ) (n : botCorner Sc q' Yc),
      (plusBotCornerEquivOf X hQ q hq q' hmem).symm (t • n) =
        tensorRelabel (cutPlusRelabel j hj Q Λ Λc hγ) (cutPlusRelabel j hj Q Λ Λc hδ) t •
          (plusBotCornerEquivOf X hQ q hq q' hmem).symm n)
    (hα : q'.α.map φ = q.α) (hγδ : (q'.γ + q'.δ).map φ = q.γ + q.δ)
    (x : KLRAlgebra k Sc q'.α)
    (b : KLRAlgebra k (stendhalQ Q (blocksTailLabels (plusBlockLabels Λ Λc j hj)))
      ((stendhalWeight 2 ν₀).map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))))
    (r : KLRAlgebra k Sc (q'.γ + q'.δ)) (y y' : mackeyTopOneSpan (Q := Sc) q' Yc)
    (hy : (y' : MackeyLeftInd Sc Yc q') =
      ((castAlg Sc q'.h₁ (concat Sc q'.α q'.β (x ⊗ₜ (1 : KLRAlgebra k Sc q'.β))) ⊗ₜ
        castAlg Sc q'.h₂ r : TensorKLR Sc _ _) •
        (topOneCornerEquiv q' Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
          (BalancedTensor.mapRight (plusWindowEnd X s q' b)
            ((topOneCornerEquiv q' Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
          MackeyLeftInd Sc Yc q'))) :
    (leadingTopOneOf X hQ q hq q' hγ hδ hmem hg y' : MackeyLeftInd Sp Nₒ q) =
      ((castAlg Sp q.h₁ (concat Sp q.α q.β (relabelHom (cutPlusRelabel j hj Q Λ Λc hα) x ⊗ₜ
            relabelHom (windowConcatRelabel Q Λ Λc q hq) b)) ⊗ₜ
          castAlg Sp q.h₂ (relabelHom (cutPlusRelabel j hj Q Λ Λc hγδ) r) : TensorKLR Sp _ _) •
        (leadingTopOneOf X hQ q hq q' hγ hδ hmem hg y : MackeyLeftInd Sp Nₒ q)) := by
  subst hν hν'
  exact leadingTopOneSpanEquiv_head_window_smul X hQ s w hs q hq q' hq' x b r y y' hy

/-! ### The common datum -/

section Common

variable (s : Seq (stendhalWeight ℓ (θ + γ)))
  (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

set_option hygiene false in
local notation "preC" => Seq.prefixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "sufC" => Seq.suffixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "q₁" => (cutLeadingQuad j hj θ γ s h).1
set_option hygiene false in
local notation "q⋆" => (windowCommonQuad j hj θ γ ν₀ s h).1

/-- The window `ι_s(g)` preserves the Mackey filtration at the cut `|windowPrefixWt s|`. -/
theorem windowAffine_mem_mackeyFilt_common (g : Rw) (c : ℕ) (y : KLRAlgebra k Sp (αP + δP))
    (hy : y ∈ mackeyFilt k Sp (αP + δP) (Multiset.card (windowPrefixWt j hj ν₀ s))
      (Multiset.card αP) c) :
    windowAffine j hj Q Λ Λc θ γ ν₀ s g * y ∈
      mackeyFilt k Sp (αP + δP) (Multiset.card (windowPrefixWt j hj ν₀ s))
        (Multiset.card αP) c := by
  rw [← card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s] at hy ⊢
  exact preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g _ c y hy

/-- The common span map is `Ξ_{q⋆} ∘ leadingTopOneOf`. -/
theorem windowCommonSpanMap_apply (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (y : mackeyTopOneSpan (Q := Sc) q₁ Yc) :
    windowCommonSpanMap X hQ s hs h hsc hsp y =
      indMackeyLeftMap (Q := Sp) (windowPrefixWt_add_windowSuffixWt s) Nₒ q⋆
        (windowCommonQuad j hj θ γ ν₀ s h).2
        (leadingTopOneOf X hQ q⋆ rfl q₁ (windowCommonQuad_γ s h) (windowCommonQuad_δ s h)
          (windowCommonQuad_mem X hQ s hs h) (windowCommonQuad_symm_smul X hQ s hs h) y :
          MackeyLeftInd Sp Nₒ q⋆) :=
  leadingSpanLayerMapOf_apply X hQ hsc hsp _ _ rfl _ _ _ _ _ _ y

/-- **The action of the window algebra through the common span map** (Webster v3, Lemma 7.19,
trace half, step L5): `Φ⋆` carries `e(l) · ε_{g̃}` on the identity-shuffle span at the cut of
`S_cut(Res X)` to the action of the window `ι_s(g)` on the layer `N` of the induced model of
`S_+(X)`, for every `g` in the affine KLR algebra of `(μ, μ*)` and `g̃` its middle-block
reading. -/
theorem windowCommonSpanMap_window_smul (hsc : KLRSymm Sc) (hsp : KLRSymm Sp) (g : Rw)
    (y y' : mackeyTopOneSpan (Q := Sc) q₁ Yc)
    (hy : (y' : MackeyLeftInd Sc Yc q₁) =
      (((e preC : KLRAlgebra k Sc _) ⊗ₜ (e sufC : KLRAlgebra k Sc _) : TensorKLR Sc _ _) •
        (topOneCornerEquiv q₁ Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
          (BalancedTensor.mapRight
            (plusWindowEnd X s q₁ (windowBlockElement j hj Q Λ Λc ν₀ g))
            ((topOneCornerEquiv q₁ Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
          MackeyLeftInd Sc Yc q₁))) :
    windowCommonSpanMap X hQ s hs h hsc hsp y' =
      indMackeyLayerAct Nₒ (windowAffine j hj Q Λ Λc θ γ ν₀ s g)
        (windowAffine_mem_mackeyFilt_common s g) (Multiset.card (stendhalWeight 2 ν₀))
        (windowCommonSpanMap X hQ s hs h hsc hsp y) := by
  have hα : (q₁).α.map φ = q⋆.α :=
    leadingQuad_α_eq_map_of_eq s (windowSeqWitness ν₀) hs (windowPrefixWt_eq s _)
      (windowSuffixWt_eq s _) q⋆ rfl q₁ rfl
  have hγδ : ((q₁).γ + (q₁).δ).map φ = q⋆.γ + q⋆.δ :=
    map_add_eq_of_map_eq j hj (windowCommonQuad_γ s h) (windowCommonQuad_δ s h)
  have hel : ((e preC : KLRAlgebra k Sc _) ⊗ₜ (e sufC : KLRAlgebra k Sc _) :
      TensorKLR Sc _ _) =
      castAlg Sc (q₁).h₁ (concat Sc (q₁).α (q₁).β (castAlg Sc (leadingQuad'_α_eq s q₁ rfl)
        (e preC : KLRAlgebra k Sc _) ⊗ₜ (1 : KLRAlgebra k Sc (q₁).β))) ⊗ₜ
      castAlg Sc (q₁).h₂ (castAlg Sc (q₁).h₂.symm (e sufC : KLRAlgebra k Sc _)) := by
    rw [castAlg_concat_e_prefixSeq_cutLoading s q₁ rfl, castAlg_castAlg_symm]
  have hL := leadingTopOneOf_head_window_smul X hQ s (windowSeqWitness ν₀) hs
    (windowPrefixWt_eq s _) (windowSuffixWt_eq s _) q⋆ rfl q₁ rfl (windowCommonQuad_γ s h)
    (windowCommonQuad_δ s h) (windowCommonQuad_mem X hQ s hs h)
    (windowCommonQuad_symm_smul X hQ s hs h) hα hγδ _ (windowBlockElement j hj Q Λ Λc ν₀ g) _
    y y' (hy.trans (congrArg (· • _) hel))
  have hz := (windowConcatElement_apply (Q := Q) (Λ := Λ) (Λc := Λc) s q⋆
    (windowPrefixWt_add_windowSuffixWt s) rfl q₁ rfl hα hγδ g).symm.trans
    (windowConcatElement_eq_windowAffine (Q := Q) (Λ := Λ) (Λc := Λc) s q⋆
      (windowPrefixWt_add_windowSuffixWt s) rfl q₁ rfl hα hγδ hQ hs rfl rfl g)
  refine (windowCommonSpanMap_apply X hQ s hs h hsc hsp y').trans ?_
  refine (congrArg (indMackeyLeftMap (Q := Sp) (windowPrefixWt_add_windowSuffixWt s) Nₒ q⋆
    (windowCommonQuad j hj θ γ ν₀ s h).2) hL).trans ?_
  refine (indMackeyLeftMap_smul _ Nₒ _ _ _ _).trans ?_
  refine (LinearMap.congr_fun (indMackeyLayerAct_congr Nₒ _ hz _
    (windowAffine_mem_mackeyFilt_common s g)) _).trans ?_
  exact congrArg _ (windowCommonSpanMap_apply X hQ s hs h hsc hsp y).symm

end Common

end Categorification.Stendhal.CupCap
