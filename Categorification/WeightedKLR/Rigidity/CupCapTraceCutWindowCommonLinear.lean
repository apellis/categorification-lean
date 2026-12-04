/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonSpec
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCutCorner
import Categorification.Algebra.OrthogonalIdempotentRangeIntertwine

/-!
# (T) is linear over the window algebra

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5: the isomorphism
(T) between the corner of the red-ordered window idempotent in the layer `N` of `𝕊(S_+ X)` and
the corner `e(l) · 𝕊Lay^c` of the layer `0` of `S_cut(Res X)` intertwines the window `ι_s(g)`
with the action of `g ∈ T^{Λc}(ν₀)` on `Res X`, for every `g` in the affine KLR algebra of the
window.

Blockwise (`windowCommonCornerEquivOfBlock_intertwine`): for red-ordered `w, w'`,
`T_{w'}(ι_s(e w') ι_s(g) x_w) = e_{w'} · g · T_w(x_w)`. The plus half comes from the action of
`windowAffine s (e w' g)` through the common span map (`windowCommonSpanMap_window_smul`) and
the characterization of `windowCommonPlusEquiv` by the layer map; the cut half from
`indMackeyLeftMap_cutWindowConj_general` and the characterization of `cutWindowSpanCornerEquiv`.
Then `orthRangeSumEquiv_intertwine` gives the statement for (T)
(`windowCommonRedOrderedEquiv_window`). No new hypothesis.

## Main results

* `Stendhal.indLayerAct_mul_of_eq`,
* `Stendhal.CupCap.windowCommonPlusEquiv_window`,
  `Stendhal.CupCap.cutWindowSpanCornerEquiv_window`,
  `Stendhal.CupCap.windowCommonCornerEquivOfBlock_intertwine`,
  `Stendhal.CupCap.windowCommonCornerEquiv_intertwine`,
  `Stendhal.CupCap.windowCommonRedOrderedEquiv_window`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

section Generic

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
  {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ

/-- The actions of the elements preserving the Mackey filtration on the layers of `Ind N`
compose by multiplication. -/
theorem indLayerAct_mul_of_eq {n : ℕ} {z z' z'' : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (hz' : PreservesMackeyFilt n (Multiset.card α) z')
    (hz'' : PreservesMackeyFilt n (Multiset.card α) z'') (hzz : z * z' = z'') (c : ℕ)
    (y : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c)) :
    indLayerAct hz c (indLayerAct hz' c y) = indLayerAct hz'' c y := by
  subst hzz
  induction y using Submodule.Quotient.induction_on with
  | H v =>
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact (mul_smul z z' (v : CutShuffle Q Λ θ β N)).symm

theorem coe_linearEquiv_apply_of_eq {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {A : Submodule R M} {B : Submodule R M'} {T T' : A ≃ₗ[R] B}
    (hT : T = T') (x : A) : (T x : M') = (T' x : M') := by
  rw [hT]

theorem eq_of_mem_range_of_subsingleton {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) [Subsingleton (LinearMap.range f)] {a b : M}
    (ha : a ∈ LinearMap.range f) (hb : b ∈ LinearMap.range f) : a = b :=
  congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : LinearMap.range f) ⟨b, hb⟩)

end Generic

namespace CupCap

open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "αC" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Yc" => CutInput Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ
set_option hygiene false in
local notation "Nₒ" => CutInput Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
set_option hygiene false in
local notation "Rx" => PlusRes j hj Q Λ Λc θ γ ν₀ X
set_option hygiene false in
local notation "PM" => plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
  (γ := γ) (ν₀ := ν₀) X

variable (s : Seq (stendhalWeight ℓ (θ + γ)))
  (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

set_option hygiene false in
local notation "nP" => Multiset.card (windowPrefixWt j hj ν₀ s)
set_option hygiene false in
local notation "cN" => Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "nC" => Multiset.card (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s))
set_option hygiene false in
local notation "hC" => Seq.card_prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "preC" => Seq.prefixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "sufC" => Seq.suffixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "q₁" => (cutLeadingQuad j hj θ γ s h).1
set_option hygiene false in
local notation "T'" => topOneCornerEquiv (cutLeadingQuad j hj θ γ s h).1 Yc
  (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
set_option hygiene false in
local notation "WL" => windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s
set_option hygiene false in
local notation "Ξc" => indMackeyLeftMap (Q := Sc)
  (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm Yc
  (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2

/-- **The plus half of (T_w) moved by the window** (Webster v3, Lemma 7.19, trace half, step
L5): `windowCommonPlusEquiv_{w'}(ι_s(e w') ι_s(g) x)` is
`e(l) · ε_{g̃'} (windowCommonPlusEquiv_w x)`
for `g' = e(w') g` and `g̃'` its middle-block reading. -/
theorem windowCommonPlusEquiv_window (hsc : KLRSymm Sc) (hsp : KLRSymm Sp) (g : Rw)
    (w w' : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (hwr' : IsRedOrdered w')
    (x : LinearMap.range (WL (e w) cN)) (y'' : mackeyTopOneSpan (Q := Sc) q₁ Yc)
    (hy'' : (y'' : MackeyLeftInd Sc Yc q₁) =
      (((e preC : KLRAlgebra k Sc _) ⊗ₜ (e sufC : KLRAlgebra k Sc _) : TensorKLR Sc _ _) •
        (T' (BalancedTensor.mapRight
            (plusWindowEnd X s q₁ (windowBlockElement j hj Q Λ Λc ν₀ (e w' * g)))
            ((T').symm (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x :
              mackeyTopOneSpan (Q := Sc) q₁ Yc))) : MackeyLeftInd Sc Yc q₁))) :
    (windowCommonPlusEquiv X hQ s hs h hsc hsp w' hsr hwr'
        ⟨WL (e w') cN (WL g cN (x : SubLayer _ _)), LinearMap.mem_range_self _ _⟩ :
        mackeyTopOneSpan (Q := Sc) q₁ Yc) = y'' := by
  have hex := exists_cutMackeyLayerMap_eq (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
    (windowLoading j hj θ γ ν₀ s w) (windowLoading_mem_cutOrderedLoadings hsr hwr) nP cN
    (cutLayerCornerCast (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
      (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
      (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
        (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
          (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x))
  obtain ⟨u, hu, hmapu⟩ := hex
  have hc := cutLayerCornerCast_coe (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
    (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
    (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
      (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
        (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x)
  have hmap : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN u =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN (x : SubLayer _ _) :=
    hmapu.trans hc
  have hΦ := windowCommonSpanMap_windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x u hu hmap
  have hzP := windowAffine_mem_mackeyFilt_common (j := j) (hj := hj) (Q := Q) (Λ := Λ)
    (Λc := Λc) (θ := θ) (γ := γ) s (e w' * g)
  have hzM := preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s (e w' * g)
    (Multiset.card αP)
  have hel := preservesMackeyFilt_e (Q := Sp) (n := nP) (n'' := Multiset.card αP)
    (windowLoading j hj θ γ ν₀ s w')
  have hmul : (e (windowLoading j hj θ γ ν₀ s w') : KLRAlgebra k Sp _) *
      windowAffine j hj Q Λ Λc θ γ ν₀ s (e w' * g) =
      windowAffine j hj Q Λ Λc θ γ ν₀ s (e w' * g) := by
    rw [← windowAffine_e, ← windowAffine_mul, ← mul_assoc, e_mul_self]
  have hu'' : indLayerAct (N := Bp) hzP cN u ∈ LinearMap.range (indLayerAct (N := Bp) hel cN) :=
    ⟨indLayerAct (N := Bp) hzP cN u, indLayerAct_mul_of_eq hel hzP hzP hmul cN u⟩
  have hWL : cutLayerAct (Λ := plusBlockLabels Λ Λc j hj) hQ (N := Bp) hzM cN
      (x : SubLayer _ _) = WL (e w') cN (WL g cN (x : SubLayer _ _)) :=
    (congrArg (fun F => F x.1)
      (windowLayerAct_eq_cutLayerAct (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
        X hQ s (e w' * g) cN)).symm.trans
      (windowLayerAct_mul (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
        (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s (e w') g cN (x : SubLayer _ _)).symm
  have hmap'' : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
      (indLayerAct (N := Bp) hzP cN u) =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN
        (WL (e w') cN (WL g cN (x : SubLayer _ _))) :=
    (cutMackeyLayerMap_act hQ hzP cN u).trans
      ((congrArg (cutLayerAct (Λ := plusBlockLabels Λ Λc j hj) hQ (N := Bp) hzP cN) hmap).trans
        ((cutLayerIndexCast_act hQ (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) hzM hzP cN
          (x : SubLayer _ _)).symm.trans
          (congrArg (cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
            (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN) hWL)))
  have hΦ₂ := windowCommonSpanMap_windowCommonPlusEquiv X hQ s hs h hsc hsp w' hsr hwr'
    ⟨WL (e w') cN (WL g cN (x : SubLayer _ _)), LinearMap.mem_range_self _ _⟩
    (indLayerAct (N := Bp) hzP cN u) hu'' hmap''
  have hact := indLayerCastEquiv_act (N := Bp) hzP cN u
  have h4 := windowCommonSpanMap_window_smul (Λ := Λ) (Λc := Λc) X hQ s hs h hsc hsp
    (e w' * g) (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x :
      mackeyTopOneSpan (Q := Sc) q₁ Yc) y'' hy''
  have s0 : indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
      (indLayerAct (N := Bp) hzP cN u) =
      indMackeyLayerAct Nₒ (windowAffine j hj Q Λ Λc θ γ ν₀ s (e w' * g)) hzP cN
        (windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
          (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x :
            mackeyTopOneSpan (Q := Sc) q₁ Yc)) :=
    hact.trans (congrArg (indMackeyLayerAct Nₒ (windowAffine j hj Q Λ Λc θ γ ν₀ s (e w' * g))
      hzP cN) hΦ).symm
  have s1 := hΦ₂.trans (s0.trans h4.symm)
  exact windowCommonSpanMap_injective X hQ s hs h hsc hsp s1

set_option hygiene false in
local notation "Cl" => cutLayerAct (Q := Q) (Λ := cutLabels j hj Λ) (θ := θ) (β := γ) hQ
  (N := Rx)
  (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
    (cutLoading j hj θ γ s)) 0
set_option hygiene false in
local notation "CW" => cutWindowCorner Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ)
  (ν₀ := ν₀) X hQ s

omit [Module k X] [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
theorem plusMidEnd_comp_tensorOfKLR (g g' : Rw) :
    PM (tensorOfKLR Q Λc ν₀ g) ∘ₗ PM (tensorOfKLR Q Λc ν₀ g') =
      PM (tensorOfKLR Q Λc ν₀ (g * g')) := by
  have hm : tensorOfKLR Q Λc ν₀ g * tensorOfKLR Q Λc ν₀ g' = tensorOfKLR Q Λc ν₀ (g * g') := by
    simp only [tensorOfKLR, map_mul]
  exact LinearMap.ext fun x => (plusMidEnd_mul X _ _ x).trans
    (congrArg (fun u => PM u x) hm)

/-- `e_{w'} · g` on the cut corner is `e(l) · (e_{w'} g)`. -/
theorem cutWindowCorner_layerMap (g : Rw) (w' : Seq (stendhalWeight 2 ν₀))
    (z : SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx (midPos j s) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx (midPos j s) 0)) :
    CW (tensorOfKLR Q Λc ν₀ (e w'))
        (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0 z) =
      Cl (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ (e w' * g))) (midPos j s) 0 z) :=
by
  have h1 := cutStandardLayerMap_act (PM (tensorOfKLR Q Λc ν₀ (e w'))) 0 hQ
    (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
      (cutLoading j hj θ γ s))
    (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0 z)
  have h2 := cutStandardLayerMap_comp (midPos j s) 0 (PM (tensorOfKLR Q Λc ν₀ (e w')))
    (PM (tensorOfKLR Q Λc ν₀ g)) z
  have h3 := congrArg (fun F : Rx →ₗ[cutFactorAlgebra Q (cutLabels j hj Λ) θ γ] Rx =>
      cutStandardLayerMap F (midPos j s) 0 z)
    (plusMidEnd_comp_tensorOfKLR X (e w') g)
  refine h1.trans ?_
  exact congrArg _ (h2.trans h3)

/-- **The cut half of (T_w) moved by the window** (Webster v3, Lemma 7.19, trace half, step
L5): if `y₂ = e(l) · ε_{g̃'} y` for `g' = e(w') g`, then `cutWindowSpanCornerEquiv_{w'} y₂` is
`e_{w'} · g · cutWindowSpanCornerEquiv_w y`. -/
theorem cutWindowSpanCornerEquiv_window (hsc : KLRSymm Sc) (g : Rw)
    (w w' : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s)
    (y : LinearMap.range (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w
        (cutLeadingQuad j hj θ γ s h) (cutLeadingQuad_β s h)))
    (y₂ : LinearMap.range (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w'
        (cutLeadingQuad j hj θ γ s h) (cutLeadingQuad_β s h)))
    (hy₂ : ((y₂ : mackeyTopOneSpan (Q := Sc) q₁ Yc) : MackeyLeftInd Sc Yc q₁) =
      (((e preC : KLRAlgebra k Sc _) ⊗ₜ (e sufC : KLRAlgebra k Sc _) : TensorKLR Sc _ _) •
        (T' (BalancedTensor.mapRight
            (plusWindowEnd X s q₁ (windowBlockElement j hj Q Λ Λc ν₀ (e w' * g)))
            ((T').symm (y : mackeyTopOneSpan (Q := Sc) q₁ Yc))) : MackeyLeftInd Sc Yc q₁))) :
    (cutWindowSpanCornerEquiv X hQ s hs h hsc w' hsr y₂ : SubLayer _ _) =
      CW (tensorOfKLR Q Λc ν₀ (e w'))
        (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0
          (cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr y : SubLayer _ _)) := by
  have hvw := LinearEquiv.apply_symm_apply
    (indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0)
    (Ξc ((y : mackeyTopOneSpan (Q := Sc) q₁ Yc) : MackeyLeftInd Sc Yc q₁))
  have hcw := cutMackeyLayerMap_cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr y _ hvw
  have hzl := preservesMackeyFilt_e (Q := Sc) (n := nC) (n'' := Multiset.card αC)
    (cutLoading j hj θ γ s)
  have hconj := linearEquiv_conj_coe_apply T'
    ((BalancedTensor.mapRight (plusWindowEnd X s q₁
      (windowBlockElement j hj Q Λ Λc ν₀ (e w' * g)))).restrictScalars k)
    (y : mackeyTopOneSpan (Q := Sc) q₁ Yc)
  have hv₂ : indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0
      (indLayerAct (N := Rx) hzl 0
        (cutShuffleLayerMap (PM (tensorOfKLR Q Λc ν₀ (e w' * g))) nC 0
          ((indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0).symm
            (Ξc ((y : mackeyTopOneSpan (Q := Sc) q₁ Yc) : MackeyLeftInd Sc Yc q₁))))) =
      Ξc ((y₂ : mackeyTopOneSpan (Q := Sc) q₁ Yc) : MackeyLeftInd Sc Yc q₁) :=
    (indLayerCastEquiv_act hzl 0 _).trans
      ((congrArg (indMackeyLayerAct Yc (e (cutLoading j hj θ γ s)) hzl 0)
        ((indLayerCastEquiv_cutShuffleLayerMap (PM (tensorOfKLR Q Λc ν₀ (e w' * g))) nC 0
          _).trans
          ((congrArg (indMackeyLayerMap (cutInputHom (a := j) (r := ℓ - j) Q
            (cutLabels j hj Λ) θ γ (PM (tensorOfKLR Q Λc ν₀ (e w' * g)))) nC 0) hvw).trans
            (indMackeyLeftMap_cutWindowConj_general X hQ s (cutLeadingQuad j hj θ γ s h)
              (e w' * g) (y : mackeyTopOneSpan (Q := Sc) q₁ Yc)).symm))).trans
        ((indMackeyLeftMap_cutLoading_e_smul X s (cutLeadingQuad j hj θ γ s h) _).symm.trans
          (congrArg Ξc ((congrArg (fun t => ((e preC : KLRAlgebra k Sc _) ⊗ₜ
            (e sufC : KLRAlgebra k Sc _) : TensorKLR Sc _ _) • t) hconj).trans hy₂.symm))))
  have hc₂ := cutMackeyLayerMap_cutWindowSpanCornerEquiv X hQ s hs h hsc w' hsr y₂ _ hv₂
  have hM := (cutMackeyLayerMap_act hQ hzl 0 _).trans
    (congrArg (cutLayerAct (Λ := cutLabels j hj Λ) hQ (N := Rx) hzl 0)
      (cutMackeyLayerMap_cutShuffleLayerMap (PM (tensorOfKLR Q Λc ν₀ (e w' * g))) nC 0
        ((indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0).symm
          (Ξc ((y : mackeyTopOneSpan (Q := Sc) q₁ Yc) : MackeyLeftInd Sc Yc q₁)))))
  have hcast := (congrArg (cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0) hM).trans
    ((cutLayerIndexCast_act hQ hC hzl (preservesMackeyFilt_e (Q := Sc) (n := midPos j s)
      (n'' := Multiset.card αC) (cutLoading j hj θ γ s)) 0 _).trans
      (congrArg Cl (cutLayerIndexCast_layerMap hC (PM (tensorOfKLR Q Λc ν₀ (e w' * g))) 0 _)))
  exact hc₂.symm.trans (hcast.trans ((congrArg (fun z => Cl (cutStandardLayerMap
    (PM (tensorOfKLR Q Λc ν₀ (e w' * g))) (midPos j s) 0 z)) hcw).trans
    (cutWindowCorner_layerMap X hQ s g w' _).symm))

/-- The window comparison on the classes read off one identity-shuffle span element `y`:
if the plus layer map sends the `w`-component of the image of `y` to the `w`-component of
`uP`, and the cut layer map sends the image of `y` to `vC`, then the window comparison at the
red-ordered loading `w` sends the `w`-component of `uP` to that of `vC`. -/
theorem windowCommonCornerEquivOfBlock_of_span_window (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (w : Seq (stendhalWeight 2 ν₀)) (hwr : IsRedOrdered w)
    (y : mackeyTopOneSpan (Q := Sc) q₁ Yc)
    (uP : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (midPos j s + cN) cN)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp (midPos j s + cN) cN))
    (vC : SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx nC 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx nC 0))
    (hpuW : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
        ((indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN).symm
          (windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
            (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h)
              (cutLeadingQuad_β s h) y))) =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN (WL (e w) cN uP))
    (hcu : cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0
        ((indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0).symm (Ξc y.1)) = vC) :
    (windowCommonCornerEquivOfBlock X hQ s hs h hsc hsp w hsr hwr
        ⟨WL (e w) cN uP, LinearMap.mem_range_self _ _⟩).1 =
      CW (tensorOfKLR Q Λc ν₀ (e w)) (cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0 vC) := by
  let πP := cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
  let πC := cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0
  let aP := indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
  let aC := indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0
  let bP := cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
    (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN
  let bC := cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0
  let Φ := windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
  let uC := bC vC
  let z := cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h) (cutLeadingQuad_β s h) y
  let z' : LinearMap.range (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w
      (cutLeadingQuad j hj θ γ s h) (cutLeadingQuad_β s h)) := ⟨z, LinearMap.mem_range_self _ _⟩
  let xw := (⟨WL (e w) cN uP, LinearMap.mem_range_self _ _⟩ :
    LinearMap.range (WL (e w) cN))
  have hzP := preservesMackeyFilt_e (Q := Sp) (n := nP) (n'' := (αP).card)
    (windowLoading j hj θ γ ν₀ s w)
  let p := indLayerAct (N := Bp) hzP cN (aP.symm (Φ y))
  have hvalP : aP p = Φ z := by
    have hpact := windowCommonSpanMap_window_smul X hQ s hs h hsc hsp (e w) y z (by
      simp only [windowBlockElement_e]
      exact cutWindowSpanEnd_coe X hQ s w (cutLeadingQuad j hj θ γ s h) (cutLeadingQuad_β s h) y)
    have he := indMackeyLayerAct_congr Nₒ cN
      (windowAffine_e (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
        (θ := θ) (γ := γ) (ν₀ := ν₀) s w) (windowAffine_mem_mackeyFilt_common s (e w)) hzP
    exact (indLayerCastEquiv_act hzP cN _).trans
      ((congrArg _ (aP.apply_symm_apply (Φ y))).trans ((LinearMap.congr_fun he _).symm.trans hpact.symm))
  have hmapP : πP p = bP xw.1 :=
    (congrArg πP (aP.eq_symm_apply.mpr hvalP)).trans hpuW
  have hspan := windowCommonSpanMap_windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr
    xw p (LinearMap.mem_range_self _ _) hmapP
  have hz' : windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr xw = z' :=
    Subtype.ext (windowCommonSpanMap_injective (ν₀ := ν₀) X hQ s hs h hsc hsp (hspan.trans hvalP))
  refine (congrArg (fun t => (cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr t).1) hz').trans ?_
  let f := PM (tensorOfKLR Q Λc ν₀ (e w))
  have hzC := preservesMackeyFilt_e (Q := Sc) (n := nC) (n'' := (αC).card)
    (cutLoading j hj θ γ s)
  let v := aC.symm (Ξc y.1)
  let v' := indLayerAct (N := Rx) hzC 0 (cutShuffleLayerMap f nC 0 v)
  have hvalC : aC v' = Ξc z'.1.1 := by
    have hconj := indMackeyLeftMap_cutWindowConj_general X hQ s (cutLeadingQuad j hj θ γ s h) (e w) y
    simp only [windowBlockElement_e] at hconj
    have ha : aC (cutShuffleLayerMap f nC 0 v) =
        indMackeyLayerMap (cutInputHom Q (cutLabels j hj Λ) θ γ f) nC 0 (Ξc y.1) :=
      (indLayerCastEquiv_cutShuffleLayerMap f nC 0 v).trans
        (congrArg _ (aC.apply_symm_apply (Ξc y.1)))
    exact (indLayerCastEquiv_act hzC 0 _).trans ((congrArg _ ha).trans
      ((congrArg _ hconj.symm).trans
        (indMackeyLeftMap_cutWindowSpanEnd X hQ s w (cutLeadingQuad j hj θ γ s h) (cutLeadingQuad_β s h) y).symm))
  have hreadC := cutMackeyLayerMap_cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr z' v' hvalC
  refine hreadC.symm.trans ?_
  have hm := (cutMackeyLayerMap_act hQ hzC 0 _).trans
    (congrArg (cutLayerAct hQ hzC 0) (cutMackeyLayerMap_cutShuffleLayerMap f nC 0 v))
  have hv : πC v = vC := hcu
  have hz' := preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := (αC).card)
    (cutLoading j hj θ γ s)
  refine (congrArg bC (hm.trans (congrArg (cutLayerAct hQ hzC 0)
    (congrArg (cutStandardLayerMap f nC 0) hv)))).trans ?_
  refine (cutLayerIndexCast_act hQ hC hzC hz' 0 _).trans ?_
  refine (congrArg (cutLayerAct hQ hz' 0) (cutLayerIndexCast_layerMap hC f 0 _)).trans ?_
  exact (cutStandardLayerMap_act f 0 hQ _ uC).symm



/-- `windowCommonCornerEquivOfBlock_of_span_window` with the plus hypothesis on the whole
image of `y`. -/
theorem windowCommonCornerEquivOfBlock_of_span (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (w : Seq (stendhalWeight 2 ν₀)) (hwr : IsRedOrdered w)
    (y : mackeyTopOneSpan (Q := Sc) q₁ Yc)
    (uP : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (midPos j s + cN) cN)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp (midPos j s + cN) cN))
    (vC : SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx nC 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx nC 0))
    (hpu : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
        ((indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN).symm
          (windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp y)) =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN uP)
    (hcu : cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0
        ((indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0).symm (Ξc y.1)) = vC) :
    (windowCommonCornerEquivOfBlock X hQ s hs h hsc hsp w hsr hwr
        ⟨WL (e w) cN uP, LinearMap.mem_range_self _ _⟩).1 =
      CW (tensorOfKLR Q Λc ν₀ (e w)) (cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0 vC) := by
  let πP := cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
  let aP := indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
  let bP := cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
    (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN
  let Φ := windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
  let z := cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h)
    (cutLeadingQuad_β s h) y
  have hzP := preservesMackeyFilt_e (Q := Sp) (n := nP) (n'' := (αP).card)
    (windowLoading j hj θ γ ν₀ s w)
  let p := indLayerAct (N := Bp) hzP cN (aP.symm (Φ y))
  have hvalP : aP p = Φ z := by
    have hpact := windowCommonSpanMap_window_smul X hQ s hs h hsc hsp (e w) y z (by
      simp only [windowBlockElement_e]
      exact cutWindowSpanEnd_coe X hQ s w (cutLeadingQuad j hj θ γ s h) (cutLeadingQuad_β s h) y)
    have he := indMackeyLayerAct_congr Nₒ cN
      (windowAffine_e (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
        (θ := θ) (γ := γ) (ν₀ := ν₀) s w) (windowAffine_mem_mackeyFilt_common s (e w)) hzP
    exact (indLayerCastEquiv_act hzP cN _).trans
      ((congrArg _ (aP.apply_symm_apply (Φ y))).trans ((LinearMap.congr_fun he _).symm.trans hpact.symm))
  have hmapP : πP p = bP (WL (e w) cN uP) := by
    have he := windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN
    refine (cutMackeyLayerMap_act hQ hzP cN _).trans ?_
    refine (congrArg _ hpu).trans ?_
    exact (cutLayerIndexCast_act hQ (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s)
      _ hzP cN uP).symm.trans (congrArg bP (LinearMap.congr_fun he.symm uP))
  exact windowCommonCornerEquivOfBlock_of_span_window X hQ s hs h hsc hsp hsr w hwr y uP vC
    ((congrArg πP (aP.eq_symm_apply.mpr hvalP)).symm.trans hmapP) hcu

/-- For a full prefix the window comparison identifies the corresponding loaded
units. Both are obtained by projecting the same identity-shuffle span element
with the chosen red-ordered window loading. -/
theorem windowCommonCornerEquivOfBlock_fullPrefix_unit (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hfull : midPos j s = (αC).card) (hsr : IsRedOrdered s)
    (w : Seq (stendhalWeight 2 ν₀)) (hwr : IsRedOrdered w) (x : X) :
    let up := plusStandardUnit (N := X) hQ x
    let uc := cutStandardUnit Q (cutLabels j hj Λ) θ γ Rx (show Rx from x)
    ∃ (hp : up ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN)
      (hc : uc ∈ cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx nC 0),
      let uP := (cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN).symm
        (Submodule.Quotient.mk ⟨up, hp⟩)
      let uC := cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0
        (Submodule.Quotient.mk ⟨uc, hc⟩)
      (windowCommonCornerEquivOfBlock X hQ s hs h hsc hsp w hsr hwr
        ⟨WL (e w) cN uP, LinearMap.mem_range_self _ _⟩).1 =
        CW (tensorOfKLR Q Λc ν₀ (e w)) uC := by
  intro up uc
  have HH := windowCommonSpanMap_fullPrefix_unit (ν₀ := ν₀) X hQ s hs h hsc hsp hfull x
  obtain ⟨y, hp, hc, hpu, hcu⟩ := HH
  refine ⟨hp, hc, ?_⟩
  exact windowCommonCornerEquivOfBlock_of_span X hQ s hs h hsc hsp hsr w hwr y
    ((cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN).symm (Submodule.Quotient.mk ⟨up, hp⟩))
    (Submodule.Quotient.mk ⟨uc, hc⟩)
    (hpu.trans ((cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN).apply_symm_apply _).symm) hcu

/-- **(T_w) intertwines the window blockwise** (Webster v3, Lemma 7.19, trace half, step L5):
`T_{w'}(ι_s(e w') ι_s(g) x_w) = e_{w'} · g · T_w(x_w)` through the common leading datum. -/
theorem windowCommonCornerEquivOfBlock_intertwine (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (g : Rw) (w w' : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (hwr' : IsRedOrdered w')
    (x : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (midPos j s + cN) cN)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp (midPos j s + cN) cN)) :
    (windowCommonCornerEquivOfBlock X hQ s hs h hsc hsp w' hsr hwr'
        ⟨WL (e w') cN (WL g cN (WL (e w) cN x)), LinearMap.mem_range_self _ _⟩ :
        SubLayer _ _) =
      CW (tensorOfKLR Q Λc ν₀ (e w'))
        (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0
          (windowCommonCornerEquivOfBlock X hQ s hs h hsc hsp w hsr hwr
            ⟨WL (e w) cN x, LinearMap.mem_range_self _ _⟩ : SubLayer _ _)) := by
  have hex := exists_cutLoading_smul_topOneSpan X hQ s q₁ rfl
    (BalancedTensor.mapRight
      (plusWindowEnd X s q₁ (windowBlockElement j hj Q Λ Λc ν₀ (e w' * g)))
      ((T').symm (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr
        ⟨WL (e w) cN x, LinearMap.mem_range_self _ _⟩ : mackeyTopOneSpan (Q := Sc) q₁ Yc)))
  obtain ⟨y'', hy''⟩ := hex
  have hp := windowCommonPlusEquiv_window X hQ s hs h hsc hsp g w w' hsr hwr hwr'
    ⟨WL (e w) cN x, LinearMap.mem_range_self _ _⟩ y'' hy''
  exact cutWindowSpanCornerEquiv_window X hQ s hs h hsc g w w' hsr _ _
    ((congrArg Subtype.val hp).trans hy'')

open Classical in
/-- **(T_w) intertwines the window blockwise**, for every red-ordered `s`: through the common
leading datum when `PrefixInFirstBlock`, and trivially otherwise. -/
theorem windowCommonCornerEquiv_intertwine (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (g : Rw) (w w' : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (hwr' : IsRedOrdered w')
    (x : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (midPos j s + cN) cN)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp (midPos j s + cN) cN)) :
    (windowCommonCornerEquiv X hQ s hs hsc hsp w' hsr hwr'
        ⟨WL (e w') cN (WL g cN (WL (e w) cN x)), LinearMap.mem_range_self _ _⟩ :
        SubLayer _ _) =
      CW (tensorOfKLR Q Λc ν₀ (e w'))
        (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0
          (windowCommonCornerEquiv X hQ s hs hsc hsp w hsr hwr
            ⟨WL (e w) cN x, LinearMap.mem_range_self _ _⟩ : SubLayer _ _)) := by
  by_cases hb : PrefixInFirstBlock j hj θ s
  · have e1 := coe_linearEquiv_apply_of_eq
      (windowCommonCornerEquiv_of_prefixInFirstBlock X hQ s hs hb hsc hsp w' hsr hwr')
      ⟨WL (e w') cN (WL g cN (WL (e w) cN x)), LinearMap.mem_range_self _ _⟩
    have e2 := coe_linearEquiv_apply_of_eq
      (windowCommonCornerEquiv_of_prefixInFirstBlock X hQ s hs hb hsc hsp w hsr hwr)
      ⟨WL (e w) cN x, LinearMap.mem_range_self _ _⟩
    exact e1.trans ((windowCommonCornerEquivOfBlock_intertwine X hQ s hs hb hsc hsp g w w' hsr
      hwr hwr' x).trans (congrArg (fun z => CW (tensorOfKLR Q Λc ν₀ (e w'))
        (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0 z)) e2.symm))
  · have := subsingleton_range_cutWindowCorner X hQ s hsc hs hsr hb
      (tensorOfKLR Q Λc ν₀ (e w'))
    exact eq_of_mem_range_of_subsingleton (CW (tensorOfKLR Q Λc ν₀ (e w')))
      (windowCommonCornerEquiv X hQ s hs hsc hsp w' hsr hwr'
        ⟨WL (e w') cN (WL g cN (WL (e w) cN x)), LinearMap.mem_range_self _ _⟩).2
      (LinearMap.mem_range_self _ _)

/-- The window preserves the corner of the red-ordered window idempotent. -/
theorem windowLayerAct_mem_range_redOrdered (g : Rw)
    (x : LinearMap.range (WL (redOrderedKLR k Q Λc ν₀) cN)) :
    WL g cN (x : SubLayer _ _) ∈ LinearMap.range (WL (redOrderedKLR k Q Λc ν₀) cN) :=
  map_mem_range_of_comm (WL (redOrderedKLR k Q Λc ν₀) cN) (WL g cN)
    (fun y => (windowLayerAct_redOrdered_comm X hQ s g cN y).symm) x.2

open Classical in
/-- **(T) is linear over the window algebra** (Webster v3, Lemma 7.19, trace half, step L5):
the isomorphism (T) from the corner of the red-ordered window idempotent in the layer `N` of
`𝕊(S_+ X)` to `e(l) · 𝕊Lay^c` carries the window `ι_s(g)` to the action of `g` on `Res X`,
for every `g` in the affine KLR algebra of `(μ, μ*)`. -/
theorem windowCommonRedOrderedEquiv_window (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (g : Rw)
    (x : LinearMap.range (WL (redOrderedKLR k Q Λc ν₀) cN)) :
    (windowCommonRedOrderedEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr
        ⟨WL g cN (x : SubLayer _ _), windowLayerAct_mem_range_redOrdered X hQ s g x⟩ :
        SubLayer _ _) =
      cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0
        (windowCommonRedOrderedEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr x : SubLayer _ _) := by
  have hr := congrArg LinearMap.range
    (windowLayerAct_redOrdered (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ s cN)
  have hr' := congrArg LinearMap.range
    ((cutWindowCorner_sum (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
      (ν₀ := ν₀) X hQ s).symm.trans (cutWindowCorner_redOrdered X hQ s))
  have hA : ∀ y ∈ LinearMap.range (∑ w ∈ (Finset.univ :
        Finset {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}), WL (e w.1) cN),
      WL g cN y ∈ LinearMap.range (∑ w ∈ (Finset.univ :
        Finset {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}), WL (e w.1) cN) := by
    intro y hy
    exact (Submodule.ext_iff.1 hr _).1 (windowLayerAct_mem_range_redOrdered X hQ s g
      ⟨y, (Submodule.ext_iff.1 hr y).2 hy⟩)
  have hA' : ∀ y ∈ LinearMap.range (∑ w ∈ (Finset.univ :
        Finset {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}),
          CW (tensorOfKLR Q Λc ν₀ (e w.1))),
      cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0 y ∈
        LinearMap.range (∑ w ∈ (Finset.univ :
          Finset {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}),
            CW (tensorOfKLR Q Λc ν₀ (e w.1))) := by
    intro y hy
    exact (Submodule.ext_iff.1 hr' _).2 (map_mem_range_of_comm Cl
      (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0)
      (fun z => cutStandardLayerMap_act (PM (tensorOfKLR Q Λc ν₀ g)) 0 hQ _ z)
      ((Submodule.ext_iff.1 hr' y).1 hy))
  have hx : (x : SubLayer _ _) ∈ LinearMap.range (∑ w ∈ (Finset.univ :
      Finset {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}), WL (e w.1) cN) :=
    (Submodule.ext_iff.1 hr _).1 x.2
  exact orthRangeSumEquiv_intertwine (windowLayerAct_orthIdem X hQ s cN)
    (cutWindowCorner_orthIdem X hQ s)
    (fun w => windowCommonCornerEquiv X hQ s hs hsc hsp w.1 hsr w.2) (WL g cN)
    (cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0)
    (fun w _ w' _ y => windowCommonCornerEquiv_intertwine X hQ s hs hsc hsp g w.1 w'.1 hsr w.2
      w'.2 y) hA hA' ⟨_, hx⟩

end CupCap

end Categorification.Stendhal
