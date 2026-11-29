/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutNaturalSpan
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonLinear
import Categorification.Algebra.OrthogonalIdempotentRangeNatural

/-!
# (T) is natural in the module

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5: the isomorphism
(T) from the corner of the red-ordered window idempotent in the layer `N` of `𝕊(S_+ X)` to the
corner `e(l) · 𝕊Lay^c` of the layer `0` of `S_cut(Res X)` is natural in `X`: for a map
`f : X → X'` of modules over the three blocks of `λ⁺`, it carries the map of layers induced by
`f` to the map of layers induced by `Res f` (`windowCommonRedOrderedEquiv_natural`).

The proof goes through the characterizations of the two halves of (T_w) by the layer maps
(`windowCommonSpanMap_windowCommonPlusEquiv`, `cutMackeyLayerMap_cutWindowSpanCornerEquiv`),
not by unfolding (T): the plus half is natural (`windowCommonPlusEquiv_natural`) by the
naturality of the common span map `Φ⋆` (`windowCommonSpanMap_natural`) and its injectivity, the
cut half (`cutWindowSpanCornerEquiv_natural`) by the naturality of `Ξ`. Then (T_w) is natural
(`windowCommonCornerEquiv_natural`), and `orthRangeSumEquiv_natural` sums over `w`.
No new hypothesis.

## Main definitions

* `Stendhal.CupCap.plusLayerHom`, `Stendhal.CupCap.resLayerHom`.

## Main results

* `Stendhal.cutStandardLayerHom_layerMap`,
* `Stendhal.CupCap.windowLayerAct_natural`, `Stendhal.CupCap.cutWindowCorner_natural`,
  `Stendhal.CupCap.windowCommonPlusEquiv_natural`,
  `Stendhal.CupCap.cutWindowSpanCornerEquiv_natural`,
  `Stendhal.CupCap.windowCommonCornerEquiv_natural`,
  `Stendhal.CupCap.windowCommonRedOrderedEquiv_natural`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

section Generic

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
  {N N' : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]
  [AddCommGroup N'] [Module k N'] [Module (cutFactorAlgebra Q Λ θ β) N']
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N']

/-- A map `g : N → N'` intertwining endomorphisms `u`, `u'` intertwines their actions on the
layers of `𝕊(N)` and `𝕊(N')`. -/
theorem cutStandardLayerHom_layerMap (g : N →ₗ[cutFactorAlgebra Q Λ θ β] N')
    (u : N →ₗ[cutFactorAlgebra Q Λ θ β] N) (u' : N' →ₗ[cutFactorAlgebra Q Λ θ β] N')
    (hu : ∀ x, g (u x) = u' (g x)) (n c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutStandardLayerHom g n c (cutStandardLayerMap u n c y) =
      cutStandardLayerMap u' n c (cutStandardLayerHom g n c y) := by
  induction y using Submodule.Quotient.induction_on with
  | H v =>
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change cutStandardMap Q Λ θ β g (cutStandardMap Q Λ θ β u v) =
    cutStandardMap Q Λ θ β u' (cutStandardMap Q Λ θ β g v)
  rw [← cutStandardMap_comp, ← cutStandardMap_comp]
  exact congrArg (fun F => cutStandardMap Q Λ θ β F (v : CutStandard Q Λ θ β N))
    (LinearMap.ext hu)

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

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (so that linear maps over it elaborate). -/
private abbrev plusFactorNonAssocSemiringC :
    NonAssocSemiring (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) :=
  Semiring.toNonAssocSemiring

attribute [local instance high] plusFactorNonAssocSemiringC

variable (X X' : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [AddCommGroup X'] [Module k X']
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X']
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X'] (hQ : KLRSymm Q)
  (f : X →ₗ[PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ] X')

set_option hygiene false in
local notation "Yc(" Z ")" => CutInput Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ Z)
set_option hygiene false in
local notation "Bp(" Z ")" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ Z) hQ
set_option hygiene false in
local notation "Nₒ(" Z ")" => CutInput Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
  (BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ Z) hQ)
set_option hygiene false in
local notation "Rx(" Z ")" => PlusRes j hj Q Λ Λc θ γ ν₀ Z
set_option hygiene false in
local notation "fC" => cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ (plusResHom f)
set_option hygiene false in
local notation "fP" => cutInputHom (a := j) (r := 2 + (ℓ - j)) Q (plusBlockLabels Λ Λc j hj) θ
  (ν₀ + γ) (plusBlocksMidHom hQ f)
set_option hygiene false in
local notation "hsC" => stendhalQ_symm Q (cutLabels j hj Λ) hQ
set_option hygiene false in
local notation "cN" => Multiset.card (stendhalWeight 2 ν₀)

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "WL(" Z ")" => windowLayerAct j hj Q Λ Λc θ γ ν₀ Z hQ s
set_option hygiene false in
local notation "CW(" Z ")" => cutWindowCorner Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ)
  (γ := γ) (ν₀ := ν₀) Z hQ s
set_option hygiene false in
local notation "PM(" Z ")" => plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) Z

/-! ### The maps of layers induced by `f` -/

variable {X X'} in
/-- **The map of the layers `c` of `𝕊(S_+ X)` at the cut `midPos s + N`** induced by `f`. -/
abbrev plusLayerHom (c : ℕ) :
    SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X) (midPos j s + cN) c)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X) (midPos j s + cN) c)
      →ₗ[k]
    SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X') (midPos j s + cN) c)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X') (midPos j s + cN) c) :=
  cutStandardLayerHom (plusBlocksMidHom hQ f) (midPos j s + cN) c

variable {X X'} in
/-- **The map of the layers `0` of `S_cut(Res X)` at the cut `midPos s`** induced by `Res f`. -/
abbrev resLayerHom :
    SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx(X) (midPos j s) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx(X) (midPos j s) 0) →ₗ[k]
    SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx(X') (midPos j s) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx(X') (midPos j s) 0) :=
  cutStandardLayerHom (plusResHom f) (midPos j s) 0

/-- **The window commutes with the map induced by `f`.** -/
theorem windowLayerAct_natural (g : Rw) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X)
        (midPos j s + cN) c)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X) (midPos j s + cN) c)) :
    plusLayerHom hQ f s c (WL(X) g c y) = WL(X') g c (plusLayerHom hQ f s c y) :=
  (congrArg (plusLayerHom hQ f s c)
      (LinearMap.congr_fun (windowLayerAct_eq_cutLayerAct X hQ s g c) y)).trans
    ((cutStandardLayerHom_act (plusBlocksMidHom hQ f) c hQ
      (preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g (Multiset.card αP)) y).trans
      (LinearMap.congr_fun (windowLayerAct_eq_cutLayerAct X' hQ s g c) _).symm)

/-- The map induced by `f` preserves the corner of the window. -/
theorem plusLayerHom_mem_range (g : Rw) (c : ℕ)
    {y : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X)
        (midPos j s + cN) c)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X) (midPos j s + cN) c)}
    (hy : y ∈ LinearMap.range (WL(X) g c)) :
    plusLayerHom hQ f s c y ∈ LinearMap.range (WL(X') g c) :=
  ⟨plusLayerHom hQ f s c hy.choose,
    (windowLayerAct_natural X X' hQ f s g c hy.choose).symm.trans
      (congrArg (plusLayerHom hQ f s c) hy.choose_spec)⟩

/-- **The cut corner commutes with the map induced by `Res f`.** -/
theorem cutWindowCorner_natural (u : TensorProductAlgebra k Q Λc ν₀)
    (y : SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx(X) (midPos j s) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx(X) (midPos j s) 0)) :
    resLayerHom f s (CW(X) u y) = CW(X') u (resLayerHom f s y) :=
  (cutStandardLayerHom_layerMap (plusResHom f) (PM(X) u) (PM(X') u)
      (plusResHom_plusMidEnd X X' f u) (midPos j s) 0 _).trans
    (congrArg (cutStandardLayerMap (PM(X') u) (midPos j s) 0)
      (cutStandardLayerHom_act (plusResHom f) 0 hQ _ y))

/-- The map induced by `Res f` preserves the cut corner. -/
theorem resLayerHom_mem_range (u : TensorProductAlgebra k Q Λc ν₀)
    {y : SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx(X) (midPos j s) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx(X) (midPos j s) 0)}
    (hy : y ∈ LinearMap.range (CW(X) u)) :
    resLayerHom f s y ∈ LinearMap.range (CW(X') u) :=
  ⟨resLayerHom f s hy.choose,
    (cutWindowCorner_natural X X' hQ f s u hy.choose).symm.trans
      (congrArg (resLayerHom f s) hy.choose_spec)⟩

variable (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

set_option hygiene false in
local notation "nP" => Multiset.card (windowPrefixWt j hj ν₀ s)
set_option hygiene false in
local notation "nC" => Multiset.card (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s))
set_option hygiene false in
local notation "hC" => Seq.card_prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "q₁" => (cutLeadingQuad j hj θ γ s h).1
set_option hygiene false in
local notation "Ξc(" Z ")" => indMackeyLeftMap (Q := Sc)
  (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm Yc(Z)
  (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2

/-! ### The two halves of (T_w) -/

/-- **The plus half of (T_w) is natural** (Webster v3, Lemma 7.19, trace half, step L5). -/
theorem windowCommonPlusEquiv_natural (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (x : LinearMap.range (WL(X) (e w) cN)) (x' : LinearMap.range (WL(X') (e w) cN))
    (hx' : (x' : SubLayer _ _) = plusLayerHom hQ f s cN x) :
    (windowCommonPlusEquiv X' hQ s hs h hsc hsp w hsr hwr x' :
        mackeyTopOneSpan (Q := Sc) q₁ Yc(X')) =
      topOneSpanMap q₁ hsC fC (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x) := by
  have hex := exists_cutMackeyLayerMap_eq (Λ := plusBlockLabels Λ Λc j hj) (N := Bp(X)) hQ
    (windowLoading j hj θ γ ν₀ s w) (windowLoading_mem_cutOrderedLoadings hsr hwr) nP cN
    (cutLayerCornerCast (Λ := plusBlockLabels Λ Λc j hj) (N := Bp(X)) hQ
      (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
      (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
        (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
          (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x))
  obtain ⟨u, hu, hmapu⟩ := hex
  have hc := cutLayerCornerCast_coe (Λ := plusBlockLabels Λ Λc j hj) (N := Bp(X)) hQ
    (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
    (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
      (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
        (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x)
  have hmap : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X) nP cN u =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X)
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN (x : SubLayer _ _) :=
    hmapu.trans hc
  have hΦ := windowCommonSpanMap_windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x u hu hmap
  have hel := preservesMackeyFilt_e (Q := Sp) (n := nP) (n'' := Multiset.card αP)
    (windowLoading j hj θ γ ν₀ s w)
  have hu' : cutShuffleLayerHom (plusBlocksMidHom hQ f) nP cN u ∈
      LinearMap.range (indLayerAct (N := Bp(X')) hel cN) :=
    ⟨cutShuffleLayerHom (plusBlocksMidHom hQ f) nP cN hu.choose,
      (cutShuffleLayerHom_act (plusBlocksMidHom hQ f) cN hel hu.choose).symm.trans
        (congrArg (cutShuffleLayerHom (plusBlocksMidHom hQ f) nP cN) hu.choose_spec)⟩
  have hmap' : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X') nP cN
      (cutShuffleLayerHom (plusBlocksMidHom hQ f) nP cN u) =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X')
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN (x' : SubLayer _ _) :=
    (cutMackeyLayerMap_cutShuffleLayerHom (plusBlocksMidHom hQ f) nP cN u).trans
      ((congrArg (cutStandardLayerHom (plusBlocksMidHom hQ f) nP cN) hmap).trans
        ((cutLayerIndexCast_layerHom (plusBlocksMidHom hQ f) cN
          (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (x : SubLayer _ _)).symm.trans
          (congrArg (cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp(X')
            (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN) hx'.symm)))
  have hΦ' := windowCommonSpanMap_windowCommonPlusEquiv X' hQ s hs h hsc hsp w hsr hwr x'
    (cutShuffleLayerHom (plusBlocksMidHom hQ f) nP cN u) hu' hmap'
  have hN := windowCommonSpanMap_natural X X' hQ f s hs h hsc hsp
    (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x)
  have hI := indLayerCastEquiv_cutShuffleLayerHom (plusBlocksMidHom hQ f) nP cN u
  refine windowCommonSpanMap_injective X' hQ s hs h hsc hsp ?_
  exact hΦ'.trans (hI.trans ((congrArg (indMackeyLayerMap fP nP cN) hΦ).symm.trans hN.symm))

/-- **The cut half of (T_w) is natural** (Webster v3, Lemma 7.19, trace half, step L5). -/
theorem cutWindowSpanCornerEquiv_natural (hsc : KLRSymm Sc) (w : Seq (stendhalWeight 2 ν₀))
    (hsr : IsRedOrdered s)
    (y : LinearMap.range (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w
        (cutLeadingQuad j hj θ γ s h) rfl))
    (y' : LinearMap.range (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X' hQ s w
        (cutLeadingQuad j hj θ γ s h) rfl))
    (hy' : (y' : mackeyTopOneSpan (Q := Sc) q₁ Yc(X')) =
      topOneSpanMap q₁ hsC fC (y : mackeyTopOneSpan (Q := Sc) q₁ Yc(X))) :
    (cutWindowSpanCornerEquiv X' hQ s hs h hsc w hsr y' : SubLayer _ _) =
      resLayerHom f s (cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr y : SubLayer _ _) := by
  have hv := LinearEquiv.apply_symm_apply
    (indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx(X) nC 0)
    (Ξc(X) ((y : mackeyTopOneSpan (Q := Sc) q₁ Yc(X)) : MackeyLeftInd Sc Yc(X) q₁))
  have hcw := cutMackeyLayerMap_cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr y _ hv
  have hv' : indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx(X') nC 0
      (cutShuffleLayerHom (plusResHom f) nC 0
        ((indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx(X) nC 0).symm
          (Ξc(X) ((y : mackeyTopOneSpan (Q := Sc) q₁ Yc(X)) : MackeyLeftInd Sc Yc(X) q₁)))) =
      Ξc(X') ((y' : mackeyTopOneSpan (Q := Sc) q₁ Yc(X')) : MackeyLeftInd Sc Yc(X') q₁) :=
    (indLayerCastEquiv_cutShuffleLayerHom (plusResHom f) nC 0 _).trans
      ((congrArg (indMackeyLayerMap fC nC 0) hv).trans
        ((indMackeyLeftMap_mapRight (Q := Sc) (N := Yc(X)) (N' := Yc(X'))
          (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm
          fC q₁ (cutLeadingQuad j hj θ γ s h).2
          ((y : mackeyTopOneSpan (Q := Sc) q₁ Yc(X)) : MackeyLeftInd Sc Yc(X) q₁)).symm.trans
          (congrArg Ξc(X') ((coe_topOneSpanMap q₁ hsC fC
            (y : mackeyTopOneSpan (Q := Sc) q₁ Yc(X))).symm.trans
            (congrArg Subtype.val hy'.symm)))))
  have hcw' := cutMackeyLayerMap_cutWindowSpanCornerEquiv X' hQ s hs h hsc w hsr y' _ hv'
  exact hcw'.symm.trans ((congrArg (cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx(X') hC 0)
    (cutMackeyLayerMap_cutShuffleLayerHom (plusResHom f) nC 0 _)).trans
    ((cutLayerIndexCast_layerHom (plusResHom f) 0 hC _).trans
      (congrArg (resLayerHom f s) hcw)))

/-! ### (T_w) and (T) -/

/-- **(T_w) is natural** (Webster v3, Lemma 7.19, trace half, step L5), when the strands of `s`
left of the maximum fit in the first block. -/
theorem windowCommonCornerEquivOfBlock_natural (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (x : LinearMap.range (WL(X) (e w) cN)) (x' : LinearMap.range (WL(X') (e w) cN))
    (hx' : (x' : SubLayer _ _) = plusLayerHom hQ f s cN x) :
    (windowCommonCornerEquivOfBlock X' hQ s hs h hsc hsp w hsr hwr x' : SubLayer _ _) =
      resLayerHom f s
        (windowCommonCornerEquivOfBlock X hQ s hs h hsc hsp w hsr hwr x : SubLayer _ _) :=
  cutWindowSpanCornerEquiv_natural X X' hQ f s hs h hsc w hsr _ _
    (windowCommonPlusEquiv_natural X X' hQ f s hs h hsc hsp w hsr hwr x x' hx')

open Classical in
/-- **(T_w) is natural** (Webster v3, Lemma 7.19, trace half, step L5), for every red-ordered
`s`: through the common leading datum when `PrefixInFirstBlock`, and trivially otherwise. -/
theorem windowCommonCornerEquiv_natural (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (x : LinearMap.range (WL(X) (e w) cN)) (x' : LinearMap.range (WL(X') (e w) cN))
    (hx' : (x' : SubLayer _ _) = plusLayerHom hQ f s cN x) :
    (windowCommonCornerEquiv X' hQ s hs hsc hsp w hsr hwr x' : SubLayer _ _) =
      resLayerHom f s (windowCommonCornerEquiv X hQ s hs hsc hsp w hsr hwr x : SubLayer _ _) := by
  by_cases hb : PrefixInFirstBlock j hj θ s
  · have e1 := coe_linearEquiv_apply_of_eq
      (windowCommonCornerEquiv_of_prefixInFirstBlock X' hQ s hs hb hsc hsp w hsr hwr) x'
    have e2 := coe_linearEquiv_apply_of_eq
      (windowCommonCornerEquiv_of_prefixInFirstBlock X hQ s hs hb hsc hsp w hsr hwr) x
    exact e1.trans ((windowCommonCornerEquivOfBlock_natural X X' hQ f s hs hb hsc hsp w hsr hwr
      x x' hx').trans (congrArg (resLayerHom f s) e2.symm))
  · have := subsingleton_range_cutWindowCorner X' hQ s hsc hs hsr hb (tensorOfKLR Q Λc ν₀ (e w))
    exact eq_of_mem_range_of_subsingleton (CW(X') (tensorOfKLR Q Λc ν₀ (e w)))
      (windowCommonCornerEquiv X' hQ s hs hsc hsp w hsr hwr x').2
      (resLayerHom_mem_range X X' hQ f s _
        (windowCommonCornerEquiv X hQ s hs hsc hsp w hsr hwr x).2)

open Classical in
/-- **(T) is natural in the module** (Webster v3, Lemma 7.19, trace half, step L5): for a map
`f : X → X'` of modules over the three blocks of `λ⁺`, the isomorphism (T) from the corner of
the red-ordered window idempotent in the layer `N` of `𝕊(S_+ X)` to `e(l) · 𝕊Lay^c` carries
the map of layers induced by `f` to the map of layers induced by `Res f`. -/
theorem windowCommonRedOrderedEquiv_natural (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (x : LinearMap.range (WL(X) (redOrderedKLR k Q Λc ν₀) cN)) :
    (windowCommonRedOrderedEquiv (ν₀ := ν₀) X' hQ s hs hsc hsp hsr
        ⟨plusLayerHom hQ f s cN x, plusLayerHom_mem_range X X' hQ f s _ cN x.2⟩ :
        SubLayer _ _) =
      resLayerHom f s
        (windowCommonRedOrderedEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr x : SubLayer _ _) := by
  have hr := congrArg LinearMap.range
    (windowLayerAct_redOrdered (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ s cN)
  have hr' := congrArg LinearMap.range
    (windowLayerAct_redOrdered (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X' hQ s cN)
  have hx : (x : SubLayer _ _) ∈ LinearMap.range (∑ w ∈ (Finset.univ :
      Finset {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}), WL(X) (e w.1) cN) :=
    (Submodule.ext_iff.1 hr _).1 x.2
  have hx' : plusLayerHom hQ f s cN (x : SubLayer _ _) ∈ LinearMap.range (∑ w ∈ (Finset.univ :
      Finset {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w}), WL(X') (e w.1) cN) :=
    (Submodule.ext_iff.1 hr' _).1 (plusLayerHom_mem_range X X' hQ f s _ cN x.2)
  exact orthRangeSumEquiv_natural (windowLayerAct_orthIdem X hQ s cN)
    (cutWindowCorner_orthIdem X hQ s) (windowLayerAct_orthIdem X' hQ s cN)
    (cutWindowCorner_orthIdem X' hQ s)
    (fun w => windowCommonCornerEquiv X hQ s hs hsc hsp w.1 hsr w.2)
    (fun w => windowCommonCornerEquiv X' hQ s hs hsc hsp w.1 hsr w.2)
    (plusLayerHom hQ f s cN) (resLayerHom f s)
    (fun w _ z => windowLayerAct_natural X X' hQ f s (e w.1) cN z)
    (fun w _ y hy => windowCommonCornerEquiv_natural X X' hQ f s hs hsc hsp w.1 hsr w.2 y
      ⟨_, hy⟩ rfl)
    ⟨x, hx⟩ hx'

end CupCap

end Categorification.Stendhal
