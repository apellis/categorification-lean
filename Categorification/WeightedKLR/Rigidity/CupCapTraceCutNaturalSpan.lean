/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutNaturalLayer
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonAction

/-!
# The common span map is natural in the module

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the naturality of
(T) in the module `X`).

A map `f : X → X'` of modules over the three blocks of `λ⁺` induces the maps
`plusResHom f : Res X → Res X'` over the two blocks of `λ` at the cut and
`plusBlocksMidHom f`, the map of the inner standardizations of the plus side. The bottom-corner
comparison `plusBotCornerEquivOf` (an identity of underlying spaces) is natural for them
(`plusBotCornerEquivOf_symm_natural`), so is the relabelling `cutPlusInd`
(`cutPlusInd_mapRight_hom`), hence the identity-shuffle comparison `leadingTopOneOf`
(`leadingTopOneOf_natural`) and the common span map `Φ⋆ = windowCommonSpanMap`
(`windowCommonSpanMap_natural`): `Φ⋆_{X'} ∘ (1 ⊗ (1 ⊗ f)) = Ind(f) ∘ Φ⋆_X` on the
identity-shuffle span at the cut. No new hypothesis.

## Main definitions

* `Stendhal.CupCap.plusResHom`, `Stendhal.CupCap.plusBlocksMidHom`.

## Main results

* `Stendhal.CupCap.plusResHom_plusMidEnd`, `Stendhal.CupCap.plusBotCornerEquivOf_symm_natural`,
  `Stendhal.CupCap.cutPlusInd_mapRight_hom`, `Stendhal.CupCap.leadingTopOneOf_natural`,
  `Stendhal.CupCap.windowCommonSpanMap_natural`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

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

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (so that linear maps over it elaborate). -/
private abbrev plusFactorNonAssocSemiringN :
    NonAssocSemiring (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) :=
  Semiring.toNonAssocSemiring

attribute [local instance high] plusFactorNonAssocSemiringN

variable (X X' : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [AddCommGroup X'] [Module k X']
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X']
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X'] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Yc(" Z ")" => CutInput Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ Z)
set_option hygiene false in
local notation "Bp(" Z ")" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ Z) hQ
set_option hygiene false in
local notation "Nₒ(" Z ")" => CutInput Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
  (BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ Z) hQ)
set_option hygiene false in
local notation "Inner(" Z ")" => CutInput Q (blocksTailLabels (plusBlockLabels Λ Λc j hj)) ν₀ γ
  (BlocksInner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ Z))

variable (f : X →ₗ[PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ] X')

/-! ### The induced maps -/

variable {X X'} in
/-- **`Res f : Res X → Res X'`**, a map over the factor algebras of the cut. -/
def plusResHom :
    PlusRes j hj Q Λ Λc θ γ ν₀ X →ₗ[cutFactorAlgebra Q (cutLabels j hj Λ) θ γ]
      PlusRes j hj Q Λ Λc θ γ ν₀ X' where
  toFun x := (f (show X from x) : X')
  map_add' x x' := f.map_add (show X from x) x'
  map_smul' d x := f.map_smul (plusOuterIncl j hj Q Λ Λc θ γ ν₀ d) (show X from x)

variable {X X'} in
/-- The map of the inner standardizations of the plus side induced by `f`. -/
abbrev plusBlocksMidHom : Bp(X) →ₗ[cutFactorAlgebra Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)]
    Bp(X') :=
  blocksMidHom Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ hQ (plusInputHom Q Λ Λc j hj θ ν₀ γ f)

omit [Module k X] [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] [Module k X']
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X'] in
/-- `Res f` commutes with the middle block. -/
theorem plusResHom_plusMidEnd (u : TensorProductAlgebra k Q Λc ν₀)
    (x : PlusRes j hj Q Λ Λc θ γ ν₀ X) :
    plusResHom f (plusMidEnd X u x) = plusMidEnd X' u (plusResHom f x) :=
  f.map_smul _ (show X from x)

/-! ### The bottom corners -/

variable {ν ν' : Multiset (I ⊕ Fin (j + (2 + (ℓ - j))))}
  {μ μ' : Multiset (I ⊕ Fin (j + (ℓ - j)))}

set_option hygiene false in
local notation "fC" => cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ (plusResHom f)
set_option hygiene false in
local notation "fP" => cutInputHom (a := j) (r := 2 + (ℓ - j)) Q (plusBlockLabels Λ Λc j hj) θ
  (ν₀ + γ) (plusBlocksMidHom hQ f)

/-- **The bottom-corner comparison is natural**: the inverse of `plusBotCornerEquivOf` (the
identity-shuffle copy `n ↦ 1 ⊗ n`) commutes with the maps induced by `f`. -/
theorem plusBotCornerEquivOf_symm_natural (q : MackeyQuad ν ν' αP δP)
    (hq : q.β = (stendhalWeight 2 ν₀).map (windowColour j hj)) (q' : MackeyQuad μ μ' αC δC)
    (hmem : ∀ x : Inner(X),
      x ∈ botBlocksCorner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
        (PlusInput Q Λ Λc j hj θ ν₀ γ X) q ↔
      innerToRes j hj Q Λ Λc θ γ ν₀ X x ∈ botCorner Sc q' Yc(X))
    (hmem' : ∀ x : Inner(X'),
      x ∈ botBlocksCorner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
        (PlusInput Q Λ Λc j hj θ ν₀ γ X') q ↔
      innerToRes j hj Q Λ Λc θ γ ν₀ X' x ∈ botCorner Sc q' Yc(X'))
    (n : botCorner Sc q' Yc(X)) :
    (plusBotCornerEquivOf X' hQ q hq q' hmem').symm (botCornerMap q' fC n) =
      botCornerMap q fP ((plusBotCornerEquivOf X hQ q hq q' hmem).symm n) := by
  refine Subtype.ext ?_
  have e1 := botCornerBlocksEquiv_symm_apply Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
    (PlusInput Q Λ Λc j hj θ ν₀ γ X') hQ (hq.trans (windowWeight_eq_map j hj ν₀))
    ((LinearEquiv.ofSubmodules (innerToRes j hj Q Λ Λc θ γ ν₀ X') _ _ (by
      ext y
      rw [Submodule.mem_map_equiv]
      exact (hmem' _).trans Iff.rfl)).symm (botCornerMap q' fC n))
  have e2 := botCornerBlocksEquiv_symm_apply Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
    (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ (hq.trans (windowWeight_eq_map j hj ν₀))
    ((LinearEquiv.ofSubmodules (innerToRes j hj Q Λ Λc θ γ ν₀ X) _ _ (by
      ext y
      rw [Submodule.mem_map_equiv]
      exact (hmem _).trans Iff.rfl)).symm n)
  exact e1.trans (congrArg (plusBlocksMidHom hQ f) e2).symm

/-! ### The relabelling of induced modules -/

/-- **`cutPlusInd` is natural** for module maps `u`, `v` intertwined by the two isomorphisms. -/
theorem cutPlusInd_mapRight_hom {γ' δ' : Multiset (I ⊕ Fin (j + (ℓ - j)))}
    {γ₁ δ₁ : Multiset (I ⊕ Fin (j + (2 + (ℓ - j))))} (hγ : γ'.map φ = γ₁) (hδ : δ'.map φ = δ₁)
    {A' A B' B : Type*} [AddCommGroup A'] [Module k A'] [Module (TensorKLR Sc γ' δ') A']
    [IsScalarTower k (TensorKLR Sc γ' δ') A']
    [AddCommGroup A] [Module k A] [Module (TensorKLR Sp γ₁ δ₁) A]
    [IsScalarTower k (TensorKLR Sp γ₁ δ₁) A]
    [AddCommGroup B'] [Module k B'] [Module (TensorKLR Sc γ' δ') B']
    [IsScalarTower k (TensorKLR Sc γ' δ') B']
    [AddCommGroup B] [Module k B] [Module (TensorKLR Sp γ₁ δ₁) B]
    [IsScalarTower k (TensorKLR Sp γ₁ δ₁) B]
    (g : A' ≃ₗ[k] A) (hg : ∀ (t : TensorKLR Sc γ' δ') (n : A'),
      g (t • n) = tensorRelabel (cutPlusRelabel j hj Q Λ Λc hγ)
        (cutPlusRelabel j hj Q Λ Λc hδ) t • g n)
    (g₂ : B' ≃ₗ[k] B) (hg₂ : ∀ (t : TensorKLR Sc γ' δ') (n : B'),
      g₂ (t • n) = tensorRelabel (cutPlusRelabel j hj Q Λ Λc hγ)
        (cutPlusRelabel j hj Q Λ Λc hδ) t • g₂ n)
    (u : A' →ₗ[TensorKLR Sc γ' δ'] B') (v : A →ₗ[TensorKLR Sp γ₁ δ₁] B)
    (huv : ∀ n, g₂ (u n) = v (g n)) (x : Ind Sc γ' δ' A') :
    cutPlusInd j hj Q Λ Λc hγ hδ g₂ hg₂ (BalancedTensor.mapRight u x) =
      BalancedTensor.mapRight v (cutPlusInd j hj Q Λ Λc hγ hδ g hg x) := by
  induction x using BalancedTensor.induction_on with
  | zero => simp only [map_zero]
  | tmul m n =>
    rw [BalancedTensor.mapRight_tmul, cutPlusInd_tmul, cutPlusInd_tmul,
      BalancedTensor.mapRight_tmul, huv]
  | add x x' hx hx' => simp only [map_add, hx, hx']

/-! ### The identity-shuffle comparison and the common span map -/

set_option hygiene false in
local notation "hsC" => stendhalQ_symm Q (cutLabels j hj Λ) hQ
set_option hygiene false in
local notation "hsP" => stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ

/-- **The identity-shuffle comparison is natural**:
`leadingTopOneOf_{X'} ∘ (1 ⊗ (1 ⊗ Res f)) = (1 ⊗ (1 ⊗ f)) ∘ leadingTopOneOf_X`. -/
theorem leadingTopOneOf_natural (q : MackeyQuad ν ν' αP δP)
    (hq : q.β = (stendhalWeight 2 ν₀).map (windowColour j hj)) (q' : MackeyQuad μ μ' αC δC)
    (hγ : q'.γ.map φ = q.γ) (hδ : q'.δ.map φ = q.δ)
    (hmem : ∀ x : Inner(X),
      x ∈ botBlocksCorner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
        (PlusInput Q Λ Λc j hj θ ν₀ γ X) q ↔
      innerToRes j hj Q Λ Λc θ γ ν₀ X x ∈ botCorner Sc q' Yc(X))
    (hmem' : ∀ x : Inner(X'),
      x ∈ botBlocksCorner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
        (PlusInput Q Λ Λc j hj θ ν₀ γ X') q ↔
      innerToRes j hj Q Λ Λc θ γ ν₀ X' x ∈ botCorner Sc q' Yc(X'))
    (hg : ∀ (t : TensorKLR Sc q'.γ q'.δ) (n : botCorner Sc q' Yc(X)),
      (plusBotCornerEquivOf X hQ q hq q' hmem).symm (t • n) =
        tensorRelabel (cutPlusRelabel j hj Q Λ Λc hγ) (cutPlusRelabel j hj Q Λ Λc hδ) t •
          (plusBotCornerEquivOf X hQ q hq q' hmem).symm n)
    (hg' : ∀ (t : TensorKLR Sc q'.γ q'.δ) (n : botCorner Sc q' Yc(X')),
      (plusBotCornerEquivOf X' hQ q hq q' hmem').symm (t • n) =
        tensorRelabel (cutPlusRelabel j hj Q Λ Λc hγ) (cutPlusRelabel j hj Q Λ Λc hδ) t •
          (plusBotCornerEquivOf X' hQ q hq q' hmem').symm n)
    (y : mackeyTopOneSpan (Q := Sc) q' Yc(X)) :
    (leadingTopOneOf X' hQ q hq q' hγ hδ hmem' hg' (topOneSpanMap q' hsC fC y) :
        MackeyLeftInd Sp Nₒ(X') q) =
      BalancedTensor.mapRight (BalancedTensor.mapRight fP)
        (leadingTopOneOf X hQ q hq q' hγ hδ hmem hg y : MackeyLeftInd Sp Nₒ(X) q) := by
  have e1 : (topOneCornerEquiv q' Yc(X') hsC).symm (topOneSpanMap q' hsC fC y) =
      BalancedTensor.mapRight (botCornerMap q' fC) ((topOneCornerEquiv q' Yc(X) hsC).symm y) :=
    LinearEquiv.symm_apply_apply _ _
  have e2 := cutPlusInd_mapRight_hom hγ hδ (plusBotCornerEquivOf X hQ q hq q' hmem).symm hg
    (plusBotCornerEquivOf X' hQ q hq q' hmem').symm hg' (botCornerMap q' fC) (botCornerMap q fP)
    (plusBotCornerEquivOf_symm_natural X X' hQ f q hq q' hmem hmem')
    ((topOneCornerEquiv q' Yc(X) hsC).symm y)
  have e3 := topOneCornerEquiv_mapRight_botCornerMap q hsP fP
    (cutPlusInd j hj Q Λ Λc hγ hδ (plusBotCornerEquivOf X hQ q hq q' hmem).symm hg
      ((topOneCornerEquiv q' Yc(X) hsC).symm y))
  exact (congrArg (fun z => (topOneCornerEquiv q Nₒ(X') hsP
      (cutPlusInd j hj Q Λ Λc hγ hδ (plusBotCornerEquivOf X' hQ q hq q' hmem').symm hg' z) :
        MackeyLeftInd Sp Nₒ(X') q)) e1).trans
    ((congrArg (fun z => (topOneCornerEquiv q Nₒ(X') hsP z : MackeyLeftInd Sp Nₒ(X') q))
      e2).trans e3)

variable (s : Seq (stendhalWeight ℓ (θ + γ)))
  (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

/-- **The common span map is natural** (Webster v3, Lemma 7.19, trace half, step L5):
`Φ⋆_{X'} ∘ (1 ⊗ (1 ⊗ Res f)) = Ind(f) ∘ Φ⋆_X` on the identity-shuffle span at the cut. -/
theorem windowCommonSpanMap_natural (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (y : mackeyTopOneSpan (Q := Sc) (cutLeadingQuad j hj θ γ s h).1 Yc(X)) :
    windowCommonSpanMap X' hQ s hs h hsc hsp
        (topOneSpanMap (cutLeadingQuad j hj θ γ s h).1 hsC fC y) =
      indMackeyLayerMap fP (Multiset.card (windowPrefixWt j hj ν₀ s))
        (Multiset.card (stendhalWeight 2 ν₀)) (windowCommonSpanMap X hQ s hs h hsc hsp y) := by
  have e1 := windowCommonSpanMap_apply X' hQ s hs h hsc hsp
    (topOneSpanMap (cutLeadingQuad j hj θ γ s h).1 hsC fC y)
  have e2 := leadingTopOneOf_natural X X' hQ f (windowCommonQuad j hj θ γ ν₀ s h).1 rfl
    (cutLeadingQuad j hj θ γ s h).1 (windowCommonQuad_γ s h) (windowCommonQuad_δ s h)
    (windowCommonQuad_mem X hQ s hs h) (windowCommonQuad_mem X' hQ s hs h)
    (windowCommonQuad_symm_smul X hQ s hs h) (windowCommonQuad_symm_smul X' hQ s hs h) y
  have e3 := indMackeyLeftMap_mapRight (Q := Sp) (N := Nₒ(X)) (N' := Nₒ(X'))
    (windowPrefixWt_add_windowSuffixWt s) fP (windowCommonQuad j hj θ γ ν₀ s h).1
    (windowCommonQuad j hj θ γ ν₀ s h).2
    (leadingTopOneOf X hQ (windowCommonQuad j hj θ γ ν₀ s h).1 rfl
      (cutLeadingQuad j hj θ γ s h).1 (windowCommonQuad_γ s h) (windowCommonQuad_δ s h)
      (windowCommonQuad_mem X hQ s hs h) (windowCommonQuad_symm_smul X hQ s hs h) y :
      MackeyLeftInd Sp Nₒ(X) (windowCommonQuad j hj θ γ ν₀ s h).1)
  have e4 := windowCommonSpanMap_apply X hQ s hs h hsc hsp y
  exact e1.trans ((congrArg (indMackeyLeftMap (Q := Sp) (windowPrefixWt_add_windowSuffixWt s)
    Nₒ(X') (windowCommonQuad j hj θ γ ν₀ s h).1 (windowCommonQuad j hj θ γ ν₀ s h).2) e2).trans
    (e3.trans (congrArg (indMackeyLayerMap fP (Multiset.card (windowPrefixWt j hj ν₀ s))
      (Multiset.card (stendhalWeight 2 ν₀))) e4.symm)))

end Categorification.Stendhal.CupCap
