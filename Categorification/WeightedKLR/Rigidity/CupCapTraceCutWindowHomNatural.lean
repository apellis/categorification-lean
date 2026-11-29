/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowHomForm

/-!
# The Hom form of the leading layer is natural in the module

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the Hom form).

A map `f : X → X'` of modules over the three blocks of `λ⁺` induces a `W`-linear map
`e'_s S_+(X) → e'_s S_+(X')` of the corners of the red-ordered window idempotent
(`plusWindowCornerHom`, through `S_+(f)`), which preserves the head-strand filtration, and a
`W`-linear map `e(l) · 𝕊Lay^c(Res X) → e(l) · 𝕊Lay^c(Res X')` (`cutWindowLayerCornerHom`,
through `S_cut(Res f)`). The isomorphism `plusWindowTopCutEquiv` of the top of `e'_s S_+(X)`
with `e(l) · 𝕊Lay^c` carries the first to the second (`plusWindowTopCutEquiv_natural`), so the
Hom form `h ↦ (top ≃ e(l) · 𝕊Lay^c) ∘ (projection to the top) ∘ h` of
`plusWindowHomCut_bijective` commutes with composition by these maps
(`plusWindowHomCut_natural`). The proof is `windowCommonRedOrderedEquiv_natural`; no new
hypothesis.

## Main definitions

* `Categorification.EndCornerPart.map`,
* `Stendhal.CupCap.plusWindowCornerHom`, `Stendhal.CupCap.cutWindowLayerCornerHom`.

## Main results

* `Stendhal.CupCap.plusWindowTopCutEquiv_natural`, `Stendhal.CupCap.plusWindowHomCut_natural`.
-/

noncomputable section

universe u

namespace Categorification

section Generic

variable {k : Type*} [CommRing k] {R : Type u} [Ring R] {V V' : Type u} [AddCommGroup V]
  [Module k V] [AddCommGroup V'] [Module k V'] {ψ : R →ₙ+* Module.End k V}
  {ε : Module.End k V} {hcomm : ∀ g, ε * ψ g = ψ g * ε} {hone : ψ 1 * ε = ε}
  {ψ' : R →ₙ+* Module.End k V'} {ε' : Module.End k V'} {hcomm' : ∀ g, ε' * ψ' g = ψ' g * ε'}
  {hone' : ψ' 1 * ε' = ε'}

namespace EndCornerPart

/-- **A map intertwining the actions and the idempotents** induces an `R`-linear map of the
corners. -/
def map (z : V →ₗ[k] V') (hz : ∀ g v, z (ψ g v) = ψ' g (z v)) (hε : ∀ v, z (ε v) = ε' (z v)) :
    EndCornerPart ψ ε hcomm hone →ₗ[R] EndCornerPart ψ' ε' hcomm' hone' where
  toFun x := mk (z x.val) ((hε x.val).symm.trans (congrArg z x.prop))
  map_add' x y := ext (map_add z x.val y.val)
  map_smul' g x := ext (hz g x.val)

theorem map_val (z : V →ₗ[k] V') (hz : ∀ g v, z (ψ g v) = ψ' g (z v))
    (hε : ∀ v, z (ε v) = ε' (z v)) (x : EndCornerPart ψ ε hcomm hone) :
    (map (hcomm' := hcomm') (hone' := hone') z hz hε x).val = z x.val :=
  rfl

theorem map_le_comap (z : V →ₗ[k] V') (hz : ∀ g v, z (ψ g v) = ψ' g (z v))
    (hε : ∀ v, z (ε v) = ε' (z v)) {F : Submodule k V} {F' : Submodule k V'}
    (hF : ∀ g : R, ∀ v ∈ F, ψ g v ∈ F) (hF' : ∀ g : R, ∀ v ∈ F', ψ' g v ∈ F')
    (hzF : ∀ v ∈ F, z v ∈ F') :
    endCornerSub ψ ε hcomm hone F hF ≤
      (endCornerSub ψ' ε' hcomm' hone' F' hF').comap (map z hz hε) :=
  fun x hx => hzF x.val hx

end EndCornerPart

end Generic

namespace Stendhal.CupCap

open KLR KLRAlgebra TypeA

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αC" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "cN" => Multiset.card (stendhalWeight 2 ν₀)

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (so that linear maps over it elaborate). -/
private abbrev plusFactorNonAssocSemiringH :
    NonAssocSemiring (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) :=
  Semiring.toNonAssocSemiring

attribute [local instance high] plusFactorNonAssocSemiringH

variable (X X' : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [AddCommGroup X'] [Module k X']
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X']
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X'] (hQ : KLRSymm Q)
  (f : X →ₗ[PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ] X')
  (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "Bp(" Z ")" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ Z) hQ
set_option hygiene false in
local notation "Rx(" Z ")" => PlusRes j hj Q Λ Λc θ γ ν₀ Z
set_option hygiene false in
local notation "WE(" Z ")" => windowEndAt j hj Q Λ Λc θ γ ν₀ Z hQ s
set_option hygiene false in
local notation "Epart(" Z ")" => EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ Z hQ s)
  (windowEndAt j hj Q Λ Λc θ γ ν₀ Z hQ s (redOrderedKLR k Q Λc ν₀))
  (windowEndAt_comm Z hQ s) (windowEndAt_one_mul Z hQ s)
set_option hygiene false in
local notation "Ftop(" Z ")" => endCornerSub _ _ (windowEndAt_comm Z hQ s)
  (windowEndAt_one_mul Z hQ s) (plusHeadFilt j hj Q Λ Λc θ γ ν₀ Z hQ s 1)
  (plusHeadFilt_action Z hQ s 1)
set_option hygiene false in
local notation "CLay(" Z ")" => SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ
  (PlusRes j hj Q Λ Λc θ γ ν₀ Z) (midPos j s) 0)
  (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ Z) (midPos j s) 0)
set_option hygiene false in
local notation "PM(" Z ")" => plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) Z
set_option hygiene false in
local notation "Cl(" Z ")" => cutLayerAct (Λ := cutLabels j hj Λ) hQ (N := Rx(Z))
  (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
    (cutLoading j hj θ γ s)) 0
set_option hygiene false in
local notation "CWH(" Z ")" => cutWindowResLayerHom (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Z s
set_option hygiene false in
local notation "CWLC(" Z ")" => CutWindowLayerCorner (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Z hQ s
set_option hygiene false in
local notation "PWR(" Z ")" => plusWindowTopRangeEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Z hQ s
set_option hygiene false in
local notation "PWTCE(" Z ")" => plusWindowTopCutEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) Z hQ s hs
set_option hygiene false in
local notation "fS" => cutStandardMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
  (plusBlocksMidHom hQ f)

/-! ### The map of the plus corners -/

/-- `S_+(f)` commutes with the window `ι_s(g)`. -/
theorem windowEndAt_natural (g : Rw) (v : PlusStandard Q Λ Λc j hj θ ν₀ γ X hQ) :
    fS (WE(X) g v) = WE(X') g (fS v) :=
  (congrArg fS (LinearMap.congr_fun (windowEndAt_eq_cutStandardAction X hQ s g) v)).trans
    ((cutStandardMap_action Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) hQ
      (plusBlocksMidHom hQ f) _ v).trans
      (LinearMap.congr_fun (windowEndAt_eq_cutStandardAction X' hQ s g) (fS v)).symm)

/-- `S_+(f)` preserves the head-strand filtration. -/
theorem plusHeadFilt_natural (m : ℕ) (v : PlusStandard Q Λ Λc j hj θ ν₀ γ X hQ)
    (hv : v ∈ plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s m) :
    fS v ∈ plusHeadFilt j hj Q Λ Λc θ γ ν₀ X' hQ s m :=
  cutStandardMap_mem_cutMackeyFiltLower_hom (plusBlocksMidHom hQ f) hv

/-- **The map `e'_s S_+(X) → e'_s S_+(X')` induced by `f`**, `W`-linear. -/
def plusWindowCornerHom : Epart(X) →ₗ[Rw] Epart(X') :=
  EndCornerPart.map fS (windowEndAt_natural X X' hQ f s)
    (windowEndAt_natural X X' hQ f s (redOrderedKLR k Q Λc ν₀))

theorem plusWindowCornerHom_val (x : Epart(X)) :
    (plusWindowCornerHom X X' hQ f s x).val = fS x.val :=
  rfl

/-- The map induced by `f` on the tops `e'_s S_+(X) / (F_{N-1} ∩ e'_s S_+(X))`. -/
def plusWindowTopHom : (Epart(X) ⧸ Ftop(X)) →ₗ[Rw] (Epart(X') ⧸ Ftop(X')) :=
  Submodule.mapQ _ _ (plusWindowCornerHom X X' hQ f s)
    (EndCornerPart.map_le_comap _ _ _ _ _ (plusHeadFilt_natural X X' hQ f s 1))

/-! ### The map of the cut corners -/

/-- `S_cut(Res f)` commutes with the window acting through `Res X`. -/
theorem cutWindowResLayerHom_natural (g : Rw) (y : CLay(X)) :
    resLayerHom f s (CWH(X) g y) = CWH(X') g (resLayerHom f s y) :=
  cutStandardLayerHom_layerMap (plusResHom f) (PM(X) (tensorOfKLR Q Λc ν₀ g))
    (PM(X') (tensorOfKLR Q Λc ν₀ g)) (plusResHom_plusMidEnd X X' f _) (midPos j s) 0 y

/-- `S_cut(Res f)` commutes with `e(l)`. -/
theorem cutLoadingLayer_natural (y : CLay(X)) :
    resLayerHom f s (Cl(X) y) = Cl(X') (resLayerHom f s y) :=
  cutStandardLayerHom_act (plusResHom f) 0 hQ _ y

/-- **The map `e(l) · 𝕊Lay^c(Res X) → e(l) · 𝕊Lay^c(Res X')` induced by `Res f`**,
`W`-linear. -/
def cutWindowLayerCornerHom : CWLC(X) →ₗ[Rw] CWLC(X') :=
  EndCornerPart.map (resLayerHom f s) (cutWindowResLayerHom_natural X X' f s)
    (cutLoadingLayer_natural X X' hQ f s)

theorem cutWindowLayerCornerHom_val (z : CWLC(X)) :
    (cutWindowLayerCornerHom X X' hQ f s z).val = resLayerHom f s z.val :=
  rfl

/-! ### Naturality -/

variable (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)

open Classical in
/-- `plusWindowTopRangeEquiv ∘ plusWindowTopEquiv` carries the map induced by `f` to the map of
layers induced by `f`. -/
theorem plusWindowTopRange_natural (hsp : KLRSymm Sp) (x : Epart(X)) :
    PWR(X') (plusWindowTopEquiv (ν₀ := ν₀) X' hQ s hsp hs
        (Submodule.Quotient.mk (plusWindowCornerHom X X' hQ f s x))) =
      ⟨plusLayerHom hQ f s cN (PWR(X) (plusWindowTopEquiv (ν₀ := ν₀) X hQ s hsp hs
          (Submodule.Quotient.mk x)) : SubLayer _ _),
        plusLayerHom_mem_range X X' hQ f s _ cN
          (PWR(X) (plusWindowTopEquiv (ν₀ := ν₀) X hQ s hsp hs (Submodule.Quotient.mk x))).2⟩ :=
  rfl

open Classical in
/-- **The top of `e'_s S_+(X)` is `e(l) · 𝕊Lay^c` naturally in `X`** (Webster v3, Lemma 7.19,
trace half, step L5): `plusWindowTopCutEquiv` carries the map induced by `f` on the tops to the
map induced by `Res f` on `e(l) · 𝕊Lay^c`. -/
theorem plusWindowTopCutEquiv_natural (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (x : Epart(X)) :
    PWTCE(X') hsc hsp hsr (Submodule.Quotient.mk (plusWindowCornerHom X X' hQ f s x)) =
      cutWindowLayerCornerHom X X' hQ f s (PWTCE(X) hsc hsp hsr (Submodule.Quotient.mk x)) :=
  have h1 := congrArg (fun z => (windowCommonRedOrderedEquiv (ν₀ := ν₀) X' hQ s hs
      hsc hsp hsr z : CLay(X'))) (plusWindowTopRange_natural X X' hQ f s hs hsp x)
  have h2 := windowCommonRedOrderedEquiv_natural X X' hQ f s hs hsc hsp hsr
    (PWR(X) (plusWindowTopEquiv (ν₀ := ν₀) X hQ s hsp hs (Submodule.Quotient.mk x)))
  EndCornerPart.ext (h1.trans h2)

open Classical in
/-- **The Hom form of the leading layer is natural in `X`** (Webster v3, Lemma 7.19, trace half,
step L5): the map `h ↦ (top ≃ e(l) · 𝕊Lay^c) ∘ (projection to the top) ∘ h` of
`plusWindowHomCut_bijective` carries composition with the map `e'_s S_+(X) → e'_s S_+(X')`
induced by `f` to composition with the map `e(l) · 𝕊Lay^c(Res X) → e(l) · 𝕊Lay^c(Res X')`
induced by `Res f`. -/
theorem plusWindowHomCut_natural (hsc : KLRSymm Sc) (hsp : KLRSymm Sp) (hsr : IsRedOrdered s)
    (L : Type) [AddCommGroup L] [Module Rw L] (h : L →ₗ[Rw] Epart(X)) :
    (PWTCE(X') hsc hsp hsr).toLinearMap ∘ₗ ((Ftop(X')).mkQ ∘ₗ
        (plusWindowCornerHom X X' hQ f s ∘ₗ h)) =
      cutWindowLayerCornerHom X X' hQ f s ∘ₗ
        ((PWTCE(X) hsc hsp hsr).toLinearMap ∘ₗ ((Ftop(X)).mkQ ∘ₗ h)) :=
  LinearMap.ext fun l => plusWindowTopCutEquiv_natural X X' hQ f s hs hsc hsp hsr (h l)

end Stendhal.CupCap

end Categorification
