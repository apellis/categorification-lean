/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutNaturalCorner
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowTop

/-!
# The Hom form of the leading layer

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the Hom form).

The window algebra `W` acts on the layer `0` of `S_cut(Res X)` at the cut `midPos s` through
`Res X` (`cutWindowResLayerHom`), and the corner `e(l) · 𝕊Lay^c` of the cut loading `l` is a
`W`-module (`CutWindowLayerCorner`). Since (T) is `W`-linear (`windowCommonRedOrderedEquiv_window`),
it is a `W`-linear isomorphism `e'_s (F_N / F_{N-1}) ≃ e(l) · 𝕊Lay^c`
(`plusCutWindowLayerEquiv`), and with `plusWindowTopEquiv` the top of the head-strand
filtration of `e'_s S_+(X)` is `W`-isomorphic to `e(l) · 𝕊Lay^c` (`plusWindowTopCutEquiv`).
Under the route hypothesis `hlay` of `plusWindowCorner_devissage` (the coinduced-layer hypothesis,
tracked for removal), composing with the projection to the top and with this isomorphism is a
bijection `Hom_W(L, e'_s S_+(X)) → Hom_W(L, e(l) · 𝕊Lay^c)` (`plusWindowHomCut_bijective`).

## Main definitions

* `Stendhal.CupCap.cutWindowResLayerHom`, `Stendhal.CupCap.CutWindowLayerCorner`,
  `Stendhal.CupCap.plusCutWindowLayerEquiv`, `Stendhal.CupCap.plusWindowTopCutEquiv`.

## Main results

* `Categorification.bijective_linearEquiv_comp`,
* `Stendhal.CupCap.plusCutWindowLayerEquiv_val`, `Stendhal.CupCap.plusWindowHomCut_bijective`.
-/

noncomputable section

namespace Categorification

/-- Composing with a linear equivalence is a bijection on linear maps. -/
theorem bijective_linearEquiv_comp {R L M M' : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    Function.Bijective fun h : L →ₗ[R] M => e.toLinearMap ∘ₗ h :=
  ⟨fun _ _ hh => LinearMap.ext fun x => e.injective (LinearMap.congr_fun hh x),
    fun h' => ⟨e.symm.toLinearMap ∘ₗ h', LinearMap.ext fun x => e.apply_symm_apply (h' x)⟩⟩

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
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)
  (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "Rx" => PlusRes j hj Q Λ Λc θ γ ν₀ X
set_option hygiene false in
local notation "CLay" => SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ
  (PlusRes j hj Q Λ Λc θ γ ν₀ X) (midPos j s) 0)
  (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X) (midPos j s) 0)
set_option hygiene false in
local notation "PM" => plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
  (γ := γ) (ν₀ := ν₀) X
set_option hygiene false in
local notation "Cl" => cutLayerAct (Λ := cutLabels j hj Λ) hQ (N := Rx)
  (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
    (cutLoading j hj θ γ s)) 0
set_option hygiene false in
local notation "cN" => Multiset.card (stendhalWeight 2 ν₀)

set_option hygiene false in
local notation "PWR" => plusWindowTopRangeEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

set_option hygiene false in
local notation "CWE" => cutWindowLayerEnd (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s

set_option hygiene false in
local notation "CWEm" => cutWindowLayerEnd_mul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s

set_option hygiene false in
local notation "CWE0" => cutWindowLayerEnd_zero (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s

set_option hygiene false in
local notation "CWEa" => cutWindowLayerEnd_add (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s

set_option hygiene false in
local notation "CWHc" => cutWindowResLayerHom_comm (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

set_option hygiene false in
local notation "CWH1" => cutWindowResLayerHom_one_mul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

set_option hygiene false in
local notation "CWH" => cutWindowResLayerHom (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s

set_option hygiene false in
local notation "CWLC" => CutWindowLayerCorner (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

set_option hygiene false in
local notation "PCWE" => plusCutWindowLayerEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s hs

set_option hygiene false in
local notation "PWTCE" => plusWindowTopCutEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s hs

omit [Module k X] [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
theorem plusMidEnd_zero : PM 0 = 0 := by
  have h := plusMidEnd_add (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) X 0 0
  rw [add_zero] at h
  exact (add_eq_left.1 h.symm)

/-- The action of `g ∈ W` on the layer `0` of `S_cut(Res X)` at the cut `midPos s`. -/
def cutWindowLayerEnd (g : Rw) : Module.End k CLay :=
  cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0

set_option hygiene false in
local notation "RE" => PlusRes j hj Q Λ Λc θ γ ν₀ X →ₗ[cutFactorAlgebra Q (cutLabels j hj Λ) θ γ]
  PlusRes j hj Q Λ Λc θ γ ν₀ X

theorem cutWindowLayerEnd_apply (g : Rw) (y : CLay) :
    CWE g y = cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0 y := rfl

theorem cutWindowLayerEnd_mul (g g' : Rw) : CWE (g * g') = CWE g * CWE g' := by
  have hc : PM (tensorOfKLR Q Λc ν₀ g) ∘ₗ PM (tensorOfKLR Q Λc ν₀ g') =
      PM (tensorOfKLR Q Λc ν₀ (g * g')) := plusMidEnd_comp_tensorOfKLR X g g'
  refine LinearMap.ext fun y => ?_
  have e1 := cutWindowLayerEnd_apply X s (g * g') y
  have e2 := cutWindowLayerEnd_apply X s g (CWE g' y)
  have e3 := cutWindowLayerEnd_apply X s g' y
  have e4 := cutStandardLayerMap_comp (midPos j s) 0 (PM (tensorOfKLR Q Λc ν₀ g))
    (PM (tensorOfKLR Q Λc ν₀ g')) y
  have e5 := congrArg (fun F : RE => cutStandardLayerMap F (midPos j s) 0 y) hc
  exact e1.trans (e5.symm.trans (e4.symm.trans ((congrArg _ e3.symm).trans e2.symm)))

theorem cutWindowLayerEnd_add (g g' : Rw) : CWE (g + g') = CWE g + CWE g' := by
  have h0 : tensorOfKLR Q Λc ν₀ (g + g') = tensorOfKLR Q Λc ν₀ g + tensorOfKLR Q Λc ν₀ g' := by
    simp only [tensorOfKLR, map_add]
  refine LinearMap.ext fun y => ?_
  have e1 := cutWindowLayerEnd_apply X s (g + g') y
  have e5 := congrArg (fun u : TensorProductAlgebra k Q Λc ν₀ =>
    cutStandardLayerMap (PM u) (midPos j s) 0 y) h0
  have e6 := congrArg (fun F : RE => cutStandardLayerMap F (midPos j s) 0 y)
    (plusMidEnd_add X (tensorOfKLR Q Λc ν₀ g) (tensorOfKLR Q Λc ν₀ g'))
  have e7 := LinearMap.congr_fun (cutStandardLayerMap_add (midPos j s) 0
    (PM (tensorOfKLR Q Λc ν₀ g)) (PM (tensorOfKLR Q Λc ν₀ g'))) y
  exact e1.trans (e5.trans (e6.trans e7))

theorem cutWindowLayerEnd_zero : CWE 0 = 0 := by
  have h0 : tensorOfKLR Q Λc ν₀ (0 : Rw) = 0 := by simp only [tensorOfKLR, map_zero]
  refine LinearMap.ext fun y => ?_
  have e1 := cutWindowLayerEnd_apply X s 0 y
  have e5 := congrArg (fun u : TensorProductAlgebra k Q Λc ν₀ =>
    cutStandardLayerMap (PM u) (midPos j s) 0 y) h0
  have e6 := congrArg (fun F : RE => cutStandardLayerMap F (midPos j s) 0 y)
    (plusMidEnd_zero (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ)
      (ν₀ := ν₀) X)
  have e7 := LinearMap.congr_fun (cutStandardLayerMap_zero
    (N := PlusRes j hj Q Λ Λc θ γ ν₀ X) (Q := Q) (Λ := cutLabels j hj Λ) (θ := θ) (β := γ)
    (midPos j s) 0) y
  exact e1.trans (e5.trans (e6.trans e7))

/-- **The window algebra on the layer `0` of `S_cut(Res X)`** at the cut `midPos s`, acting
through `Res X`: a non-unital ring map `W → End_k(𝕊Lay^c)`. -/
def cutWindowResLayerHom : Rw →ₙ+* Module.End k CLay where
  toFun := CWE
  map_mul' := CWEm
  map_zero' := CWE0
  map_add' := CWEa

theorem cutWindowResLayerHom_apply (g : Rw) :
    CWH g =
      cutStandardLayerMap (PM (tensorOfKLR Q Λc ν₀ g)) (midPos j s) 0 :=
  rfl

theorem cutWindowResLayerHom_comm (g : Rw) :
    Cl * CWH g = CWH g * Cl :=
  LinearMap.ext fun y => (cutStandardLayerMap_act (PM (tensorOfKLR Q Λc ν₀ g)) 0 hQ
    (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
      (cutLoading j hj θ γ s)) y).symm

theorem cutWindowResLayerHom_one_mul : CWH 1 * Cl = Cl := by
  have h1 : tensorOfKLR Q Λc ν₀ (1 : Rw) = 1 := by simp only [tensorOfKLR, map_one]
  refine LinearMap.ext fun y => ?_
  have e1 := cutWindowLayerEnd_apply X s 1 (Cl y)
  have e5 := congrArg (fun u : TensorProductAlgebra k Q Λc ν₀ =>
    cutStandardLayerMap (PM u) (midPos j s) 0 (Cl y)) h1
  have e6 := LinearMap.congr_fun (cutWindowCorner_one X hQ s) y
  exact e1.trans (e5.trans e6)

/-- **The corner `e(l) · 𝕊Lay^c`** of the cut loading in the layer `0` of `S_cut(Res X)`, a
`W`-module through `Res X`. -/
abbrev CutWindowLayerCorner : Type :=
  EndCornerPart (CWH) Cl (CWHc)
    (CWH1)

/-- The corner `e(l) · 𝕊Lay^c` as the range of `e(l)`, as an additive group. -/
def cutWindowLayerCornerRangeEquiv :
    LinearMap.range (Cl) ≃+ CWLC :=
  (EndCornerPart.rangeEquiv (ψ := CWH) (hcomm := CWHc) (hone := CWH1)
    (cutLayerAct_e_idem (Λ := cutLabels j hj Λ) (N := PlusRes j hj Q Λ Λc θ γ ν₀ X)
      (n := midPos j s) 0 hQ (cutLoading j hj θ γ s))).symm

set_option hygiene false in
local notation "CW" => cutWindowCorner Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ)
  (ν₀ := ν₀) X hQ s

/-- The range of `e_red · e(l)` is the range of `e(l)`. -/
def cutWindowRedOrderedRangeEquiv :
    LinearMap.range (CW (tensorOfKLR Q Λc ν₀ (redOrderedKLR k Q Λc ν₀))) ≃ₗ[k]
      LinearMap.range (Cl) :=
  LinearEquiv.ofEq _ _ (congrArg LinearMap.range (cutWindowCorner_redOrdered X hQ s))

variable (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)

open Classical in
/-- (T) between the two corners, as an additive group. -/
def plusCutWindowLayerAddEquiv (hsc : KLRSymm Sc) (hsp : KLRSymm Sp) (hsr : IsRedOrdered s) :
    PlusWindowLayerCorner j hj Q Λ Λc θ γ ν₀ X hQ s ≃+ CWLC :=
  (PWR).trans (((windowCommonRedOrderedEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr).trans
    (cutWindowRedOrderedRangeEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s)).toAddEquiv.trans
    (cutWindowLayerCornerRangeEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s))

set_option hygiene false in
local notation "WL" => windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s

/-- The window action on the source of (T). -/
theorem plusWindowTopRangeEquiv_smul (g : Rw)
    (x : PlusWindowLayerCorner j hj Q Λ Λc θ γ ν₀ X hQ s) :
    (PWR) (g • x) = ⟨WL g cN ((PWR) x : SubLayer _ _),
      windowLayerAct_mem_range_redOrdered X hQ s g ((PWR) x)⟩ :=
  Subtype.ext rfl

open Classical in
theorem plusCutWindowLayerAddEquiv_val (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s)
    (x : PlusWindowLayerCorner j hj Q Λ Λc θ γ ν₀ X hQ s) :
    (plusCutWindowLayerAddEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s hs hsc hsp hsr x).val =
      (windowCommonRedOrderedEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr ((PWR) x) : CLay) :=
  rfl

theorem cutWindowLayerCorner_smul_val (g : Rw) (z : CWLC) : (g • z).val = CWH g z.val :=
  rfl

open Classical in
/-- **(T) as a `W`-linear isomorphism** (Webster v3, Lemma 7.19, trace half, step L5): the
corner `e'_s (F_N / F_{N-1})` of the layer `N` of `𝕊(S_+ X)` is `W`-isomorphic to the corner
`e(l) · 𝕊Lay^c` of the layer `0` of `S_cut(Res X)`, for red-ordered `s` satisfying the head
condition. -/
def plusCutWindowLayerEquiv (hsc : KLRSymm Sc) (hsp : KLRSymm Sp) (hsr : IsRedOrdered s) :
    PlusWindowLayerCorner j hj Q Λ Λc θ γ ν₀ X hQ s ≃ₗ[Rw] CWLC where
  toAddEquiv := plusCutWindowLayerAddEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s hs hsc hsp hsr
  map_smul' g x := EndCornerPart.ext
    ((plusCutWindowLayerAddEquiv_val X hQ s hs hsc hsp hsr (g • x)).trans
      (((congrArg (fun z => (windowCommonRedOrderedEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr z :
          CLay)) (plusWindowTopRangeEquiv_smul X hQ s g x)).trans
        (windowCommonRedOrderedEquiv_window X hQ s hs hsc hsp hsr g ((PWR) x))).trans
      (congrArg (CWH g) (plusCutWindowLayerAddEquiv_val X hQ s hs hsc hsp hsr x).symm)))

open Classical in
theorem plusCutWindowLayerEquiv_val (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (x : PlusWindowLayerCorner j hj Q Λ Λc θ γ ν₀ X hQ s) :
    (PCWE hsc hsp hsr x).val =
      (windowCommonRedOrderedEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr
        ((PWR) x) : CLay) :=
  rfl

open Classical in
/-- **The top of `e'_s S_+(X)` is `e(l) · 𝕊Lay^c`** (Webster v3, Lemma 7.19, trace half, step
L5): `e'_s S_+(X) / (F_{N-1} ∩ e'_s S_+(X)) ≃ e(l) · 𝕊Lay^c` as `W`-modules. -/
def plusWindowTopCutEquiv (hsc : KLRSymm Sc) (hsp : KLRSymm Sp) (hsr : IsRedOrdered s) :
    (EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s)
        (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s (redOrderedKLR k Q Λc ν₀))
        (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s) ⧸
      endCornerSub _ _ (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)
        (plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s 1) (plusHeadFilt_action X hQ s 1)) ≃ₗ[Rw]
      CWLC :=
  (plusWindowTopEquiv X hQ s hsp hs).trans (PCWE hsc hsp hsr)


/-- A loading component of the top-window comparison is applied to the class
of the plus representative at that window loading. -/
theorem plusWindowTopCutEquiv_mk_proj (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (w : {w : Seq (stendhalWeight 2 ν₀) // IsRedOrdered w})
    (x : EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s)
      (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s (redOrderedKLR k Q Λc ν₀))
      (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)) :
    let Bp := BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ
    let z : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (midPos j s + Multiset.card (stendhalWeight 2 ν₀)) (Multiset.card (stendhalWeight 2 ν₀)))
        (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
          (midPos j s + Multiset.card (stendhalWeight 2 ν₀))
          (Multiset.card (stendhalWeight 2 ν₀))) :=
      Submodule.Quotient.mk ⟨x.val, plusWindowCornerFilt_top X hQ hsp s hs x⟩
    cutWindowCorner Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)
        X hQ s (tensorOfKLR Q Λc ν₀ (e w.1))
        ((plusWindowTopCutEquiv (ν₀ := ν₀) X hQ s hs hsc hsp hsr) (Submodule.Quotient.mk x)).val =
      (windowCommonCornerEquiv X hQ s hs hsc hsp w.1 hsr w.2
        ⟨windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s (e w.1)
          (Multiset.card (stendhalWeight 2 ν₀)) z, LinearMap.mem_range_self _ _⟩).1 := by
  intro Bp z
  have hval : ((((PWR) (plusWindowTopEquiv (ν₀ := ν₀) X hQ s hsp hs (Submodule.Quotient.mk x))) :
      LinearMap.range (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s (redOrderedKLR k Q Λc ν₀)
        (Multiset.card (stendhalWeight 2 ν₀)))) : SubLayer _ _) = z := rfl
  refine (congrArg (cutWindowCorner Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ)
    (ν₀ := ν₀) X hQ s (tensorOfKLR Q Λc ν₀ (e w.1)))
    (plusCutWindowLayerEquiv_val (ν₀ := ν₀) X hQ s hs hsc hsp hsr _)).trans ?_
  refine (windowCommonRedOrderedEquiv_proj X hQ s hs hsc hsp hsr w _).trans ?_
  exact congrArg (fun t => (windowCommonCornerEquiv X hQ s hs hsc hsp w.1 hsr w.2 t).1)
    (Subtype.ext (congrArg (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s (e w.1)
      (Multiset.card (stendhalWeight 2 ν₀))) hval))

open Classical in
/-- **The Hom form of the leading layer** (Webster v3, Lemma 7.19, trace half, step L5). Route
hypothesis `hlay` (the coinduced-layer hypothesis of `plusWindowCorner_devissage`, a route
hypothesis of the current proof, tracked for removal): the layers of the head-strand filtration
of `e'_s S_+(X)` from the first on are right orthogonal to `L`. Then
`h ↦ (top ≃ e(l) · 𝕊Lay^c) ∘ (projection to the top) ∘ h` is a bijection
`Hom_W(L, e'_s S_+(X)) → Hom_W(L, e(l) · 𝕊Lay^c)`. -/
theorem plusWindowHomCut_bijective (hsc : KLRSymm Sc) (hsp : KLRSymm Sp) (hsr : IsRedOrdered s)
    (L : Type) [AddCommGroup L] [Module Rw L]
    (hlay : ∀ m, 1 ≤ m → IsRightOrthogonal Rw L
      ((endCornerSub _ _ (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)
          (plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s m) (plusHeadFilt_action X hQ s m)).map
        (endCornerSub _ _ (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)
          (plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s (m + 1))
          (plusHeadFilt_action X hQ s (m + 1))).mkQ)) :
    Function.Bijective fun h : L →ₗ[Rw] (EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s)
        (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s (redOrderedKLR k Q Λc ν₀))
        (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)) =>
      (PWTCE hsc hsp hsr).toLinearMap ∘ₗ
        ((endCornerSub _ _ (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)
          (plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s 1) (plusHeadFilt_action X hQ s 1)).mkQ ∘ₗ h) :=
  (bijective_linearEquiv_comp (PWTCE hsc hsp hsr)).comp
    (plusWindowCorner_devissage X hQ s L hlay)

end Stendhal.CupCap

end Categorification
