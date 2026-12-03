/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonAction
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonCorner
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowTop

/-!
# The two halves of (T_w) characterized by the layer maps

Used for Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the
`W`-linearity of (T)).

The corner equivalence `cutLoadingIndLayerEquiv` of an ordered loading sends `y` to the class
of the unique `u` in the corner of the induced layer with `cutMackeyLayerMap u = y`
(`cutLoadingIndLayerEquiv_coe_of_map`, `cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv`).
Through this, the plus half `windowCommonPlusEquiv` of (T_w) is characterized by the common span
map `Φ⋆` (`windowCommonSpanMap_windowCommonPlusEquiv`), and the cut half
`cutWindowSpanCornerEquiv` by `Ξ_{q₁}` (`cutMackeyLayerMap_cutWindowSpanCornerEquiv`). The
window `ι_s(g)` acts on the layers of `𝕊(S_+ X)` as `ι_s(g)` in the affine KLR algebra
(`windowLayerAct_eq_cutLayerAct`), and `Ξ_{q₁}` carries the window conjugate of a general `g`
to `Ind(g)` (`indMackeyLeftMap_cutWindowConj_general`). For every layer and red-ordered exterior
loading, the ordered-loading quotient restricts to an equivalence on the window corner.
Acting by the window corresponds to applying its affine action and projecting to the corner
(`windowAffineLayerCornerEquiv_window`). No new hypothesis.

## Main definitions

* `Stendhal.cutLayerIndexCast`.

## Main results

* `Stendhal.cutLoadingIndLayerEquiv_coe_of_map`,
  `Stendhal.cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv`,
* `Stendhal.CupCap.windowLayerAct_eq_cutLayerAct`,
  `Stendhal.CupCap.windowCommonSpanMap_windowCommonPlusEquiv`,
  `Stendhal.CupCap.cutMackeyLayerMap_cutWindowSpanCornerEquiv`,
  `Stendhal.CupCap.indMackeyLeftMap_cutWindowConj_general`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

section Generic

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
  {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ

variable (Q Λ θ β N) in
/-- The layers of `𝕊(N)` at two equal cuts. -/
def cutLayerIndexCast {n n' : ℕ} (h : n = n') (c : ℕ) :
    SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c) ≃ₗ[k]
      SubLayer (cutMackeyFilt Q Λ θ β N n' c) (cutMackeyFiltLower Q Λ θ β N n' c) := by
  subst h
  exact LinearEquiv.refl k _

theorem cutLayerCornerCast_coe {n n' : ℕ} (h : n = n') (l : Seq (α + δ)) (c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c)) :
    (cutLayerCornerCast (Λ := Λ) (N := N) hQ h l c y : SubLayer _ _) =
      cutLayerIndexCast Q Λ θ β N h c (y : SubLayer _ _) := by
  subst h
  rfl

theorem cutLayerMapCornerCast_coe {n n' : ℕ} (h : n = n')
    (g : N →ₗ[cutFactorAlgebra Q Λ θ β] N) (l : Seq (α + δ)) (c : ℕ)
    (y : (LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c)).map (cutStandardLayerMap g n c)) :
    (cutLayerMapCornerCast (Λ := Λ) (N := N) hQ h g l c y : SubLayer _ _) =
      cutLayerIndexCast Q Λ θ β N h c (y : SubLayer _ _) := by
  subst h
  rfl

theorem cutLayerIndexCast_act {n n' : ℕ} (h : n = n') {z : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (hz' : PreservesMackeyFilt n' (Multiset.card α) z) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerIndexCast Q Λ θ β N h c (cutLayerAct hQ hz c y) =
      cutLayerAct hQ hz' c (cutLayerIndexCast Q Λ θ β N h c y) := by
  subst h
  rfl

theorem cutLayerIndexCast_layerMap {n n' : ℕ} (h : n = n')
    (g : N →ₗ[cutFactorAlgebra Q Λ θ β] N) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerIndexCast Q Λ θ β N h c (cutStandardLayerMap g n c y) =
      cutStandardLayerMap g n' c (cutLayerIndexCast Q Λ θ β N h c y) := by
  subst h
  rfl

/-- **`cutLoadingIndLayerEquiv` by the layer map**: it sends `y` to the class of any `u` in the
corner of the induced layer with `cutMackeyLayerMap u = y`. -/
theorem cutLoadingIndLayerEquiv_coe_of_map (l : Seq (α + δ))
    (hl : l ∈ cutOrderedLoadings (a := a) (r := r) θ β) (n c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c))
    (u : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c))
    (hu : u ∈ LinearMap.range (indLayerAct (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c))
    (hmap : cutMackeyLayerMap Q Λ θ β N n c u = y) :
    (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c y :
        IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c) =
      indLayerCastEquiv Q Λ θ β N n c u := by
  have hy : cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c ⟨u, hu⟩ = y :=
    Subtype.ext ((cutLoadingLayerEquiv_apply (Λ := Λ) (N := N) hQ l hl n c ⟨u, hu⟩).trans hmap)
  have h := cutLoadingIndLayerEquiv_apply_cutLoadingLayerEquiv (Λ := Λ) (N := N) n c hQ l hl
    ⟨u, hu⟩
  exact (congrArg (fun t => (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c t :
    IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c)) hy).symm.trans h

/-- **The layer map inverts `cutLoadingIndLayerEquiv`**: a class `v` of the induced layer equal
to the image of `y` maps to `y` under `cutMackeyLayerMap`. -/
theorem cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv (l : Seq (α + δ))
    (hl : l ∈ cutOrderedLoadings (a := a) (r := r) θ β) (n c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c))
    (v : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c))
    (hv : indLayerCastEquiv Q Λ θ β N n c v =
      (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c y :
        IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c)) :
    cutMackeyLayerMap Q Λ θ β N n c v = y := by
  have h0 := cutLoadingIndLayerEquiv_apply_cutLoadingLayerEquiv (Λ := Λ) (N := N) n c hQ l hl
    ((cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c).symm y)
  have h1 := (congrArg (fun t => (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c t :
    IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c))
      (LinearEquiv.apply_symm_apply _ y)).symm.trans h0
  have hv' : v = ((cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c).symm y : SubLayer _ _) :=
    (indLayerCastEquiv Q Λ θ β N n c).injective (hv.trans h1)
  rw [hv']
  exact (cutLoadingLayerEquiv_apply (Λ := Λ) (N := N) hQ l hl n c _).symm.trans
    (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ y))

/-- Every element of the corner of `e(l)` in a layer of `𝕊(N)` comes from the corner of `e(l)`
in the induced layer. -/
theorem exists_cutMackeyLayerMap_eq (l : Seq (α + δ))
    (hl : l ∈ cutOrderedLoadings (a := a) (r := r) θ β) (n c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c)) :
    ∃ u ∈ LinearMap.range (indLayerAct (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c), cutMackeyLayerMap Q Λ θ β N n c u = y :=
  ⟨_, ((cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c).symm y).2,
    (cutLoadingLayerEquiv_apply (Λ := Λ) (N := N) hQ l hl n c _).symm.trans
      (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ y))⟩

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
local notation "δP" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) (ν₀ + γ))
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

/-! ### The window as an affine element -/

section Window

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

/-- **`ι_s(g)` is the action of `windowAffine s g`** on `S_+(X)`, read as the partial
standardization of the three blocks of `λ⁺`, for every `g`. -/
theorem windowEndAt_eq_cutStandardAction (g : Rw) :
    windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s g =
      cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
        (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
          (windowAffine j hj Q Λ Λc θ γ ν₀ s g)) := by
  have h0 := castLabels_affineToTensor_windowAffine j hj Q Λ Λc θ γ ν₀ s g
  have he := AlgEquiv.symm_apply_apply (castLabelsTensorProductAlgebra Q (plusBlock_card j hj)
    (plusLabels Λ Λc j hj) (θ + (ν₀ + γ))) (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ
      (ν₀ + γ) (windowAffine j hj Q Λ Λc θ γ ν₀ s g))
  exact (congrArg (plusStandardAction Q Λ Λc j hj θ ν₀ γ X hQ) h0.symm).trans
    (congrArg (blocksStandardAction Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ _ hQ) he)

/-- **The window on the layers is the action of `windowAffine s g`.** -/
theorem windowLayerAct_eq_cutLayerAct (g : Rw) (c : ℕ) :
    windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c =
      cutLayerAct (Λ := plusBlockLabels Λ Λc j hj) hQ (N := Bp)
        (preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g (Multiset.card αP)) c :=
  subLayerAct_congr (windowEndAt_eq_cutStandardAction X hQ s g) _ _ _ _

set_option hygiene false in
local notation "WA" => windowAffine j hj Q Λ Λc θ γ ν₀ s
set_option hygiene false in
local notation "WL" => windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s

open Classical in
private theorem windowAffine_redOrdered_eq_sum :
    WA (redOrderedKLR k Q Λc ν₀) =
      ∑ w ∈ Finset.univ.filter (fun w : Seq (stendhalWeight 2 ν₀) => IsRedOrdered w),
        (e (windowLoading j hj θ γ ν₀ s w) : KLRAlgebra k Sp (αP + δP)) := by
  change windowAffineLinear j hj Q Λ Λc θ γ ν₀ s (redOrderedKLR k Q Λc ν₀) = _
  rw [redOrderedKLR, map_sum]
  exact Finset.sum_congr rfl fun w _ => windowAffine_e Q Λ Λc s w

open Classical in
/-- The affine window projector is absorbed on both sides by the ordered-loading projector
when the exterior loading is red-ordered (Webster v3, §7.3, Lemma 7.19, trace proof). -/
theorem windowAffine_redOrdered_absorb (hs : IsRedOrdered s) :
    let P : KLRAlgebra k Sp (αP + δP) :=
      eSum Sp (cutOrderedLoadings (a := j) (r := 2 + (ℓ - j)) θ (ν₀ + γ))
    P * WA (redOrderedKLR k Q Λc ν₀) = WA (redOrderedKLR k Q Λc ν₀) ∧
      WA (redOrderedKLR k Q Λc ν₀) * P = WA (redOrderedKLR k Q Λc ν₀) := by
  dsimp only
  rw [windowAffine_redOrdered_eq_sum s]
  exact cutAffineOrderedSum_absorb _ _ fun w hw =>
    windowLoading_mem_cutOrderedLoadings hs (Finset.mem_filter.1 hw).2

set_option hygiene false in
local notation "nCut" => midPos j s + Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Aff" => CutShuffle Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
set_option hygiene false in
local notation "LMap" => cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nCut

variable (j hj Q Λ Λc θ γ ν₀) in
/-- The affine action of a window element on layer `c` before partial standardization. -/
abbrev windowAffineLayerAct (g : Rw) (c : ℕ) :=
  indLayerAct (Λ := plusBlockLabels Λ Λc j hj) (N := Bp)
    (preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g (Multiset.card αP)) c

set_option hygiene false in
local notation "AL" => windowAffineLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s
set_option hygiene false in
local notation "Wred" => redOrderedKLR k Q Λc ν₀

/-- The affine window corner maps isomorphically to the standardized window corner in every
outer Mackey layer (Webster v3, §7.3, Lemma 7.19, trace proof). -/
def windowAffineLayerCornerEquiv (hs : IsRedOrdered s) (c : ℕ) :
    LinearMap.range (AL Wred c) ≃ₗ[k] LinearMap.range (WL Wred c) := by
  have hleft (y : Aff) :
      cutExcludedIdem Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp (WA Wred • y) =
        WA Wred • y := by
    change (_ : KLRAlgebra k Sp (αP + δP)) • (WA Wred • y) = _
    rw [smul_smul, (windowAffine_redOrdered_absorb s hs).1]
  have hright (y : Aff) :
      WA Wred • cutExcludedIdem Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp y =
        WA Wred • y := by
    change WA Wred • ((_ : KLRAlgebra k Sp (αP + δP)) • y) = _
    rw [smul_smul, (windowAffine_redOrdered_absorb s hs).2]
  exact (cutAffineLayerCornerEquiv hQ
    (preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s Wred (Multiset.card αP))
    c hleft hright).trans (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
      (windowLayerAct_eq_cutLayerAct X hQ s Wred c).symm))

set_option hygiene false in
local notation "CE" => windowAffineLayerCornerEquiv (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
  (ν₀ := ν₀) X hQ s hs

theorem windowAffineLayerCornerEquiv_apply (hs : IsRedOrdered s) (c : ℕ)
    (y : LinearMap.range (AL Wred c)) :
    (CE c y : SubLayer _ _) = LMap c y.1 := rfl

/-- The layer map carries the affine action of the window to its action after partial
standardization. -/
theorem cutMackeyLayerMap_windowAffineAct (g : Rw) (c : ℕ)
    (y : SubLayer (indMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nCut c)
      (indMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nCut c)) :
    LMap c (AL g c y) = WL g c (LMap c y) :=
  (cutMackeyLayerMap_act hQ
    (preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g (Multiset.card αP)) c y).trans
    (LinearMap.congr_fun (windowLayerAct_eq_cutLayerAct X hQ s g c).symm _)

/-- The window commutes with the red-ordered window idempotent on the layers. -/
theorem windowLayerAct_redOrdered_comm (g : Rw) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (nCut) c)
      (cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp (nCut) c)) :
    WL (redOrderedKLR k Q Λc ν₀) c (WL g c y) = WL g c (WL (redOrderedKLR k Q Λc ν₀) c y) := by
  induction y using Submodule.Quotient.induction_on with
  | H v =>
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact congrArg (fun F => F (v : PlusStandard Q Λ Λc j hj θ ν₀ γ X hQ))
    (windowEndAt_comm X hQ s g)

/-- Acting by the window on the affine corner is represented by applying the affine window
element and projecting back to the corner. The comparison intertwines this action with the
window action on the layer of partial standardization. -/
theorem windowAffineLayerCornerEquiv_window (hs : IsRedOrdered s) (g : Rw) (c : ℕ)
    (y : LinearMap.range (AL Wred c)) :
    (CE c
      ⟨AL Wred c (AL g c y.1), LinearMap.mem_range_self _ _⟩ : SubLayer _ _) =
      WL g c (CE c y : SubLayer _ _) := by
  have hfix (z : LinearMap.range (WL Wred c)) : WL Wred c z.1 = z.1 := by
    obtain ⟨_, z, rfl⟩ := z
    exact (windowLayerAct_mul X hQ s Wred Wred c z).trans
      (congrArg (fun g => WL g c z) redOrderedKLR_mul_self)
  have hy : WL Wred c (LMap c y.1) = LMap c y.1 := hfix (CE c y)
  change LMap c (AL Wred c (AL g c y.1)) = WL g c (LMap c y.1)
  exact (cutMackeyLayerMap_windowAffineAct X hQ s Wred c _).trans
    ((congrArg (WL Wred c) (cutMackeyLayerMap_windowAffineAct X hQ s g c y.1)).trans
      ((windowLayerAct_redOrdered_comm X hQ s g c _).trans (congrArg (WL g c) hy)))

end Window

/-! ### The plus half of (T_w) -/

section Plus

variable (s : Seq (stendhalWeight ℓ (θ + γ)))
  (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

set_option hygiene false in
local notation "nP" => Multiset.card (windowPrefixWt j hj ν₀ s)
set_option hygiene false in
local notation "cN" => Multiset.card (stendhalWeight 2 ν₀)

/-- **The plus half of (T_w) by the layer map** (Webster v3, Lemma 7.19, trace half, step L5):
`Φ⋆(windowCommonPlusEquiv x)` is the class of any `u` in the corner of `e(l⁺_w)` in the induced
layer at the cut `|windowPrefixWt s|` with `cutMackeyLayerMap u = x`. -/
theorem windowCommonSpanMap_windowCommonPlusEquiv (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (x : LinearMap.range (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s (e w) cN))
    (u : SubLayer (indMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN)
      (indMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN))
    (hu : u ∈ LinearMap.range (indLayerAct (N := Bp) (preservesMackeyFilt_e (Q := Sp) (n := nP)
        (n'' := Multiset.card αP) (windowLoading j hj θ γ ν₀ s w)) cN))
    (hmap : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN u =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN (x : SubLayer _ _)) :
    windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
        (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x : mackeyTopOneSpan (Q := Sc)
          (cutLeadingQuad j hj θ γ s h).1 Yc) =
      indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN u := by
  have e1 := windowCommonCornerSpanEquiv_apply X hQ s hs h hsc hsp w
    (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x)
  have e2 : (windowCommonCornerSpanEquiv X hQ s hs h hsc hsp w
      (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x) :
        IndMackeyLayer Sp αP δP Nₒ nP cN) =
      (cutLoadingIndLayerEquiv (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
        (windowLoading j hj θ γ ν₀ s w) (windowLoading_mem_cutOrderedLoadings hsr hwr) nP cN
        (cutLayerCornerCast (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
          (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
          (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
            (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
              (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x)) : IndMackeyLayer Sp αP δP Nₒ nP cN) :=
    congrArg Subtype.val (LinearEquiv.apply_symm_apply
      (windowCommonCornerSpanEquiv X hQ s hs h hsc hsp w) _)
  have hmap' : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN u =
      (cutLayerCornerCast (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
          (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
          (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
            (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
              (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x) : SubLayer _ _) :=
    have hc := cutLayerCornerCast_coe (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
      (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
      (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
        (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
          (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x)
    hmap.trans hc.symm
  exact e1.symm.trans (e2.trans
    (cutLoadingIndLayerEquiv_coe_of_map hQ _ _ nP cN _ u hu hmap'))

end Plus

/-! ### The cut half of (T_w) -/

section Cut

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "nC" => Multiset.card (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s))
set_option hygiene false in
local notation "hC" => Seq.card_prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "Ξc" => indMackeyLeftMap (Q := Sc)
  (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm Yc

/-- **`Ξ_{q₁}` intertwines the window conjugate of `g̃` with `Ind(g)` on the layer**, for every
`g` in the affine KLR algebra of `(μ, μ*)` and `g̃` its middle-block reading. -/
theorem indMackeyLeftMap_cutWindowConj_general
    (q₁ : {q : MackeyQuad (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
          (midPos_le_card_cut s))
          (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut s))
          αC (Multiset.map (Sum.map (id : I → I) (Fin.natAdd j)) (stendhalWeight (ℓ - j) γ)) //
            Multiset.card q.β = 0}) (g : Rw) (y : mackeyTopOneSpan (Q := Sc) q₁.1 Yc) :
    Ξc q₁.1 q₁.2
      ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).conj
        ((BalancedTensor.mapRight (plusWindowEnd X s q₁.1
          (windowBlockElement j hj Q Λ Λc ν₀ g))).restrictScalars k) y :
        MackeyLeftInd Sc Yc q₁.1) =
      indMackeyLayerMap (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
          (plusMidEnd X (tensorOfKLR Q Λc ν₀ g))) nC 0
        (Ξc q₁.1 q₁.2 (y : MackeyLeftInd Sc Yc q₁.1)) := by
  have hc := linearEquiv_conj_coe_apply
    (topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
    ((BalancedTensor.mapRight (plusWindowEnd X s q₁.1
      (windowBlockElement j hj Q Λ Λc ν₀ g))).restrictScalars k) y
  have e1 := plusWindowEnd_windowBlockElement (Λ := Λ) (Λc := Λc) X s q₁.1 g
  have e2 := topOneCornerEquiv_mapRight_botCornerEnd q₁.1 Yc
    (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
    (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
      (plusMidEnd X (tensorOfKLR Q Λc ν₀ g)))
    ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)
  have hm : ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
      (((BalancedTensor.mapRight (plusWindowEnd X s q₁.1
        (windowBlockElement j hj Q Λ Λc ν₀ g))).restrictScalars k)
        ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
        MackeyLeftInd Sc Yc q₁.1) =
      ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
        (BalancedTensor.mapRight (botCornerEnd q₁.1 Yc
          (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
            (plusMidEnd X (tensorOfKLR Q Λc ν₀ g))))
        ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
        MackeyLeftInd Sc Yc q₁.1) :=
    congrArg (fun f => ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
        (BalancedTensor.mapRight f
        ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
        MackeyLeftInd Sc Yc q₁.1)) e1
  have h1 := hc.trans (hm.trans (e2.trans (congrArg
    (fun v : mackeyTopOneSpan (Q := Sc) q₁.1 Yc =>
      BalancedTensor.mapRight (BalancedTensor.mapRight (cutInputHom (a := j) (r := ℓ - j) Q
        (cutLabels j hj Λ) θ γ (plusMidEnd X (tensorOfKLR Q Λc ν₀ g))))
        (v : MackeyLeftInd Sc Yc q₁.1))
    (LinearEquiv.apply_symm_apply _ y))))
  exact (congrArg (Ξc q₁.1 q₁.2) h1).trans
    (indMackeyLeftMap_mapRight (Q := Sc) (N := Yc) (N' := Yc)
      (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm
      (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
        (plusMidEnd X (tensorOfKLR Q Λc ν₀ g)))
      q₁.1 q₁.2 (y : MackeyLeftInd Sc Yc q₁.1))

variable (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

/-- **The cut half of (T_w) by the layer map** (Webster v3, Lemma 7.19, trace half, step L5):
a class `v` of the induced layer `0` of `S_cut(Res X)` with `v = Ξ_{q₁} y` maps under
`cutMackeyLayerMap` to `cutWindowSpanCornerEquiv y`. -/
theorem cutMackeyLayerMap_cutWindowSpanCornerEquiv (hsc : KLRSymm Sc)
    (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s)
    (y : LinearMap.range (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w
        (cutLeadingQuad j hj θ γ s h) rfl))
    (v : SubLayer (indMackeyFilt Q (cutLabels j hj Λ) θ γ Rx nC 0)
      (indMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx nC 0))
    (hv : indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0 v =
      Ξc (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2
        ((y : mackeyTopOneSpan (Q := Sc) (cutLeadingQuad j hj θ γ s h).1 Yc) :
          MackeyLeftInd Sc Yc (cutLeadingQuad j hj θ γ s h).1)) :
    cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0
        (cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0 v) =
      (cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr y : SubLayer _ _) := by
  have ht := LinearEquiv.apply_symm_apply (cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr))
    (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y))
  have hval : (cutLoadingIndLayerEquiv (Λ := cutLabels j hj Λ) (N := Rx) hQ
      (cutLoading j hj θ γ s) (cutLoading_mem_cutOrderedLoadings hsr) nC 0
      ⟨(((cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr)).symm
      (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y))) : SubLayer _ _),
        map_range_le_range_of_comm _ _
          (cutStandardLayerMap_act (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj)
            (θ := θ) (γ := γ) X w) 0 hQ _) ((cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr)).symm
      (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y))).2⟩ :
      IndMackeyLayer Sc αC _ Yc nC 0) =
      Ξc (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2
        ((y : mackeyTopOneSpan (Q := Sc) (cutLeadingQuad j hj θ γ s h).1 Yc) :
          MackeyLeftInd Sc Yc (cutLeadingQuad j hj θ γ s h).1) :=
    congrArg Subtype.val ht
  have hz := cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv (Λ := cutLabels j hj Λ) (N := Rx)
    hQ (cutLoading j hj θ γ s) (cutLoading_mem_cutOrderedLoadings hsr) nC 0 _ v
    (hv.trans hval.symm)
  have hcast := cutLayerMapCornerCast_coe (Λ := cutLabels j hj Λ) (N := Rx) hQ hC
    (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w)
    (cutLoading j hj θ γ s) 0 ((cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr)).symm
      (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y)))
  exact (congrArg (cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0) hz).trans hcast.symm

end Cut

end CupCap

end Categorification.Stendhal
