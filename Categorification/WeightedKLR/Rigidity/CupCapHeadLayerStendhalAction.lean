/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutCapHomSplit
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowTop
import Categorification.WeightedKLR.Rigidity.CupCapWindowCoefRightOrthogonal
import Categorification.Algebra.CornerInducedBaseChange
import Categorification.Algebra.CornerFiltrationExt

/-!
# The window acts on the head-strand layers through `T̃^{μ μ*}`

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half (Claim B, first step). The
KLR algebra `W` of the strands at the maximum acts on `e'_s S_+(X)` through the window map
`ι_s` (`windowEndAt`). This action factors through Webster's algebra `T̃^{μ μ*}`, the quotient
`stendhalOfKLR : W → T̃^{μ μ*}`:

* `ι_s(e(w)) = 0` when the red strands `μ, μ*` of `w` are out of order: the inserted loading
  has the red strands `j, j + 1` of `λ⁺` out of order (`windowHomAt_e_of_not`);
* `ι_s` kills the dot on a red strand (`windowHomAt_redDotSum`): it becomes a dot on a red strand
  of `λ⁺`, which vanishes in `T^{λ⁺}`.

So the kernel of `stendhalOfKLR` kills `e'_s S_+(X)` (`windowEndAt_ker_smul`) and every layer of
its head-strand filtration (`ker_smul_layer`). The corner and its filtration descend together to
`T̃^{μ μ*}` (`headFiltStendhal`), and the resulting layers agree with those obtained by descending
each affine layer (`headLayerStendhalEquiv`). Each layer is a `T̃^{μ μ*}`-module on which `W`
acts through `stendhalOfKLR`. Each layer through the last nonzero step is the window
corner of its outer Mackey layer (`headLayerCutMackeyCornerEquiv`). The route hypothesis `HeadLayersRightOrthogonal` at
`L = WindowCoef L'` follows from right orthogonality
of the layers over `T̃^{μ μ*}` (`headLayersRightOrthogonal_of_stendhal`). This is the
statement in which the (IC) of Claim B (`isRightOrthogonal_inducedEndCorner`) enters.

Webster's proof does not spell this out. No new hypothesis.

## Main definitions

* `Stendhal.CupCap.windowCornerStendhalModule`, `Stendhal.CupCap.headFiltStendhal`,
  `Stendhal.CupCap.headLayer`, `Stendhal.CupCap.headLayerStendhalModule`,
  `Stendhal.CupCap.headLayerStendhalEquiv`,
  `Stendhal.CupCap.HeadLayerMackeyCorner`, `Stendhal.CupCap.headLayerCutMackeyCornerEquiv`.

## Main results

* `Categorification.EndCornerPart.smul_eq_zero_of_map_eq_zero`.
* `Stendhal.CupCap.tensorOfKLR_x_mul_e_of_isRight`, `Stendhal.CupCap.windowHomAt_e_of_not`,
  `Stendhal.CupCap.windowHomAt_x_mul_e_of_red`, `Stendhal.CupCap.windowHomAt_redDotSum`,
  `Stendhal.CupCap.windowEndAt_ker_smul`, `Stendhal.CupCap.headLayerStendhalModule_smul`,
  `Stendhal.CupCap.headLayersRightOrthogonal_of_stendhal`,
  `Stendhal.CupCap.plusWindowCorner_ext_bijective`.
-/

universe u

noncomputable section

namespace Categorification

section Generic

variable {R : Type u} [Ring R]

/-- An element of `R` acting by zero through `ψ` kills the corner `ε V`. -/
theorem EndCornerPart.smul_eq_zero_of_map_eq_zero {k : Type*} [CommRing k] {V : Type u}
    [AddCommGroup V] [Module k V] {ψ : R →ₙ+* Module.End k V} {ε : Module.End k V}
    {hcomm : ∀ g, ε * ψ g = ψ g * ε} {hone : ψ 1 * ε = ε} {g : R} (hg : ψ g = 0)
    (x : EndCornerPart ψ ε hcomm hone) : g • x = 0 :=
  EndCornerPart.ext (by rw [EndCornerPart.val_smul, hg]; rfl)

end Generic

end Categorification

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Rc" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Tc" => StendhalAlgebra k Q Λc ν₀

/-! ### The window kills the kernel of `W → T̃^{μ μ*}` -/

/-- **`ι_s` kills the idempotents of the window with the red strands out of order.** -/
theorem windowHomAt_e_of_not (s : Seq (stendhalWeight ℓ (θ + γ))) {w : Seq (stendhalWeight 2 ν₀)}
    (hw : ¬ IsRedOrdered w) :
    windowHomAt j hj Q Λ Λc θ γ ν₀ s (KLRAlgebra.e w) = 0 := by
  rw [windowHomAt_apply, insertMap_e]
  exact tensorOfKLR_e_of_not_isRedOrdered (not_isRedOrdered_insertSeq s _ hw)

/-- A dot on a red strand vanishes in the tensor product algebra. -/
theorem tensorOfKLR_x_mul_e_of_isRight {ℓ' : ℕ} {Λ' : Fin ℓ' → I →₀ ℕ} {ν' : Multiset I}
    (a : Fin (Multiset.card (stendhalWeight ℓ' ν'))) (t : Seq (stendhalWeight ℓ' ν'))
    (h : (t.lbl a).isRight) :
    tensorOfKLR Q Λ' ν' (KLRAlgebra.x a * KLRAlgebra.e t) = 0 := by
  change TensorProductAlgebra.mk Q Λ' ν' (orderProjection Q Λ' ν'
    (StendhalAlgebraAllOrders.ofKLR k Q Λ' ν' (KLRAlgebra.x a * KLRAlgebra.e t))) = 0
  rw [map_mul]
  change TensorProductAlgebra.mk Q Λ' ν' (orderProjection Q Λ' ν'
    (StendhalAlgebraAllOrders.x a * StendhalAlgebraAllOrders.e t)) = 0
  rw [StendhalAlgebraAllOrders.x_mul_e_of_red a t h, map_zero, map_zero]

/-- The image of a red dot of the window under `ι_s`. -/
theorem windowHomAt_x_mul_e_of_red (s : Seq (stendhalWeight ℓ (θ + γ)))
    (w : Seq (stendhalWeight 2 ν₀)) (b : Fin (Multiset.card (stendhalWeight 2 ν₀)))
    (hb : (w.lbl b).isRight) :
    windowHomAt j hj Q Λ Λc θ γ ν₀ s (KLRAlgebra.x b * KLRAlgebra.e w) = 0 := by
  rw [windowHomAt_apply, insertMap_mul, insertMap_x, insertMap_e, mul_assoc,
    eSum_mul_e_insertSeq]
  refine tensorOfKLR_x_mul_e_of_isRight _ _ ?_
  have h := insertSeq_lbl_new (j := j) (hj := hj) (ν₀ := ν₀) s (midPos j s) (midPos_le j s)
    (Seq.map (cupColour j hj) w) (Fin.cast (by simp) b)
  have hpos : (⟨midPos j s + b.val, add_lt_M (midPos_le j s) b⟩ :
      Fin (Multiset.card (stendhalWeight (ℓ + 2) ((θ + γ) + ν₀)))) =
      Fin.cast (card_plus j hj (θ + γ) ν₀).symm
        (insertPos _ _ (midPos j s) (midPos_le j s) (.inr (Fin.cast (by simp) b))) := by
    ext; simp
  rw [hpos, h]
  have : (Seq.map (cupColour j hj) w).lbl (Fin.cast (by simp) b) = cupColour j hj (w.lbl b) := by
    simp [Seq.lbl, Seq.map]
  rw [this]
  rcases hwb : w.lbl b with c | r
  · rw [hwb] at hb; exact absurd hb (by simp)
  · rfl

/-- **`ι_s` kills the dot on a red strand of the window.** -/
theorem windowHomAt_redDotSum (s : Seq (stendhalWeight ℓ (θ + γ))) (r : Fin 2) :
    windowHomAt j hj Q Λ Λc θ γ ν₀ s (redDotSum Q Λc ν₀ r) = 0 := by
  rw [redDotSum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [redDots, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · exact windowHomAt_x_mul_e_of_red s w b (by rw [h]; rfl)
  · rw [zero_mul, map_zero]

variable (X : Type) [AddCommGroup X] [Module k X] [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Epart" s => EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s)
  (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s (redOrderedKLR k Q Λc ν₀))
  (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)

/-- **The kernel of `W → T̃^{μ μ*}` kills `e'_s S_+(X)`.** -/
theorem windowEndAt_ker_smul (s : Seq (stendhalWeight ℓ (θ + γ))) (a : Rc)
    (ha : stendhalOfKLR Q Λc ν₀ a = 0) (x : Epart s) : a • x = 0 := by
  refine smul_eq_zero_of_stendhalOfKLR_eq_zero (Q := Q) (Λ := Λc) (ν := ν₀) (M := Epart s)
    (fun w hw y => EndCornerPart.smul_eq_zero_of_map_eq_zero
      (ψ := windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s) ?_ y)
    (fun r y => EndCornerPart.smul_eq_zero_of_map_eq_zero
      (ψ := windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s) ?_ y) a ha x
  · rw [windowEndAt_eq (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ)
        (ν₀ := ν₀) X hQ s,
      windowHomAt_e_of_not (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ)
        (γ := γ) (ν₀ := ν₀) s hw, map_zero]
  · rw [windowEndAt_eq (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ)
        (ν₀ := ν₀) X hQ s,
      windowHomAt_redDotSum (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ)
        (γ := γ) (ν₀ := ν₀) s r, map_zero]

set_option hygiene false in
local notation "π" => (stendhalOfKLR Q Λc ν₀).toRingHom
set_option hygiene false in
local notation "hπ" => stendhalOfKLR_surjective Q Λc ν₀
set_option hygiene false in
local notation "hE" s:max => windowEndAt_ker_smul (j := j) (hj := hj) (Q := Q) (Λ := Λ)
  (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

local notation "N" => Multiset.card (stendhalWeight 2 ν₀)

set_option hygiene false in
local notation "WE" s => windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s

set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ

variable (j hj Q Λ Λc θ γ ν₀) in
/-- The window corner of the outer Mackey layer `N - m`. -/
def HeadLayerMackeyCorner (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) : Type :=
  LayerCorner (WE s)
    (G := cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp (midPos j s + N) (N - m))
    (F := cutMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (midPos j s + N) (N - m))
    (fun g _ hv => plusMackeyFilt_insertMap j hj Q Λ Λc θ γ ν₀ hQ X s g hv)
    (fun g v hv => windowEndAt_mem_lower X hQ s (N - m) g v hv)
    (redOrderedKLR k Q Λc ν₀) (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)

instance (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) :
    AddCommGroup (HeadLayerMackeyCorner j hj Q Λ Λc θ γ ν₀ X hQ s m) :=
  instAddCommGroupLayerCorner _ _ _ _ _ _

instance (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) :
    Module Rc (HeadLayerMackeyCorner j hj Q Λ Λc θ γ ν₀ X hQ s m) :=
  instModuleLayerCorner _ _ _ _ _ _

set_option hygiene false in
local notation "F" s:max m:max => endCornerSub _ _ (windowEndAt_comm X hQ s)
  (windowEndAt_one_mul X hQ s) (plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s m)
  (plusHeadFilt_action X hQ s m)

/-- The window corner `e'_s S_+(X)` as a module over Webster's Stendhal algebra.
Webster v3, §7.3, proof of Lemma 7.19, trace half, Claim B. -/
abbrev windowCornerStendhalModule (s : Seq (stendhalWeight ℓ (θ + γ))) : Module Tc (Epart s) :=
  moduleOfKerKilled π hπ (Epart s) (hE s)

set_option hygiene false in
local notation "ESt" s:max => windowCornerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ)
  (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

theorem windowCornerStendhalModule_smul (s : Seq (stendhalWeight ℓ (θ + γ))) (a : Rc) (x : Epart s) :
    (ESt s).toSMul.smul (π a) x = a • x :=
  moduleOfKerKilled_smul π hπ (Epart s) (hE s) a x

/-- The finite head-strand filtration as submodules over the Stendhal algebra.
Webster v3, §7.3, proof of Lemma 7.19, trace half, Claim B. -/
def headFiltStendhal (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) :
    letI := ESt s
    Submodule Tc (Epart s) :=
  submoduleOfKerKilled π hπ (hE s) (F s m)

set_option hygiene false in
local notation:max "FSt[" s "]" => headFiltStendhal (j := j) (hj := hj) (Q := Q) (Λ := Λ)
  (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

theorem mem_headFiltStendhal (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) (x : Epart s) :
    letI := ESt s
    x ∈ FSt[s] m ↔ x ∈ F s m := Iff.rfl

theorem headFiltStendhal_antitone (s : Seq (stendhalWeight ℓ (θ + γ))) :
    letI := ESt s
    Antitone (FSt[s]) :=
  antitone_nat_of_succ_le fun m _ hx =>
    plusHeadFilt_anti (j := j) (hj := hj) (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀)
      X hQ s m hx

theorem headFiltStendhal_last (s : Seq (stendhalWeight ℓ (θ + γ))) :
    letI := ESt s
    FSt[s] (Multiset.card (stendhalWeight 2 ν₀) + 1) = ⊥ := by
  let _ := ESt s
  refine le_antisymm (fun x hx => ?_) bot_le
  have hx' : x.val ∈ plusHeadFilt j hj Q Λ Λc θ γ ν₀ X hQ s
      (Multiset.card (stendhalWeight 2 ν₀) + 1) := hx
  rw [plusHeadFilt_last (j := j) (hj := hj) (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀)
    X hQ s] at hx'
  exact (Submodule.mem_bot Tc).2 (EndCornerPart.ext ((Submodule.mem_bot k).1 hx'))

variable (j hj Q Λ Λc θ γ ν₀) in
/-- **The `m`-th layer of the head-strand filtration of `e'_s S_+(X)`**, `F_m / F_{m+1}` with the
indexing of `plusHeadFilt`. -/
abbrev headLayer (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) :
    Submodule Rc ((Epart s) ⧸ F s (m + 1)) :=
  (F s m).map (F s (m + 1)).mkQ

/-- A head-strand layer is the window corner of the corresponding outer
Mackey layer, with the window algebra acting on both sides. -/
def headLayerCutMackeyCornerEquiv (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) (hm : m ≤ N) :
    headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m ≃ₗ[Rc]
      HeadLayerMackeyCorner j hj Q Λ Λc θ γ ν₀ X hQ s m :=
  (endCornerLayerEquiv (WE s) (plusHeadFilt_action X hQ s m)
    (plusHeadFilt_action X hQ s (m + 1)) (redOrderedKLR k Q Λc ν₀)
    redOrderedKLR_mul_self (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)).trans
    (LayerCorner.congr (WE s) _ _ _ _ _ _ _
      (by simp only [plusHeadFilt, show N + 1 - m = (N - m) + 1 by omega,
          cutMackeyFiltLower_succ])
      (by simp only [plusHeadFilt, show N + 1 - (m + 1) = N - m by omega]))

/-- **The `m`-th head-strand layer of `e'_s S_+(X)` as a `T̃^{μ μ*}`-module**, through which
the window acts (`headLayerStendhalModule_smul`). -/
abbrev headLayerStendhalModule (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) :
    Module Tc (headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m) :=
  moduleOfKerKilled (stendhalOfKLR Q Λc ν₀).toRingHom (stendhalOfKLR_surjective Q Λc ν₀) _
    (ker_smul_layer (stendhalOfKLR Q Λc ν₀).toRingHom _ _
      (windowEndAt_ker_smul (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ)
        (γ := γ) (ν₀ := ν₀) X hQ s))

theorem headLayerStendhalModule_smul (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) (a : Rc)
    (y : headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m) :
    (headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m).toSMul.smul (stendhalOfKLR Q Λc ν₀ a) y = a • y :=
  moduleOfKerKilled_smul (stendhalOfKLR Q Λc ν₀).toRingHom (stendhalOfKLR_surjective Q Λc ν₀) _
    _ a y

/-- The layer of the filtration over `T̃^{μ μ*}` agrees with the descended affine layer.
Webster v3, §7.3, proof of Lemma 7.19, trace half, Claim B. -/
def headLayerStendhalEquiv (s : Seq (stendhalWeight ℓ (θ + γ))) (m : ℕ) :
    letI := ESt s
    letI := headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m
    (FSt[s] m).map (FSt[s] (m + 1)).mkQ ≃ₗ[Tc] headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m :=
  layerOfKerKilledEquiv π hπ (hE s) (F s m) (F s (m + 1))

variable {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc ν₀) L']

/-- **`HeadLayersRightOrthogonal` from right orthogonality over `T̃^{μ μ*}`** (Webster v3, proof
of Lemma 7.19, trace half): if every layer from the first on, as a `T̃^{μ μ*}`-module
(`headLayerStendhalModule`), is right orthogonal to the cap coefficients `WindowCoef L'` over
`T̃^{μ μ*}`, then the route hypothesis of `plusWindowCorner_devissage` holds at `s`. -/
theorem headLayersRightOrthogonal_of_stendhal (s : Seq (stendhalWeight ℓ (θ + γ)))
    (h : ∀ m, 1 ≤ m → letI := (headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ)
        (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m)
      IsRightOrthogonal Tc (WindowCoef Q Λc ν₀ L') (headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m)) :
    HeadLayersRightOrthogonal (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s (WindowCoef Q Λc ν₀ L') := by
  intro m hm
  let _ := headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m
  exact isRightOrthogonal_windowCoef_of_stendhal
    (fun a y => headLayerStendhalModule_smul (j := j) (hj := hj) (Q := Q) (Λ := Λ)
      (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m a y) (h m hm)

set_option hygiene false in
local notation "HL" s:max m:max => headLayer j hj Q Λ Λc θ γ ν₀ X hQ s m
set_option hygiene false in
local notation "HLSt" s:max m:max =>
  headLayerStendhalModule (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
    (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m

open CategoryTheory CategoryTheory.Abelian in
/-- Webster v3, §7.3, proof of Lemma 7.19, trace half, Claim B. The projection to the
leading quotient induces a bijection on Ext over the Stendhal algebra. The route hypothesis
`hlay` is vanishing in degrees `n` and `n + 1` on each lower head layer with its descended
Stendhal action. -/
theorem plusWindowCorner_ext_bijective [HasExt.{0} (ModuleCat.{0} Tc)]
    (s : Seq (stendhalWeight ℓ (θ + γ))) (n : ℕ)
    (hlay : ∀ m, 1 ≤ m → m < Multiset.card (stendhalWeight 2 ν₀) + 1 →
      letI := HLSt s m
      Subsingleton (Ext (ModuleCat.of Tc (WindowCoef Q Λc ν₀ L')) (ModuleCat.of Tc (HL s m)) n) ∧
      Subsingleton (Ext (ModuleCat.of Tc (WindowCoef Q Λc ν₀ L')) (ModuleCat.of Tc (HL s m)) (n + 1))) :
    letI := ESt s
    Function.Bijective ((Ext.mk₀ (ModuleCat.ofHom (FSt[s] 1).mkQ)).postcomp
      (ModuleCat.of Tc (WindowCoef Q Λc ν₀ L')) (add_zero n)) := by
  let _ := ESt s
  refine bijective_ext_mkQ_of_layers (L := WindowCoef Q Λc ν₀ L') (FSt[s])
    (fun m => headFiltStendhal_antitone (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s (Nat.le_succ m))
    (Multiset.card (stendhalWeight 2 ν₀) + 1)
    (headFiltStendhal_last (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s) n ?_
  intro m hm hm'
  let _ := HLSt s m
  let e := (headLayerStendhalEquiv (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
    (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s m).toModuleIso
  let A := ModuleCat.of Tc (WindowCoef Q Λc ν₀ L')
  have transfer (d : ℕ) (h : Subsingleton (Ext A (ModuleCat.of Tc (HL s m)) d)) :
      Subsingleton (Ext A (ModuleCat.of Tc ((FSt[s] m).map (FSt[s] (m + 1)).mkQ)) d) := by
    let eExt : Ext A (ModuleCat.of Tc ((FSt[s] m).map (FSt[s] (m + 1)).mkQ)) d ≃
        Ext A (ModuleCat.of Tc (HL s m)) d :=
      Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso ((extFunctorObj A d).map e.hom))
    exact eExt.subsingleton_congr.mpr h
  exact ⟨transfer n (hlay m hm hm').1, transfer (n + 1) (hlay m hm hm').2⟩

end Categorification.Stendhal.CupCap
