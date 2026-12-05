/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyGoodPieces
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerWindowRelabel
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyWeights
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyWindowWords

/-!
# The corner of an inner Mackey layer of a lower head-strand layer

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: let the affine KLR
algebra of the window act on the image of a suffix-fixed term through `e(P) ⊗ ρ(g)`, with `ρ`
the window element (`windowElement`). On a lower head-strand layer, fewer strands of the second
block than the window has reach the window, so each window-induced piece of an inner Mackey layer
is induced from a nonempty black block and the rest of the window
(`headLayerMackey_windowWeights`). So all Ext groups from the cap coefficients to the corner of
every such piece of prefix loading `P` vanish (`allExtVanish_of_windowInd_relabel_loadings`),
and hence so do those to the corner of the inner layer (`layerCornerSatisfies_innerLayer_window`)
and to that of the image of the suffix-fixed term (`kerKilled_endCornerSub_range_window`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

/- See `CupCapHeadLayerMackeyInnerPieces`. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "CupCap"

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ j : ℕ} {hj : j ≤ ℓ}
  (Q : I → I → MvPolynomial (Fin 2) k) {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  (θ β : Multiset I) {ν₀ : Multiset I} (N : Type) [AddCommGroup N] [Module k N]
  [Module (cutFactorAlgebra Q (plusBlockLabels Λ Λc j hj) θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q (plusBlockLabels Λ Λc j hj) θ β) N]

set_option hygiene false in
local notation "Lp" => plusBlockLabels Λ Λc j hj
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "C" => I ⊕ Fin (j + (2 + (ℓ - j)))
set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) β)
set_option hygiene false in
local notation "N₀" => CutInput Q (plusBlockLabels Λ Λc j hj) θ β N
set_option hygiene false in
local notation "WW" => (stendhalWeight 2 ν₀).map (windowColour j hj)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "eR" => redOrderedKLR k Q Λc ν₀

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

variable {ν ν' : Multiset C} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν') (hQ : KLRSymm Q)
  {p : Multiset C} (h₁ : q.val.α + q.val.β = p + WW)

set_option hygiene false in
local notation "Y" => SubLayer (cutMackeyFilt Q Lp θ β N ν.card c₀)
  (cutMackeyFiltLower Q Lp θ β N ν.card c₀)
set_option hygiene false in
local notation "f" => cutInputOrderedOuterMap Q Lp θ β N q t h

variable (ψ : Rw →ₙ+* Module.End k Y) (B : Rw → TensorKLR Sp p WW)
  (hB : ∀ g v, ψ g (f v) = f (castAlg Sp h₁.symm (concat Sp p WW (B g)) • v)) (c : ℕ)

set_option hygiene false in
local notation "hG" => innerStep_mem Q Lp θ β N q t h h₁ ψ B hB c
set_option hygiene false in
local notation "hF" => innerLower_mem Q Lp θ β N q t h h₁ ψ B hB c

variable (P : Seq p) (hBD : ∀ g, B g = e P ⊗ₜ windowElement j hj Q Λ Λc ν₀ g)
  (hcomm : ∀ g, ψ eR * ψ g = ψ g * ψ eR) (hone : ψ 1 * ψ eR = ψ eR)
  (hV : ∀ a, (stendhalOfKLR Q Λc ν₀).toRingHom a = 0 →
    ∀ x : EndCornerPart ψ (ψ eR) hcomm hone, a • x = 0)
  {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc ν₀) L']

include hQ hBD in
/-- **All Ext groups from the cap coefficients to the corner of an inner Mackey layer of a lower
head-strand layer vanish** (Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half). -/
theorem layerCornerSatisfies_innerLayer_window
    (hc : c₀ < Multiset.card (stendhalWeight 2 ν₀))
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    LayerCornerSatisfies ψ eR redOrderedKLR_mul_self hcomm hone
      (stendhalOfKLR Q Λc ν₀).toRingHom (stendhalOfKLR_surjective Q Λc ν₀) hV
      (Orth := AllExtVanish (StendhalAlgebra k Q Λc ν₀) (WindowCoef Q Λc ν₀ L')) hG hF :=
  layerCornerSatisfies_innerLayer Q Lp θ β N q t h hQ h₁ ψ B hB c P
    (windowElement j hj Q Λ Λc ν₀) hBD eR redOrderedKLR_mul_self hcomm hone _
    (stendhalOfKLR_surjective Q Λc ν₀) hV (AllExtVanish.extensionClosed _ _) fun x hx =>
      layerPieceCornerSatisfies_windowPiece Q Lp θ β N q t h hQ h₁ ψ B hB c P
        (windowElement j hj Q Λ Λc ν₀) hBD eR redOrderedKLR_mul_self hcomm hone _
        (stendhalOfKLR_surjective Q Λc ν₀) hV x hx fun _ _ _ φ hs hφ hk => by
          obtain ⟨b, η, hb, hν, hγ, hδ⟩ := headLayerMackey_windowWeights q.val x.1.val
            (by rw [q.property]; exact hc)
          exact allExtVanish_of_windowInd_relabel_loadings b η ν₀ hγ.symm hδ.symm
            x.1.val.h₂ _ hQ φ hs hφ _
            (cutInputOrderedWindowLoadings_eq_redOrdered θ β q t h h₁ x.1 x.2.2) hk hb hν hL'

include hQ hBD hV in
/-- **All Ext groups from the cap coefficients to the window corner of the image of a
suffix-fixed term of a lower head-strand layer vanish** (Webster, arXiv:1309.3796v3, §7.3, proof
of Lemma 7.19, trace half): they vanish on its inner Mackey layers
(`layerCornerSatisfies_innerLayer_window`). -/
theorem kerKilled_endCornerSub_range_window
    (hc : c₀ < Multiset.card (stendhalWeight 2 ν₀))
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    letI := moduleOfKerKilled (stendhalOfKLR Q Λc ν₀).toRingHom (stendhalOfKLR_surjective Q Λc ν₀)
      (endCornerSub ψ (ψ eR) hcomm hone (LinearMap.range f)
        (range_mem_of_topParabolic Q Lp θ β N q t h h₁ ψ B hB))
      (IsRightOrthogonal.ker_smul_submodule _ hV)
    AllExtVanish (StendhalAlgebra k Q Λc ν₀) (WindowCoef Q Λc ν₀ L')
      (endCornerSub ψ (ψ eR) hcomm hone (LinearMap.range f)
        (range_mem_of_topParabolic Q Lp θ β N q t h h₁ ψ B hB)) :=
  kerKilled_endCornerSub_range_of_innerLayers Q Lp θ β N q t h h₁ ψ B hB eR
    redOrderedKLR_mul_self hcomm hone _ (stendhalOfKLR_surjective Q Λc ν₀) hV
    (AllExtVanish.extensionClosed _ _) fun c _ =>
      layerCornerSatisfies_innerLayer_window Q θ β N q t h hQ h₁ ψ B hB c P hBD hcomm hone hV
        hc hL'

end Categorification.Stendhal.CupCap
