/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyInnerPieces

/-!
# The corner of a window-induced piece of prefix loading `P`

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: on a window-induced
piece of an inner Mackey layer whose prefix loading is the fixed one, the algebra acts through the
window algebra on the window induction. So a property holds for the corner of the piece as soon
as it holds for every surjective image of the window induction, linear along `ρ` and with the
kernel of the window loadings applied after the idempotent
(`layerPieceCornerSatisfies_windowPiece`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

/- See `CupCapHeadLayerMackeyInnerPieces`. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "CupCap"

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA IsRightOrthogonal
open scoped TensorProduct

variable {I k : Type} [DecidableEq I] [Field k] {a b : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + b) → I →₀ ℕ) (θ β : Multiset I)
  (N : Type) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd b)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight b β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "N₀" => CutInput Q Λ θ β N

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν') (hQ : KLRSymm Q)
  {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W)

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)
set_option hygiene false in
local notation "Y" => SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀)
  (cutMackeyFiltLower Q Λ θ β N ν.card c₀)
set_option hygiene false in
local notation "f" => cutInputOrderedOuterMap Q Λ θ β N q t h

variable {R : Type} [Ring R] (ψ : R →ₙ+* Module.End k Y) (B : R → TensorKLR S p W)
  (hB : ∀ g v, ψ g (f v) = f (castAlg S h₁.symm (concat S p W (B g)) • v)) (c : ℕ)

set_option hygiene false in
local notation "hG" => innerStep_mem Q Λ θ β N q t h h₁ ψ B hB c
set_option hygiene false in
local notation "hF" => innerLower_mem Q Λ θ β N q t h h₁ ψ B hB c
set_option hygiene false in
local notation "ψc" => subLayerHom ψ hG hF
set_option hygiene false in
local notation "A₂" => cutInputOrderedNestedAct Q Λ θ β N q t h hQ h₁ c
set_option hygiene false in
local notation "π" => cutInputOrderedNestedMap Q Λ θ β N q t h p.card c
set_option hygiene false in
local notation "IX" => Σ r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c},
    Shuffle (Seq.card_add' r.val.α r.val.β) × Seq (r.val.α + r.val.β)

variable (P : Seq p) (D : R → KLRAlgebra k S W) (hBD : ∀ g, B g = e P ⊗ₜ D g)

set_option hygiene false in
local notation "JX" => fun x : IX => Ind S x.1.val.γ x.1.val.δ
  ↥(MackeyWindowFixedCoef (Q := S) x.1.val F x.2.2 x.2.1)

set_option hygiene false in
local notation "uX" => fun x : IX => cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1

set_option hygiene false in
local notation "PX[" x "]" =>
  (LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1)).map π

variable (e₀ : R) (he : e₀ * e₀ = e₀) (hcomm : ∀ g, ψ e₀ * ψ g = ψ g * ψ e₀)
  (hone : ψ 1 * ψ e₀ = ψ e₀)
  {Rb : Type} [Ring Rb] (ρ : R →+* Rb) (hρ : Function.Surjective ρ)
  (hV : ∀ a, ρ a = 0 → ∀ x : EndCornerPart ψ (ψ e₀) hcomm hone, a • x = 0)
  {Orth : ∀ (G : Type) [AddCommGroup G] [Module Rb G], Prop} (hOrth : ExtensionClosed Rb Orth)

include hQ hBD in
/-- **The corner of a window-induced piece of prefix loading `P`.** It has a property `Orth` when
every surjective image of the window induction has it that is linear along `ρ` for the action of
`D` and has the kernel of the window loadings applied after `D(e₀)`. -/
theorem layerPieceCornerSatisfies_windowPiece (x : IX)
    (hx : seqCast x.1.val.h₁.symm P = x.2.2)
    (hcrit : ∀ (P' : Type) [AddCommGroup P'] [Module Rb P'] (φ : JX x →+ P'),
      Function.Surjective φ →
      (∀ g v, φ ((castAlg S x.1.val.h₂).symm (D g) • v) = ρ g • φ v) →
      (∀ v, φ v = 0 ↔ eSum S (cutInputOrderedWindowLoadings θ β q t h h₁ x.1 x.2.2) •
        ((castAlg S x.1.val.h₂).symm (D e₀) • v) = 0) →
      Orth P') :
    LayerPieceCornerSatisfies ψ e₀ he hcomm hone ρ hρ hV (Orth := Orth) hG hF PX[x]
      (windowPiece_mem Q Λ θ β N q t h hQ h₁ ψ B hB c P D hBD x) := by
  have hr : LinearMap.range (π ∘ₗ uX x) = PX[x] := LinearMap.range_comp _ _
  have hu : ∀ g v, ψc g ((π ∘ₗ uX x) v) = (π ∘ₗ uX x) ((castAlg S x.1.val.h₂).symm (D g) • v) :=
    fun g v => (windowPiece_ite Q Λ θ β N q t h hQ h₁ ψ B hB c P D hBD x g v).trans
      (ite_eq_left_iff.2 fun hn => (hn hx).elim)
  have hB' : ∀ g : R, ∀ y ∈ LinearMap.range (π ∘ₗ uX x), ψc g y ∈ LinearMap.range (π ∘ₗ uX x) := by
    rintro g _ ⟨v, rfl⟩
    exact (congrArg (· ∈ LinearMap.range (π ∘ₗ uX x)) (hu g v)).mpr (LinearMap.mem_range_self _ _)
  refine layerPieceCornerSatisfies_congr ψ e₀ he hcomm hone ρ hρ hV hG hF hr hB' _
    (layerPieceCornerSatisfies_range ψ e₀ he hcomm hone ρ hρ hV hG hF (π ∘ₗ uX x) hB'
      (fun g v => (castAlg S x.1.val.h₂).symm (D g) • v) hu
      fun P' _ _ φ hs hφ hk => hcrit P' φ hs hφ fun v => (hk v).trans ?_)
  exact cutInputOrderedWindow_eq_zero_iff Q Λ θ β N q t h h₁ x.1 x.2.2 x.2.1 hQ _

end Categorification.Stendhal.CupCap
