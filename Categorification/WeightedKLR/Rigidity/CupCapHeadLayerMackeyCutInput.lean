/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.IdempotentQuotientLayer
import Categorification.WeightedKLR.RedStrands.PartialStandardizationAction
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeySpectator

/-!
# Fixed prefix and suffix in the affine layers of the cut input

For the trace half of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, fix the suffix
in an outer Mackey term of the affine model of partial standardization. Its prefix/window
block is ordinary induction of the suffix-fixed spectator coefficients. Khovanov–Lauda I,
arXiv:0803.4121v2, §2.6, Proposition 2.18 now gives the second Mackey filtration.
In each inner datum and prefix shuffle the fixed prefix term embeds as window induction.
The window algebra acts through the second block of the inner Mackey action. The bottom
action here is the affine restriction `CutInput` along `cutInputMap`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

private def subLayerOfEmbedding {k V T : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
    (f : V →ₗ[k] T) (hf : Function.Injective f) (G U : Submodule k V) :
    SubLayer G U ≃ₗ[k] SubLayer (G.map f) (U.map f) := by
  let e := G.equivMapOfInjective f hf
  refine Submodule.Quotient.equiv (U.comap G.subtype) _ e ?_
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.val, hy, rfl⟩
  · rintro ⟨z, hz, hx⟩
    obtain ⟨w, hw, he⟩ := x.property
    have hwz : w = z := hf (he.trans hx.symm)
    exact ⟨⟨w, hw⟩, hwz ▸ hz, Subtype.ext he⟩

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {a b : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + b) → I →₀ ℕ) (θ β : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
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

variable {ν ν' p W : Multiset (I ⊕ Fin (a + b))} {c₀ c : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : q.val.α + q.val.β = p + W) (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
  (s : Seq (r.val.α + r.val.β)) (u : Shuffle (Seq.card_add' r.val.α r.val.β))

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)
set_option hygiene false in
local notation "C" => ↥(MackeyWindowFixedCoef (Q := S) r.val F s u)
set_option hygiene false in
local notation "J" => Ind S r.val.γ r.val.δ C
set_option hygiene false in
local notation "L" => IndMackeyLayer S q.val.α q.val.β F (Multiset.card p) c

/-- The window-induced fixed prefix summand in the inner affine layer of the fixed
suffix of the outer `CutInput` Mackey term. -/
def cutInputWindowLayerMap : J →ₗ[k] L :=
  indMackeyLeftMap (Q := S) h F r.val r.property ∘ₗ mackeyWindowShuffleMap (Q := S) r.val F u ∘ₗ
    ((BalancedTensor.mapRight (MackeyWindowFixedCoef (Q := S) r.val F s u).subtype).restrictScalars k)

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
private theorem cutInnerShuffle_injective (hQ : KLRSymm Q) :
    Function.Injective (mackeyWindowShuffleMap (Q := S) r.val F u) := by
  intro x y he
  simpa [mackeyWindowShuffleCoord_map] using
    congrArg (mackeyWindowShuffleCoord (Q := S) r.val F (cutStendhalQ_symm Q Λ hQ) u) he

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
private theorem cutInnerMackey_injective (hQ : KLRSymm Q) :
    Function.Injective (indMackeyLeftMap (Q := S) h F r.val r.property) :=
  @indMackeyLeftMap_injective_of_klrSymm _ _ _ _ S p W q.val.α q.val.β h F _ _ _ _
    (cutStendhalQ_symm Q Λ hQ) c r

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
/-- The window induction embeds in its affine layer for the actual input to partial
standardization (KL I, Proposition 2.18, in Webster v3, proof of Lemma 7.19). -/
theorem cutInputWindowLayerMap_injective (hQ : KLRSymm Q) :
    Function.Injective (cutInputWindowLayerMap Q Λ θ β N q t h r s u) :=
  (cutInnerMackey_injective Q Λ θ β N q t h r hQ).comp
    ((cutInnerShuffle_injective Q Λ θ β N q t r u hQ).comp
      (mackeyWindowFixedCoef_ind_injective (Q := S) r.val F s u))

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
/-- The inner layer acts on the image by its affine window block. -/
theorem cutInputWindowLayerMap_smul (d : KLRAlgebra k S (r.val.γ + r.val.δ)) (v : J) :
    cutInputWindowLayerMap Q Λ θ β N q t h r s u (d • v) =
      indTopAct h F c
        ((1 : KLRAlgebra k S p) ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W)
        (cutInputWindowLayerMap Q Λ θ β N q t h r s u v) := by
  simp only [cutInputWindowLayerMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    map_smul, mackeyWindowShuffleMap_smul, indMackeyLeftMap_smul]

variable (h₀ : α + δ = ν + ν')

/-- The suffix-fixed first induction is included in the original outer affine cut layer. -/
def cutInputOuterLayerInclusion :
    Ind S q.val.α q.val.β F →ₗ[k] IndMackeyLayer S α δ N₀ (Multiset.card ν) c₀ :=
  indMackeyLeftMap (Q := S) h₀ N₀ q.val q.property ∘ₗ mackeySpectatorFixedInclusion (Q := S) q.val N₀ t

private theorem cutInputOuterLayerInclusion_injective (hQ : KLRSymm Q) :
    Function.Injective (cutInputOuterLayerInclusion Q Λ θ β N q t h₀) :=
  (@indMackeyLeftMap_injective_of_klrSymm _ _ _ _ S ν ν' α δ h₀ N₀ _ _ _ _
    (cutStendhalQ_symm Q Λ hQ) c₀ q).comp
    (mackeySpectatorFixedInclusion_injective (Q := S) q.val N₀ t)

set_option hygiene false in
local notation "inc" => cutInputOuterLayerInclusion Q Λ θ β N q t h₀

/-- The inner layer receiving `cutInputWindowLayerMap` is the quotient of the
corresponding two images inside the actual outer affine layer of `CutInput`. -/
def cutInputNestedLayerEquiv (hQ : KLRSymm Q) (n d : ℕ) :
    IndMackeyLayer S q.val.α q.val.β F n d ≃ₗ[k]
      SubLayer ((indMackeyStep S q.val.α q.val.β F n d).map inc)
        ((indMackeyLower S q.val.α q.val.β F n d).map inc) :=
  subLayerOfEmbedding inc (cutInputOuterLayerInclusion_injective Q Λ θ β N q t h₀ hQ)
    (indMackeyStep S q.val.α q.val.β F n d) (indMackeyLower S q.val.α q.val.β F n d)

end Categorification.Stendhal.CupCap
