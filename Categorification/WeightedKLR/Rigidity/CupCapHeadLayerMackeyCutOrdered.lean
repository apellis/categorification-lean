/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.CutStandardMackeyLeftInd
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCutInput
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyOrderedSuffix

/-!
# The nested Mackey filtration in red-ordered partial standardization

For Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, fix the suffix loading of
an outer Mackey summand. Its first-block induction maps into the corresponding layer
of partial standardization. Its kernel is exactly the kernel of the sum of the first-block
idempotents whose append to the suffix has the red strands in order. Cutting the
second Mackey filtration by the same loading sum gives the layers of this image.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

section Images

variable {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
  (f : V →ₗ[k] Y) (G U : Submodule k V)

private def layerOfMap : SubLayer G U →ₗ[k] SubLayer ((G).map f) ((U).map f) :=
  Submodule.mapQ _ _ ((f.comp G.subtype).codRestrict _ fun x => Submodule.mem_map_of_mem x.2)
    fun _ hx => Submodule.mem_map_of_mem hx

private theorem layerOfMap_surjective : Function.Surjective (layerOfMap f G U) := by
  intro y
  obtain ⟨⟨w, v, hv, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk ⟨v, hv⟩, rfl⟩

private theorem layerOfMap_kernel (P : V →ₗ[k] V) (hp : ∀ x, P (P x) = P x)
    (hk : ∀ x, f x = 0 ↔ P x = 0)
    (hG : ∀ v ∈ G, P v ∈ G) (hU : ∀ v ∈ U, P v ∈ U) (y : SubLayer G U) :
    layerOfMap f G U y = 0 ↔ subLayerAct P hG hU y = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Submodule.Quotient.mk (p := ((U).map f).comap ((G).map f).subtype)
    ⟨f v, Submodule.mem_map_of_mem v.2⟩ = 0 ↔
    Submodule.Quotient.mk (p := U.comap G.subtype) ⟨P v, hG v v.2⟩ = 0
  simp only [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.mem_map]
  have eqv (x z : V) : f x = f z ↔ P x = P z := by
    simpa only [map_sub, sub_eq_zero] using hk (x - z)
  constructor
  · rintro ⟨x, hx, he⟩
    exact (eqv _ _ |>.1 he) ▸ hU x hx
  · intro hv
    exact ⟨P v, hv, (eqv _ _).2 (hp v)⟩

private def rangeEquivOfKernel (P : V →ₗ[k] V) (hk : ∀ x, f x = 0 ↔ P x = 0) :
    LinearMap.range P ≃ₗ[k] LinearMap.range f := by
  have he : LinearMap.ker P = LinearMap.ker f := by
    ext x
    exact (hk x).symm
  exact P.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans f.quotKerEquivRange)

private theorem rangeEquivOfKernel_apply (P : V →ₗ[k] V) (hk : ∀ x, f x = 0 ↔ P x = 0) (x : V) :
    rangeEquivOfKernel f P hk (P.rangeRestrict x) = f.rangeRestrict x := by
  have he : P.quotKerEquivRange.symm (P.rangeRestrict x) = Submodule.Quotient.mk x :=
    P.quotKerEquivRange.symm_apply_eq.2 rfl
  simp only [rangeEquivOfKernel, LinearEquiv.trans_apply, he]
  rfl

end Images

private structure LoadingComparison {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (P : X →ₗ[k] X) (f : X →ₗ[k] Y) where
  equiv : LinearMap.range P ≃ₗ[k] LinearMap.range f
  eval : ∀ x : X, equiv (P.rangeRestrict x) = f.rangeRestrict x

private def compareLoadings {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (P : X →ₗ[k] X) (f : X →ₗ[k] Y)
    (hk : ∀ x, f x = 0 ↔ P x = 0) : LoadingComparison P f :=
  ⟨rangeEquivOfKernel f P hk, rangeEquivOfKernel_apply f P hk⟩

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

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν')

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)
set_option hygiene false in
local notation "V" => Ind S q.val.α q.val.β F

/-- The first-block loadings compatible with this fixed suffix in the ordered cut. -/
def cutInputOrderedFirstLoadings : Finset (Seq (q.val.α + q.val.β)) :=
  (loadingsAtSuffix h (cutOrderedLoadings (a := a) (r := b) θ β) (seqCast q.val.h₂ t)).image
    (seqCast q.val.h₁.symm)

set_option hygiene false in
local notation "T" => cutInputOrderedFirstLoadings θ β q t h

/-- The actual map from the suffix-fixed term to the Mackey layer of partial standardization. -/
def cutInputOrderedOuterMap : V →ₗ[k]
    SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀) (cutMackeyFiltLower Q Λ θ β N ν.card c₀) :=
  cutMackeyLayerMap Q Λ θ β N ν.card c₀ ∘ₗ cutInputOuterLayerInclusion Q Λ θ β N q t h

set_option hygiene false in
local notation "f" => cutInputOrderedOuterMap Q Λ θ β N q t h

/-- The kernel on the genuine fixed-suffix induction is computed by the ordered first-block
loadings, before choosing any inner Mackey summand. -/
theorem cutInputOrderedOuterMap_eq_zero_iff (hQ : KLRSymm Q) (v : V) :
    f v = 0 ↔ eSum S T • v = 0 := by
  let i := mackeySpectatorFixedInclusion (Q := S) q.val N₀ t
  let D := cutOrderedLoadings (a := a) (r := b) θ β
  have hc := cutMackeyLayerMap_indMackeyLeftMap_eq_zero_iff (N := N) h
    (cutStendhalQ_symm Q Λ hQ) shufWord_spec q (i v)
  have he := concatLoadIdem_smul_mackeySpectatorFixedInclusion (Q := S) q.val N₀ t h D v
  have hi := mackeySpectatorFixedInclusion_injective (Q := S) q.val N₀ t
  exact hc.trans ⟨fun hz => hi (he.symm.trans (hz.trans (map_zero i).symm)),
    fun hz => he.trans ((congrArg i hz).trans (map_zero i))⟩

variable (n d : ℕ)

set_option hygiene false in
local notation "G" => indMackeyStep S q.val.α q.val.β F n d
set_option hygiene false in
local notation "U" => indMackeyLower S q.val.α q.val.β F n d

/-- The inner Mackey layer maps onto the layer of the two images in the actual outer
layer of partial standardization. -/
def cutInputOrderedNestedMap : IndMackeyLayer S q.val.α q.val.β F n d →ₗ[k]
    SubLayer ((G).map f) ((U).map f) :=
  layerOfMap f G U

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
theorem cutInputOrderedNestedMap_surjective :
    Function.Surjective (cutInputOrderedNestedMap Q Λ θ β N q t h n d) :=
  layerOfMap_surjective f G U

/-- The ordered quotient on the nested layer has precisely the kernel of the compatible
first-block idempotents acting on that Mackey layer. -/
theorem cutInputOrderedNestedMap_eq_zero_iff (hQ : KLRSymm Q)
    (y : IndMackeyLayer S q.val.α q.val.β F n d) :
    cutInputOrderedNestedMap Q Λ θ β N q t h n d y = 0 ↔
      indMackeyLayerAct F (eSum S T) (eSum_preserves T) d y = 0 :=
  layerOfMap_kernel f G U (DistribSMul.toLinearMap k V (eSum S T))
    (fun x => (smul_smul (eSum S T) (eSum S T) x).trans
      (congrArg (· • x) (eSum_idem (Q := S) T).eq))
    (cutInputOrderedOuterMap_eq_zero_iff Q Λ θ β N q t h hQ)
    (fun _ hx => smul_mem_indMackeyStep F (eSum_preserves T) hx)
    (fun _ hx => smul_mem_indMackeyLower F (eSum_preserves T) hx) y

variable {p W : Multiset (I ⊕ Fin (a + b))} {c : ℕ} (h₁ : q.val.α + q.val.β = p + W)
  (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
  (s : Seq (r.val.α + r.val.β)) (u : Shuffle (Seq.card_add' r.val.α r.val.β))

set_option hygiene false in
local notation "C" => ↥(MackeyWindowFixedCoef (Q := S) r.val F s u)
set_option hygiene false in
local notation "J" => Ind S r.val.γ r.val.δ C

/-- The allowed window words at the two fixed outer words. -/
def cutInputOrderedWindowLoadings : Finset (Seq (r.val.γ + r.val.δ)) :=
  (loadingsAtPrefix h₁ T (seqCast r.val.h₁ s)).image (seqCast r.val.h₂.symm)

private theorem mem_image_seqCast_symm {A B : Multiset (I ⊕ Fin (a + b))} (e : A = B)
    (D : Finset (Seq B)) (x : Seq A) : x ∈ D.image (seqCast e.symm) ↔ seqCast e x ∈ D := by
  subst e
  simp [seqCast]

/-- Compatibility of a window word is precisely red order of its full loading, with
the fixed prefix and suffix inserted at the actual two Mackey cuts. -/
theorem mem_cutInputOrderedWindowLoadings (w : Seq (r.val.γ + r.val.δ)) :
    w ∈ cutInputOrderedWindowLoadings θ β q t h h₁ r s ↔
      IsRedOrdered (seqCast h.symm ((seqCast q.val.h₁
        (seqCast h₁.symm ((seqCast r.val.h₁ s).append (seqCast r.val.h₂ w)))).append
          (seqCast q.val.h₂ t))) := by
  classical
  rw [cutInputOrderedWindowLoadings, mem_image_seqCast_symm r.val.h₂]
  constructor
  · intro hw
    have hfirst := (Finset.mem_filter.1 hw).2
    have hi := (mem_image_seqCast_symm q.val.h₁ _ _).1 hfirst
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hi).2).2
  · intro hw
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, (mem_image_seqCast_symm q.val.h₁ _ _).2 ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩

set_option hygiene false in
local notation "Tw" => cutInputOrderedWindowLoadings θ β q t h h₁ r s
set_option hygiene false in
local notation "win" => cutInputWindowLayerMap Q Λ θ β N q t h₁ r s u

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
/-- On a prefix-fixed window-induced summand the first-block projector is the window
loading projector for the two fixed outer words. -/
theorem cutInputOrderedWindow_action (hQ : KLRSymm Q) (v : J) :
    indMackeyLayerAct F (eSum S T) (eSum_preserves T) c (win v) =
      win (eSum S Tw • v) :=
  indMackeyLayerAct_eSum_mackeyWindowFixed (Q := S) r.val F h₁ T (cutStendhalQ_symm Q Λ hQ)
    r.property s u v

/-- The kernel of the actual map of each window induction into the nested ordered
quotient is precisely the kernel of the explicit window loading sum. -/
theorem cutInputOrderedWindow_eq_zero_iff (hQ : KLRSymm Q) (v : J) :
    cutInputOrderedNestedMap Q Λ θ β N q t h p.card c (win v) = 0 ↔ eSum S Tw • v = 0 := by
  have hc := cutInputOrderedNestedMap_eq_zero_iff Q Λ θ β N q t h p.card c hQ (win v)
  have he := cutInputOrderedWindow_action Q Λ θ β N q t h h₁ r s u hQ v
  have hi := cutInputWindowLayerMap_injective Q Λ θ β N q t h₁ r s u hQ
  exact hc.trans ⟨fun hz => hi (he.symm.trans (hz.trans (map_zero win).symm)),
    fun hz => he.trans ((congrArg win hz).trans (map_zero win))⟩

set_option hygiene false in
local notation "windowImageMap" => (cutInputOrderedNestedMap Q Λ θ β N q t h p.card c).comp win
set_option hygiene false in
local notation "windowProj" => DistribSMul.toLinearMap k J (eSum S Tw)

private def cutInputOrderedWindowComparison (hQ : KLRSymm Q) :
    LoadingComparison windowProj windowImageMap :=
  compareLoadings windowProj windowImageMap
    (cutInputOrderedWindow_eq_zero_iff Q Λ θ β N q t h h₁ r s u hQ)

/-- The piece of a fixed prefix shuffle in the nested ordered layer is the compatible
loading subspace of its window induction. -/
def cutInputOrderedWindowRangeEquiv (hQ : KLRSymm Q) :
    LinearMap.range windowProj ≃ₗ[k] LinearMap.range windowImageMap :=
  (cutInputOrderedWindowComparison Q Λ θ β N q t h h₁ r s u hQ).equiv

/-- On generators the equivalence sends the projected vector to its class in the
nested ordered layer. -/
abbrev cutInputOrderedWindowRangeEquiv_apply (hQ : KLRSymm Q) :=
  (cutInputOrderedWindowComparison Q Λ θ β N q t h h₁ r s u hQ).eval

end Categorification.Stendhal.CupCap
