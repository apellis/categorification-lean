/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyInnerAction
import Categorification.WeightedKLR.Rigidity.CupCapCornerFiltrationOrthogonal
import Categorification.WeightedKLR.RedStrands.CutStandardMackeyFiltration
import Categorification.Algebra.EndCornerConj

/-!
# The inner Mackey filtration of a suffix-fixed term

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: let an algebra `R`
act on an outer layer of partial standardization so that on the image of a suffix-fixed term it
acts through the top parabolic `R(p) ⊗ R(W)` of a second cut `p + W` of the first block. Then the
images of the inner Mackey filtration of that term are stable, they filter the image of the term
from the whole image down to zero, and the corner of an idempotent of `R` on the image is right
orthogonal as soon as its corners on the inner Mackey layers are
(`kerKilled_endCornerSub_range_of_innerLayers`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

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
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν')
  {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W)

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)
set_option hygiene false in
local notation "Y" => SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀)
  (cutMackeyFiltLower Q Λ θ β N ν.card c₀)
set_option hygiene false in
local notation "f" => cutInputOrderedOuterMap Q Λ θ β N q t h
set_option hygiene false in
local notation "Lo" d => indMackeyLower S q.val.α q.val.β F p.card d
set_option hygiene false in
local notation "St" d => indMackeyStep S q.val.α q.val.β F p.card d

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include h₁ in
/-- The inner Mackey filtration of a suffix-fixed term is exhaustive. -/
theorem indMackeyStep_card_eq_top : (St p.card) = ⊤ := by
  have hn : p.card ≤ Multiset.card (q.val.α + q.val.β) := by
    rw [h₁, Multiset.card_add]
    exact Nat.le_add_right _ _
  have htop := mackeyFilt_eq_top (k := k) (Q := S) (μ := q.val.α + q.val.β)
    (n'' := Multiset.card q.val.α) hn
    (by rw [Multiset.card_add]; exact Nat.le_add_right _ _)
  rw [eq_top_iff, ← BalancedTensor.span_tmul_eq_top]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, x, rfl⟩
  exact Submodule.subset_span ⟨w, x, htop ▸ Submodule.mem_top, rfl⟩

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
theorem indMackeyLower_mono_inner {d d' : ℕ} (hd : d ≤ d') : (Lo d) ≤ (Lo d') := by
  cases d with
  | zero => exact bot_le
  | succ d =>
    cases d' with
    | zero => omega
    | succ d' => exact indMackeyStep_mono (Q := S) (ν := q.val.α) (ν' := q.val.β) (N := F) (by omega)

variable {R : Type} [Ring R] (ψ : R →ₙ+* Module.End k Y) (B : R → TensorKLR S p W)
  (hB : ∀ g v, ψ g (f v) = f (castAlg S h₁.symm (concat S p W (B g)) • v))

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hB in
/-- The image of a submodule preserved by the top parabolic of the second cut is stable. -/
theorem map_mem_of_topParabolic {G : Submodule k (Ind S q.val.α q.val.β F)}
    (hG : ∀ b' : TensorKLR S p W, ∀ v ∈ G, castAlg S h₁.symm (concat S p W b') • v ∈ G) :
    ∀ g, ∀ y ∈ G.map f, ψ g y ∈ G.map f := by
  rintro g _ ⟨v, hv, rfl⟩
  exact ⟨_, hG (B g) v hv, (hB g v).symm⟩

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hB in
theorem innerStep_mem (d : ℕ) : ∀ g, ∀ y ∈ (St d).map f, ψ g y ∈ (St d).map f :=
  map_mem_of_topParabolic Q Λ θ β N q t h h₁ ψ B hB
    fun b' _ hv => smul_mem_indMackeyStep F (castAlg_concat_mul_mem h₁ b') hv

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hB in
theorem innerLower_mem (d : ℕ) : ∀ g, ∀ y ∈ (Lo d).map f, ψ g y ∈ (Lo d).map f :=
  map_mem_of_topParabolic Q Λ θ β N q t h h₁ ψ B hB
    fun b' _ hv => smul_mem_indMackeyLower F (castAlg_concat_mul_mem h₁ b') hv

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hB in
theorem range_mem_of_topParabolic : ∀ g, ∀ y ∈ LinearMap.range f, ψ g y ∈ LinearMap.range f := by
  rintro g _ ⟨v, rfl⟩
  exact ⟨_, (hB g v).symm⟩

/-- The images of the inner Mackey filtration, indexed downwards from the whole image. -/
abbrev innerImageFilt (d : ℕ) : Submodule k Y := (Lo (p.card + 1 - d)).map f

variable (e : R) (he : e * e = e) (hcomm : ∀ g, ψ e * ψ g = ψ g * ψ e) (hone : ψ 1 * ψ e = ψ e)
  {Rb : Type} [Ring Rb] (ρ : R →+* Rb) (hρ : Function.Surjective ρ)
  (hV : ∀ a, ρ a = 0 → ∀ x : EndCornerPart ψ (ψ e) hcomm hone, a • x = 0)
  {Orth : ∀ (G : Type) [AddCommGroup G] [Module Rb G], Prop} (hOrth : ExtensionClosed Rb Orth)

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include he hB hOrth in
/-- **An extension-closed property holds for the corner of the image of a suffix-fixed term when
it holds for its corners on the images of the inner Mackey layers.** -/
theorem kerKilled_endCornerSub_range_of_innerLayers
    (hlay : ∀ c, c ≤ p.card →
      letI := moduleOfKerKilled ρ hρ
        (LayerCorner ψ (innerStep_mem Q Λ θ β N q t h h₁ ψ B hB c)
          (innerLower_mem Q Λ θ β N q t h h₁ ψ B hB c) e hcomm hone)
        (layerCorner_ker_smul ψ e he hcomm hone ρ hV (innerStep_mem Q Λ θ β N q t h h₁ ψ B hB c)
          (innerLower_mem Q Λ θ β N q t h h₁ ψ B hB c))
      Orth (LayerCorner ψ (innerStep_mem Q Λ θ β N q t h h₁ ψ B hB c)
          (innerLower_mem Q Λ θ β N q t h h₁ ψ B hB c) e hcomm hone)) :
    letI := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone (LinearMap.range f)
      (range_mem_of_topParabolic Q Λ θ β N q t h h₁ ψ B hB)) (ker_smul_submodule _ hV)
    Orth (endCornerSub ψ (ψ e) hcomm hone (LinearMap.range f)
      (range_mem_of_topParabolic Q Λ θ β N q t h h₁ ψ B hB)) := by
  have hH : ∀ d, ∀ g, ∀ y ∈ innerImageFilt Q Λ θ β N q t h (p := p) d,
      ψ g y ∈ innerImageFilt Q Λ θ β N q t h (p := p) d :=
    fun d => innerLower_mem Q Λ θ β N q t h h₁ ψ B hB _
  have h0 : innerImageFilt Q Λ θ β N q t h (p := p) 0 = LinearMap.range f :=
    (congrArg (Submodule.map f) (indMackeyStep_card_eq_top Q Λ θ β N q t h₁)).trans
      (Submodule.map_top f)
  have hbot : innerImageFilt Q Λ θ β N q t h (p := p) (p.card + 1) = ⊥ := by
    change (Lo (p.card + 1 - (p.card + 1))).map f = ⊥
    rw [Nat.sub_self]
    exact Submodule.map_bot _
  have hanti : ∀ d, innerImageFilt Q Λ θ β N q t h (p := p) (d + 1) ≤
      innerImageFilt Q Λ θ β N q t h (p := p) d :=
    fun d => Submodule.map_mono (indMackeyLower_mono_inner Q Λ θ β N q t (by omega))
  have hlay' : ∀ d, d < p.card + 1 →
      letI := moduleOfKerKilled ρ hρ (LayerCorner ψ (hH d) (hH (d + 1)) e hcomm hone)
        (layerCorner_ker_smul ψ e he hcomm hone ρ hV (hH d) (hH (d + 1)))
      Orth (LayerCorner ψ (hH d) (hH (d + 1)) e hcomm hone) := by
    intro d hd
    have e1 : p.card + 1 - d = (p.card - d) + 1 := by omega
    have e2 : p.card - d = p.card + 1 - (d + 1) := by omega
    have hU : (St (p.card - d)).map f = innerImageFilt Q Λ θ β N q t h (p := p) d :=
      (congrArg (fun i => (Lo i).map f) e1).symm
    have hL : (Lo (p.card - d)).map f = innerImageFilt Q Λ θ β N q t h (p := p) (d + 1) :=
      congrArg (fun i => (Lo i).map f) e2
    exact hOrth.kerKilled_of_linearEquiv
      (layerCorner_ker_smul ψ e he hcomm hone ρ hV
        (innerStep_mem Q Λ θ β N q t h h₁ ψ B hB (p.card - d))
        (innerLower_mem Q Λ θ β N q t h h₁ ψ B hB (p.card - d)))
      (layerCorner_ker_smul ψ e he hcomm hone ρ hV (hH d) (hH (d + 1)))
      (LayerCorner.congr ψ (innerStep_mem Q Λ θ β N q t h h₁ ψ B hB (p.card - d))
        (innerLower_mem Q Λ θ β N q t h h₁ ψ B hB (p.card - d)) e hcomm hone (hH d) (hH (d + 1))
        hU hL)
      (hlay (p.card - d) (Nat.sub_le _ _))
  have key := kerKilled_endCornerSub_of_filtration ψ e he hcomm hone ρ hρ hV hOrth
    (innerImageFilt Q Λ θ β N q t h (p := p)) hH hanti (p.card + 1) hbot hlay'
  exact hOrth.kerKilled_of_linearEquiv (ker_smul_submodule _ hV) (ker_smul_submodule _ hV)
    (LinearEquiv.ofEq _ _ (endCornerSub_congr ψ (hH 0)
      (range_mem_of_topParabolic Q Λ θ β N q t h h₁ ψ B hB) h0)) key

end Categorification.Stendhal.CupCap
