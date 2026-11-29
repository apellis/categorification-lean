/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedCutStandardMap
import Categorification.WeightedKLR.RedStrands.PartialStandardizationBlocks

/-!
# Homogeneous maps out of the graded three-block partial standardization

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
partial standardization functors after Definition 5.4) with the grading of §5, as used for
`S_+` in §7.3 (Lemma 7.19).

The partial standardization with three blocks `BlocksStandard N` is the standardization at the
outer cut of the standardization at the inner cut `BlocksMid N`, the first block carried along.
For a grading `𝒩` of `N` it is graded by `cutStdGrading` at both cuts (`blocksMidGrading`,
`blocksStdGrading`), with the gradings of the blocks restricted from a grading datum `G` of all
strands; this is the grading of `blocksStandardGFin` when `N = X ⊠ L ⊠ Y`. A map out of the
three-block standardization that is linear over `T^λ(θ + (β + γ))`, acting by graded maps on the
target, raises degrees by `p` as soon as it does so on the iterated unit
`n ↦ 1 ⊗ (1 ⊗ n)` (`blocksStandard_map_mem_grade`).

## Main definitions

* `Stendhal.blocksMidGrading`, `Stendhal.blocksStdGrading`.

## Main results

* `Stendhal.redSubfamilyProjection_grade_lift`: homogeneous elements of a red subfamily lift to
  homogeneous affine diagrams.
* `Stendhal.blocksStandard_map_mem_grade`.
-/

noncomputable section
namespace Categorification.Stendhal
open KLR KLRAlgebra Categorification.Graded DirectSum
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Lift

variable {I : Type} {k : Type*} [DecidableEq I] [CommRing k] {n m : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin n → I →₀ ℕ) (f : Fin m → Fin n)
  (hf : Function.Injective f) (G : GradingDatum (stendhalQ Q Λ)) (ν : Multiset I)

/-- **Homogeneous elements of the algebra of a red subfamily lift to homogeneous affine
diagrams** of all strands. -/
theorem redSubfamilyProjection_grade_lift {d : ℤ} {t : TensorProductAlgebra k Q (Λ ∘ f) ν}
    (ht : t ∈ tensorProductGrade (redSubfamilyGrading Λ f hf G) ν d) :
    ∃ x ∈ G.grade ((stendhalWeight m ν).map (Sum.map (id : I → I) f)) d,
      redSubfamilyProjection Q Λ f hf ν x = t := by
  obtain ⟨z, hz, rfl⟩ := stendhalTensorProjection_grade_lift (Λ ∘ f)
    (redSubfamilyGrading Λ f hf G) ν ht
  refine ⟨relabelHom (redSubfamilyRelabel Q Λ f hf ν) z,
    redSubfamilyRelabel_mem_grade Λ f hf G ν hz, ?_⟩
  change redSubfamilyProjection Q Λ f hf ν (relabelEquiv (redSubfamilyRelabel Q Λ f hf ν) z) = _
  simp only [redSubfamilyProjection, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]

end Lift

universe w
variable {I : Type} [DecidableEq I] {k : Type w} [Field k] {a m r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (a + (m + r)) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (θ β γ : Multiset I) (hQ : KLRSymm Q)
  {N : Type*} [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebra Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N]

/-- **The grading of the standardization at the inner cut**, from a grading of `N`. -/
abbrev blocksMidGrading (𝒩 : ℤ → Submodule k N) : ℤ → Submodule k (BlocksMid Q Λ θ β γ N hQ) :=
  cutStdGrading (blocksTailLabels Λ) (cutSuffixGrading Λ G) β γ
    (M := BlocksInner Q Λ θ β γ N) 𝒩

/-- **The grading of the partial standardization with three blocks**, from a grading of `N`:
the grading of the standardization at the outer cut of `blocksMidGrading`. -/
abbrev blocksStdGrading (𝒩 : ℤ → Submodule k N) :
    ℤ → Submodule k (BlocksStandard Q Λ θ β γ N hQ) :=
  cutStdGrading Λ G θ (β + γ) (M := BlocksMid Q Λ θ β γ N hQ) (blocksMidGrading Λ G θ β γ hQ 𝒩)

/-- The iterated unit `n ↦ 1 ⊗ (1 ⊗ n)` of the three-block standardization. -/
def blocksIterUnit : N →ₗ[k] BlocksStandard Q Λ θ β γ N hQ :=
  cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ) ∘ₗ
    cutStandardUnit Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)

set_option hygiene false in
local notation "δo" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (m + r) (β + γ))

/-- The inner action of `t` on the standardization at the inner cut is the action of `1 ⊗ t`
of the outer factor algebra. -/
theorem blocksMidAction_one_tmul (t : TensorProductAlgebra k Q (blocksTailLabels Λ) (β + γ))
    (x : BlocksMid Q Λ θ β γ N hQ) :
    blocksMidAction Q Λ θ β γ N hQ ((1 : blocksHeadAlgebra Q Λ θ) ⊗ₜ[k] t) x =
      cutStandardAction Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N) hQ t x := by
  rw [blocksMidAction, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- **The unit at the outer cut turns the inner action into the outer action**: for an affine
diagram `z` of the last two blocks projecting to `t`, `1 ⊗ (t · x) = (1 ⊗ z) · (1 ⊗ x)`. -/
theorem cutStandardUnit_blocksMid_action (z : KLRAlgebra k (stendhalQ Q Λ) (δo))
    (x : BlocksMid Q Λ θ β γ N hQ) :
    cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ)
        (cutStandardAction Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N) hQ
          (cutSuffixProjection Q Λ (β + γ) z) x) =
      cutStandardAction Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ) hQ
        (cutAffineMap Q Λ θ (β + γ) (concat (stendhalQ Q Λ) _ _ (1 ⊗ₜ[k] z)))
        (cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ) x) := by
  rw [cutAffineMap_apply, cutStandardAction_concat_unit]
  congr 1
  change _ = blocksMidAction Q Λ θ β γ N hQ (cutInputMap Q Λ θ (β + γ) (1 ⊗ₜ[k] z)) x
  rw [cutInputMap, Algebra.TensorProduct.map_tmul, map_one, blocksMidAction_one_tmul]

/-- **Linear maps out of the graded three-block standardization are homogeneous if they are on
the iterated unit**: a map `ψ` linear over `T^λ(θ + (β + γ))`, acting by graded maps on the
target, which raises degrees by `p` on `n ↦ 1 ⊗ (1 ⊗ n)`, raises degrees by `p`. -/
theorem blocksStandard_map_mem_grade {X : Type*} [AddCommGroup X] [Module k X]
    (𝒳 : ℤ → Submodule k X)
    {σ : TensorProductAlgebra k Q Λ (θ + (β + γ)) →ₐ[k] Module.End k X}
    (hσ : ∀ ⦃i e : ℤ⦄ ⦃t : TensorProductAlgebra k Q Λ (θ + (β + γ))⦄ ⦃x : X⦄,
      t ∈ tensorProductGrade G (θ + (β + γ)) i → x ∈ 𝒳 e → σ t x ∈ 𝒳 (i + e))
    {𝒩 : ℤ → Submodule k N} (ψ : BlocksStandard Q Λ θ β γ N hQ →ₗ[k] X)
    (hψ : ∀ t z, ψ (blocksStandardAction Q Λ θ β γ N hQ t z) = σ t (ψ z)) {p : ℤ}
    (hu : ∀ ⦃j : ℤ⦄ ⦃n : N⦄, n ∈ 𝒩 j → ψ (blocksIterUnit Λ θ β γ hQ n) ∈ 𝒳 (j + p))
    {d : ℤ} {z : BlocksStandard Q Λ θ β γ N hQ} (hz : z ∈ blocksStdGrading Λ G θ β γ hQ 𝒩 d) :
    ψ z ∈ 𝒳 (d + p) := by
  refine cutStandard_map_mem_grade (M := BlocksMid Q Λ θ β γ N hQ) hQ 𝒳 ψ
    (fun i j t x ht hx => ?_) hz
  have hx' : ψ (cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ) x) ∈ 𝒳 (j + p) := by
    refine cutStandard_map_mem_grade (M := BlocksInner Q Λ θ β γ N) hQ 𝒳
      (ψ ∘ₗ cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ))
      (fun i' j' t' n ht' hn => ?_) hx
    obtain ⟨z', hz', rfl⟩ := redSubfamilyProjection_grade_lift Λ (Fin.natAdd a)
      (Fin.natAdd_injective (m + r) a) G (β + γ) ht'
    have e := cutStandardUnit_blocksMid_action Λ θ β γ hQ (N := N) z'
      (cutStandardUnit Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N) n)
    change ψ (cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ) _) ∈ _
    rw [e]
    have h := hσ (t := cutAffineMap Q Λ θ (β + γ) (concat (stendhalQ Q Λ) _ _ (1 ⊗ₜ[k] z')))
      (i := 0 + i') (cutAffineMap_mem_grade (G.concat_mem_grade
        (tmul_mem_tensorGrading (SetLike.GradedOne.one_mem (A := G.grade _)) hz'))) (hu hn)
    rw [zero_add, ← add_assoc] at h
    exact (congrArg (· ∈ 𝒳 (i' + j' + p)) (hψ _ _)).mpr h
  have h := hσ ht hx'
  rw [← add_assoc] at h
  exact (congrArg (· ∈ 𝒳 (i + j + p)) (hψ _ _)).mpr h

/-! ### The three-block grading is a grading -/

section Decomposition

set_option hygiene false in
local notation "A₀" => blocksHeadAlgebra Q Λ θ
set_option hygiene false in
local notation "Dᵢ" => cutFactorAlgebra Q (blocksTailLabels Λ) β γ
set_option hygiene false in
local notation "D₃" => blocksFactorAlgebra Q Λ θ β γ
set_option hygiene false in
local notation "Gs" => cutSuffixGrading Λ G

variable (𝒩 : ℤ → Submodule k N)

variable (Q) in
/-- The grading of a module over the three blocks, as a grading of the module over the last
two. -/
abbrev blocksInnerGrading : ℤ → Submodule k (BlocksInner Q Λ θ β γ N) := 𝒩

variable {𝒩}
variable (hH : ∀ ⦃i e : ℤ⦄ ⦃t : A₀⦄ ⦃n : N⦄,
    t ∈ tensorProductGrade (cutPrefixGrading Λ G) θ i → n ∈ 𝒩 e →
      (t ⊗ₜ[k] (1 : Dᵢ) : D₃) • n ∈ 𝒩 (i + e))
  (hT : ∀ ⦃i e : ℤ⦄ ⦃x : Dᵢ⦄ ⦃n : N⦄,
    x ∈ tensorGrading (tensorProductGrade (cutPrefixGrading (blocksTailLabels Λ) (Gs)) β)
      (tensorProductGrade (cutSuffixGrading (blocksTailLabels Λ) (Gs)) γ) i → n ∈ 𝒩 e →
      ((1 : A₀) ⊗ₜ[k] x : D₃) • n ∈ 𝒩 (i + e))

omit [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N] in
include hT in
/-- The last two blocks act on a graded module over the three blocks by graded maps. -/
theorem blocksInner_gradedSMul :
    SetLike.GradedSMul (tensorGrading
      (tensorProductGrade (cutPrefixGrading (blocksTailLabels Λ) (Gs)) β)
      (tensorProductGrade (cutSuffixGrading (blocksTailLabels Λ) (Gs)) γ))
      (blocksInnerGrading Q Λ θ β γ 𝒩) :=
  ⟨fun _ _ _ _ hx hn => hT hx hn⟩

variable (Q) in
/-- The decomposition of a grading of a module over the three blocks, over the last two. -/
@[instance_reducible] def blocksInnerDecomposition [h : Decomposition 𝒩] :
    Decomposition (blocksInnerGrading Q Λ θ β γ 𝒩) :=
  ⟨h.decompose', h.left_inv, h.right_inv⟩

/-- **The grading of the standardization at the inner cut is a grading.** -/
@[instance_reducible] noncomputable def blocksMidDecomposition [Decomposition 𝒩] :
    Decomposition (blocksMidGrading Λ G θ β γ hQ 𝒩) :=
  letI := blocksInnerDecomposition Q Λ θ β γ (𝒩 := 𝒩)
  letI := blocksInner_gradedSMul Λ G θ β γ hT
  cutStdDecomposition (blocksTailLabels Λ) (Gs) β γ (M := BlocksInner Q Λ θ β γ N)
    (blocksInnerGrading Q Λ θ β γ 𝒩)

include hH in
/-- The action of `t ∈ T^A(θ)` on the graded inner standardization raises degrees by the
degree of `t`. -/
theorem blocksHeadAction_mem_blocksMidGrading {i e : ℤ} {t : A₀}
    (ht : t ∈ tensorProductGrade (cutPrefixGrading Λ G) θ i)
    {z : CutStandard Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)}
    (hz : z ∈ cutStdGrading (blocksTailLabels Λ) (Gs) β γ (blocksInnerGrading Q Λ θ β γ 𝒩) e)
    {d : ℤ} (hd : e + i = d) :
    blocksHeadAction Q Λ θ β γ N t z ∈
      cutStdGrading (blocksTailLabels Λ) (Gs) β γ (blocksInnerGrading Q Λ θ β γ 𝒩) d := by
  subst hd
  exact cutStandardMap_mem_cutStdGrading (M := BlocksInner Q Λ θ β γ N)
    (M' := BlocksInner Q Λ θ β γ N) (blocksHeadEnd Q Λ θ β γ N t) (p := i)
    (fun d x hx => by
      rw [add_comm]
      exact hH ht hx) hz

theorem blocksMidAction_tmul (a : A₀)
    (u : TensorProductAlgebra k Q (blocksTailLabels Λ) (β + γ))
    (z : CutStandard Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)) :
    blocksMidAction Q Λ θ β γ N hQ (a ⊗ₜ[k] u) z = blocksHeadAction Q Λ θ β γ N a
      (cutStandardAction Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N) hQ u z) :=
  LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul _ _
    (commute_blocksHeadAction Q Λ θ β γ N hQ) a u) z

include hH in
/-- **The outer factor algebra acts on the graded inner standardization by graded maps**, in
terms of `blocksMidAction`. -/
theorem blocksMidAction_mem_blocksMidGrading {i e : ℤ} {x : cutFactorAlgebra Q Λ θ (β + γ)}
    (hx : x ∈ tensorGrading (tensorProductGrade (cutPrefixGrading Λ G) θ)
      (tensorProductGrade (cutSuffixGrading Λ G) (β + γ)) i)
    {z : CutStandard Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)}
    (hz : z ∈ cutStdGrading (blocksTailLabels Λ) (Gs) β γ (blocksInnerGrading Q Λ θ β γ 𝒩) e) :
    blocksMidAction Q Λ θ β γ N hQ x z ∈
      cutStdGrading (blocksTailLabels Λ) (Gs) β γ (blocksInnerGrading Q Λ θ β γ 𝒩) (i + e) := by
  refine tensorGrading_map_mem (tensorProductGrade (cutPrefixGrading Λ G) θ)
    (tensorProductGrade (cutSuffixGrading Λ G) (β + γ))
    (fun d => cutStdGrading (blocksTailLabels Λ) (Gs) β γ (blocksInnerGrading Q Λ θ β γ 𝒩)
      (d + e))
    ((LinearMap.applyₗ z).comp (blocksMidAction Q Λ θ β γ N hQ).toLinearMap)
    (fun i₁ i₂ a u ha hu => ?_) hx
  have h1 := cutStandardAction_mem_cutStdGrading (M := BlocksInner Q Λ θ β γ N)
    (G := Gs) (ℳ := blocksInnerGrading Q Λ θ β γ 𝒩) hQ hu hz
  have h2 := blocksHeadAction_mem_blocksMidGrading Λ G θ β γ (𝒩 := 𝒩) hH ha h1
    (d := i₁ + i₂ + e) (by ring)
  change blocksMidAction Q Λ θ β γ N hQ (a ⊗ₜ[k] u) z ∈ _
  rw [blocksMidAction_tmul]
  exact h2

include hH in
/-- **The outer factor algebra acts on the graded inner standardization by graded maps.** -/
theorem blocksMid_gradedSMul :
    SetLike.GradedSMul (tensorGrading (tensorProductGrade (cutPrefixGrading Λ G) θ)
      (tensorProductGrade (cutSuffixGrading Λ G) (β + γ))) (blocksMidGrading Λ G θ β γ hQ 𝒩) :=
  ⟨fun _ _ _ _ hx hz => blocksMidAction_mem_blocksMidGrading Λ G θ β γ hQ hH hx hz⟩

/-- **The grading of the partial standardization with three blocks is a grading**, for a
grading of `N` on which the three blocks act by graded maps. -/
@[instance_reducible] noncomputable def blocksStdDecomposition [Decomposition 𝒩] :
    Decomposition (blocksStdGrading Λ G θ β γ hQ 𝒩) :=
  letI := blocksMidDecomposition Λ G θ β γ hQ hT (𝒩 := 𝒩)
  letI := blocksMid_gradedSMul Λ G θ β γ hQ hH
  cutStdDecomposition Λ G θ (β + γ) (M := BlocksMid Q Λ θ β γ N hQ)
    (blocksMidGrading Λ G θ β γ hQ 𝒩)

end Decomposition

end Categorification.Stendhal
