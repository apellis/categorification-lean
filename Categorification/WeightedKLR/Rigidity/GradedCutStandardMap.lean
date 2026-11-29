/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedCutStandardization
import Categorification.WeightedKLR.RedStrands.PartialStandardizationExact
import Categorification.WeightedKLR.RedStrands.PartialStandardizationLift

/-!
# Maps of graded partial standardizations at a cut

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
partial standardization functors after Definition 5.4) with the grading of §5, as used in
§7.3 (Lemma 7.19).

The grading of the partial standardization at a cut `CutStandard N` of a module `N` with a
grading `ℳ` (`cutStdGrading`) is the image of the grading of the affine induced module; for a
finite graded module it is the grading of `cutStandardGFin` (`cutStandardGFin_grading`). A
linear map `g : N → N'` over the algebra of the two blocks raising degrees by `p` induces a map
of partial standardizations raising degrees by `p` (`cutStandardMap_mem_cutStdGrading`). The
identity-shuffle unit `N → 𝕊(N)` preserves degrees (`cutStandardUnit_mem_cutStdGrading`), and
a map out of the standardization induced by an intertwining map raises degrees by `p` if the
intertwining map does and `T^λ(θ + β)` acts by graded maps on the target
(`cutStandardLift_mem_grade`).

## Main definitions

* `Stendhal.cutShuffleGrading`, `Stendhal.cutStdGrading`.

## Main results

* `Stendhal.cutStandardGFin_grading`: the grading of `cutStandardGFin`.
* `Stendhal.cutStandardMap_mem_cutStdGrading`: functoriality, with a degree shift.
* `Stendhal.cutStandardUnit_mem_cutStdGrading`: the unit is degree-preserving.
-/

noncomputable section
namespace Categorification.Stendhal
open KLR KLRAlgebra Categorification.Graded DirectSum
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe w
variable {I : Type} [DecidableEq I] {k : Type w} [Field k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (a + r) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (θ β : Multiset I)
set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "F" => cutOrderedLoadings (a := a) (r := r) θ β

section Raw

variable {M M' : Type*} [AddCommGroup M] [Module k M] [Module (cutFactorAlgebra Q Λ θ β) M]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M]
  [AddCommGroup M'] [Module k M'] [Module (cutFactorAlgebra Q Λ θ β) M']
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M']

variable (Q) in
/-- A grading of a module over the two blocks, as a grading of the input of affine
induction. -/
def cutInputGrading (ℳ : ℤ → Submodule k M) : ℤ → Submodule k (CutInput Q Λ θ β M) := ℳ

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M] in
@[simp] theorem mem_cutInputGrading {ℳ : ℤ → Submodule k M} {d : ℤ} {n : CutInput Q Λ θ β M} :
    n ∈ cutInputGrading Q Λ θ β ℳ d ↔ (n : M) ∈ ℳ d := Iff.rfl

/-- The grading of the affine induced module of a cut: the tensor product grading of
`R(α + δ) 1_{α,δ}` and of the input. -/
abbrev cutShuffleGrading (ℳ : ℤ → Submodule k M) : ℤ → Submodule k (CutShuffle Q Λ θ β M) :=
  G.indGrading α δ (cutInputGrading Q Λ θ β ℳ)

/-- **The grading of the partial standardization at a cut**: the image of the grading of the
affine induced module. -/
abbrev cutStdGrading (ℳ : ℤ → Submodule k M) : ℤ → Submodule k (CutStandard Q Λ θ β M) :=
  quotGrading (cutShuffleGrading Λ G θ β ℳ)
    (excludedSpace (cutShuffleAction Q Λ θ β M) (F))

variable {Λ G θ β}

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M] in
theorem mk_mem_cutStdGrading {ℳ : ℤ → Submodule k M} {d : ℤ} {y : CutShuffle Q Λ θ β M}
    (hy : y ∈ cutShuffleGrading Λ G θ β ℳ d) :
    (Submodule.Quotient.mk y : CutStandard Q Λ θ β M) ∈ cutStdGrading Λ G θ β ℳ d :=
  mk_mem_quotGrading _ _ hy

/-- **Functoriality of graded partial standardization with a degree shift**: a map of modules
over the two blocks raising degrees by `p` induces a map of partial standardizations raising
degrees by `p`. -/
theorem cutStandardMap_mem_cutStdGrading {ℳ : ℤ → Submodule k M} {ℳ' : ℤ → Submodule k M'}
    (g : M →ₗ[cutFactorAlgebra Q Λ θ β] M') {p : ℤ}
    (hg : ∀ ⦃d : ℤ⦄ ⦃x : M⦄, x ∈ ℳ d → g x ∈ ℳ' (d + p))
    {d : ℤ} {z : CutStandard Q Λ θ β M} (hz : z ∈ cutStdGrading Λ G θ β ℳ d) :
    cutStandardMap Q Λ θ β g z ∈ cutStdGrading Λ G θ β ℳ' (d + p) := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
  refine mk_mem_cutStdGrading (y := cutShuffleMap Q Λ θ β g y) ?_
  refine balancedGrading_map_mem (fun e => cutShuffleGrading Λ G θ β ℳ' (e + p))
    ((cutShuffleMap Q Λ θ β g).restrictScalars k) (fun i j m n hm hn => ?_) hy
  have h := tmul_mem_balancedGrading (B := KLRAlgebra k S (α + δ)) (A := TensorKLR S α δ)
    (N := CutInput Q Λ θ β M') (ℳ := G.bimodGrading α δ)
    (𝒩 := cutInputGrading Q Λ θ β ℳ') (n := (show CutInput Q Λ θ β M' from g n))
    hm (show (g n : M') ∈ ℳ' (j + p) from hg hn)
  rwa [← add_assoc] at h

/-- A degree-preserving map of modules over the two blocks induces a degree-preserving map of
partial standardizations. -/
theorem cutStandardMap_preservesGrading {ℳ : ℤ → Submodule k M} {ℳ' : ℤ → Submodule k M'}
    (g : M →ₗ[cutFactorAlgebra Q Λ θ β] M') (hg : PreservesGrading ℳ ℳ' g) :
    PreservesGrading (cutStdGrading Λ G θ β ℳ) (cutStdGrading Λ G θ β ℳ')
      (cutStandardMap Q Λ θ β g) := fun d z hz => by
  have h := cutStandardMap_mem_cutStdGrading g (p := 0) (fun e x hx => by
    rw [add_zero]; exact hg hx) hz
  rwa [add_zero] at h

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M] in
/-- **The unit of the partial standardization is degree-preserving.** -/
theorem cutStandardUnit_mem_cutStdGrading {ℳ : ℤ → Submodule k M} {d : ℤ} {n : M}
    (hn : n ∈ ℳ d) : cutStandardUnit Q Λ θ β M n ∈ cutStdGrading Λ G θ β ℳ d := by
  refine mk_mem_cutStdGrading ?_
  have h := tmul_mem_balancedGrading (B := KLRAlgebra k S (α + δ)) (A := TensorKLR S α δ)
    (N := CutInput Q Λ θ β M) (ℳ := G.bimodGrading α δ)
    (𝒩 := cutInputGrading Q Λ θ β ℳ) (n := (show CutInput Q Λ θ β M from n))
    (i := 0) (m := oneConcatSubBimod) (G.oneConcat_mem_grade (ν := α) (ν' := δ)) hn
  rw [zero_add] at h
  exact h

/-- The map from the affine KLR algebra of all strands to `T^λ(θ + β)` is graded. -/
theorem cutAffineMap_mem_grade {d : ℤ} {z : KLRAlgebra k S (α + δ)} (hz : z ∈ G.grade (α + δ) d) :
    cutAffineMap Q Λ θ β z ∈ tensorProductGrade G (θ + β) d :=
  stendhalTensorProjection_mem_grade Λ G (θ + β) (G.castKLR_mem_grade _ hz)

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M] in
/-- **Maps out of a graded partial standardization are homogeneous**: if `T^λ(θ + β)` acts on
`X` by graded maps and the intertwining map `f` raises degrees by `p`, so does the induced map
out of the partial standardization. -/
theorem cutStandardLift_mem_grade {X : Type*} [AddCommGroup X] [Module k X]
    {σ : TensorProductAlgebra k Q Λ (θ + β) →ₐ[k] Module.End k X} (𝒳 : ℤ → Submodule k X)
    (hσ : ∀ ⦃i e : ℤ⦄ ⦃t : TensorProductAlgebra k Q Λ (θ + β)⦄ ⦃x : X⦄,
      t ∈ tensorProductGrade G (θ + β) i → x ∈ 𝒳 e → σ t x ∈ 𝒳 (i + e))
    {ℳ : ℤ → Submodule k M} (f : M →ₗ[k] X) (hf : IsCutInputHom Q Λ θ β M σ f) {p : ℤ}
    (hfp : ∀ ⦃d : ℤ⦄ ⦃n : M⦄, n ∈ ℳ d → f n ∈ 𝒳 (d + p)) {d : ℤ}
    {z : CutStandard Q Λ θ β M} (hz : z ∈ cutStdGrading Λ G θ β ℳ d) :
    cutStandardLift Q Λ θ β f hf z ∈ 𝒳 (d + p) := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
  refine balancedGrading_map_mem (fun e => 𝒳 (e + p)) (cutShuffleLift Q Λ θ β f hf)
    (fun i j m n hm hn => ?_) hy
  have h := hσ (cutAffineMap_mem_grade (Λ := Λ) (θ := θ) (β := β) (show (m : KLRAlgebra k S
    (α + δ)) ∈ G.grade (α + δ) i from hm)) (hfp (show (n : M) ∈ ℳ j from hn))
  rw [← add_assoc] at h
  exact h

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M] in
/-- Every element of the affine induced module of degree `d` comes from the units of homogeneous
inputs acted on by homogeneous affine diagrams: `m ⊗ n = m · (1 ⊗ n)`. -/
theorem cutShuffle_tmul_eq_smul_unit (m : IndBimod S α δ) (n : CutInput Q Λ θ β M) :
    (BalancedTensor.tmul m n : CutShuffle Q Λ θ β M) =
      (m : KLRAlgebra k S (α + δ)) • indShuffleUnit (Q := S) (ν := α) (ν' := δ)
        (CutInput Q Λ θ β M) n := by
  rw [indShuffleUnit, BalancedTensor.smul_tmul']
  congr 1
  exact Subtype.ext (m.2).symm

/-- **Linear maps out of a graded partial standardization are homogeneous if they are on the
translates of the unit**: if `ψ` maps `t · (1 ⊗ n)` into degree `i + j + p` whenever `t` has
degree `i` in `T^λ(θ + β)` and `n` has degree `j`, then `ψ` raises degrees by `p`. -/
theorem cutStandard_map_mem_grade (hsym : KLRSymm Q) {X : Type*} [AddCommGroup X] [Module k X]
    (𝒳 : ℤ → Submodule k X) {ℳ : ℤ → Submodule k M} (ψ : CutStandard Q Λ θ β M →ₗ[k] X)
    {p : ℤ} (hψ : ∀ ⦃i j : ℤ⦄ ⦃t : TensorProductAlgebra k Q Λ (θ + β)⦄ ⦃n : M⦄,
      t ∈ tensorProductGrade G (θ + β) i → n ∈ ℳ j →
        ψ (cutStandardAction Q Λ θ β M hsym t (cutStandardUnit Q Λ θ β M n)) ∈ 𝒳 (i + j + p))
    {d : ℤ} {z : CutStandard Q Λ θ β M} (hz : z ∈ cutStdGrading Λ G θ β ℳ d) :
    ψ z ∈ 𝒳 (d + p) := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
  refine balancedGrading_map_mem (fun e => 𝒳 (e + p))
    (ψ ∘ₗ ((excludedSpace (cutShuffleAction Q Λ θ β M) (F)).mkQ.restrictScalars k))
    (fun i j m n hm hn => ?_) hy
  have h := hψ (cutAffineMap_mem_grade (Λ := Λ) (θ := θ) (β := β)
    (show (m : KLRAlgebra k S (α + δ)) ∈ G.grade (α + δ) i from hm))
    (show (n : M) ∈ ℳ j from hn)
  rw [cutAffineMap_apply, cutStandardAction_affine] at h
  change ψ (Submodule.Quotient.mk (BalancedTensor.tmul m n)) ∈ 𝒳 (i + j + p)
  rw [cutShuffle_tmul_eq_smul_unit]
  exact h

/-- Every homogeneous element of `T^λ(θ + β)` is the image of a homogeneous affine diagram of
all strands of the cut. -/
theorem cutAffineMap_grade_lift {d : ℤ} {t : TensorProductAlgebra k Q Λ (θ + β)}
    (ht : t ∈ tensorProductGrade G (θ + β) d) :
    ∃ z ∈ G.grade (α + δ) d, cutAffineMap Q Λ θ β z = t := by
  obtain ⟨x, hx, rfl⟩ := stendhalTensorProjection_grade_lift Λ G (θ + β) ht
  refine ⟨castKLR S (cutInputWeights_add (a := a) (r := r) θ β).symm x,
    G.castKLR_mem_grade _ hx, ?_⟩
  rw [cutAffineMap_apply, castKLR_castAlg_symm]
  rfl

/-- **`T^λ(θ + β)` acts on the graded partial standardization by graded maps.** -/
theorem cutStandardAction_mem_cutStdGrading (hsym : KLRSymm Q) {ℳ : ℤ → Submodule k M}
    {i e : ℤ} {t : TensorProductAlgebra k Q Λ (θ + β)} (ht : t ∈ tensorProductGrade G (θ + β) i)
    {z : CutStandard Q Λ θ β M} (hz : z ∈ cutStdGrading Λ G θ β ℳ e) :
    cutStandardAction Q Λ θ β M hsym t z ∈ cutStdGrading Λ G θ β ℳ (i + e) := by
  obtain ⟨x, hx, rfl⟩ := cutAffineMap_grade_lift (Λ := Λ) (θ := θ) (β := β) ht
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
  rw [cutAffineMap_apply, cutStandardAction_affine]
  exact mk_mem_cutStdGrading ((gradedSMul_balanced (B := KLRAlgebra k S (α + δ))
    (A := TensorKLR S α δ) (ℳ := G.bimodGrading α δ)
    (𝒩 := cutInputGrading Q Λ θ β ℳ) (G.grade (α + δ))).smul_mem hx hy)

end Raw

section Decomposition

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (cutFactorAlgebra Q Λ θ β) M]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M] (ℳ : ℤ → Submodule k M) [Decomposition ℳ]
  [hℳ : SetLike.GradedSMul (tensorGrading (tensorProductGrade (cutPrefixGrading Λ G) θ)
    (tensorProductGrade (cutSuffixGrading Λ G) β)) ℳ]

/-- The input of affine induction is a graded module over the affine diagrams of the two
blocks. -/
instance cutInput_gradedSMul :
    SetLike.GradedSMul (tensorGrading (G.grade α) (G.grade δ)) (cutInputGrading Q Λ θ β ℳ) :=
  ⟨fun _ _ t x ht hx => by
    change cutInputMap Q Λ θ β t • (x : M) ∈ ℳ _
    exact hℳ.smul_mem (cutInputMap_mem_grade Λ G θ β ht) hx⟩

instance cutInput_decomposition : Decomposition (cutInputGrading Q Λ θ β ℳ) :=
  ⟨(inferInstance : Decomposition ℳ).decompose', (inferInstance : Decomposition ℳ).left_inv,
    (inferInstance : Decomposition ℳ).right_inv⟩

/-- The grading of the affine induced module of a cut is a grading. -/
@[instance_reducible] noncomputable def cutShuffleDecomposition :
    Decomposition (cutShuffleGrading Λ G θ β ℳ) :=
  balancedDecomposition (tensorGrading (G.grade α) (G.grade δ))
    (fun _ _ _ _ hm ht => G.op_smul_mem_bimodGrading hm ht)

/-- **The grading of the partial standardization at a cut is a grading.** -/
@[instance_reducible] noncomputable def cutStdDecomposition :
    Decomposition (cutStdGrading Λ G θ β ℳ) :=
  letI := cutShuffleDecomposition Λ G θ β ℳ
  letI := gradedSMul_balanced (B := KLRAlgebra k S (α + δ)) (A := TensorKLR S α δ)
    (ℳ := G.bimodGrading α δ) (𝒩 := cutInputGrading Q Λ θ β ℳ) (G.grade (α + δ))
  quotDecomposition _ _ (fun d _ hx =>
    excludedSpace_isHomogeneous G (F) (CutShuffle Q Λ θ β M) (cutShuffleGrading Λ G θ β ℳ) d hx)

end Decomposition

section GFin

variable (hsym : KLRSymm Q) (N : GFin (tensorGrading (tensorProductGrade (cutPrefixGrading Λ G) θ)
  (tensorProductGrade (cutSuffixGrading Λ G) β)))

/-- **The grading of `cutStandardGFin`** is the grading `cutStdGrading` of the input. -/
theorem cutStandardGFin_grading :
    (cutStandardGFin Λ G θ β hsym N).grading = cutStdGrading Λ G θ β N.grading := rfl

end GFin

end Categorification.Stendhal
