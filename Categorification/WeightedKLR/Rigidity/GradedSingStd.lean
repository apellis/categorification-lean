/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedCutStandardMap
import Categorification.WeightedKLR.RedStrands.PartialStandardizationSingSplit
import Categorification.WeightedKLR.RedStrands.PartialStandardizationPlusStaged

/-!
# The grading of the standardization with singleton blocks, in stages

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
standardization functor of Definition 5.4) with the grading of §5, as used in §7.3 (proof of
Lemma 7.19, where the standardization with singleton blocks is computed in stages).

The standardization in stages `singStd` standardizes the first `n - 1` singleton blocks with the
last block in the spectator and then standardizes at the cut before the last red strand. Every
stage carries the grading of the partial standardization at a cut with a spectator
(`cutSpectGrading`, the grading `cutStdGrading` of the input spanned by a grading of the
module), so the standardization in stages is graded (`singStdGrading`).

Gradings are families of additive subgroups. Gradings of the algebras are given by generating
sets of homogeneous elements: pure tensors of homogeneous elements of the red and black strand
algebras (`singAlgGen`) and of the spectator (a family `S` with `1 ∈ S 0`). If these generators
act by graded maps on the input (`IsGradedSing`), then pure tensors of homogeneous elements of
`T^λ(θ_1 + ⋯ + θ_n)` and of the spectator act by graded maps on the standardization in stages
(`singStd_tmul_smul_mem`), and the grading is a grading (`singStdDecomposition`). The same holds
for the two staged standardizations of Lemma 7.19: `singOuter` (`singOuterGrading`) and
`plusOuterStd` (`plusOuterGrading`).

All gradings of red and black strands are those of a grading of the black strands with even dot
degrees (`stendhalGradingDatum`), which restrict to red subfamilies
(`redSubfamilyGrading_stendhalGradingDatum`).

## Main definitions

* `Stendhal.cutSpectGrading`: the grading of the partial standardization with a spectator.
* `Stendhal.singStdGrading`: the grading of the standardization in stages.
* `Stendhal.singOuterGrading`, `Stendhal.CupCap.plusOuterGrading`: the gradings of the two
  staged standardizations.

## Main results

* `Stendhal.singStd_tmul_smul_mem`, `Stendhal.singOuter_tmul_smul_mem`,
  `Stendhal.CupCap.plusOuter_tmul_smul_mem`: homogeneous elements act by graded maps.
* `Stendhal.singStdDecomposition`, `Stendhal.singOuterDecomposition`,
  `Stendhal.CupCap.plusOuterDecomposition`, `Stendhal.cutSpectDecomposition`: these gradings
  are gradings.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory KLR KLRAlgebra TypeA Categorification.Graded DirectSum
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower
-- The tensor products of the staged standardization are formed over `k` as a commutative ring.
attribute [local instance high] CommRing.toCommSemiring

/-! ### Restricted gradings of red and black strands -/

section Restrict

variable {I' : Type} {k' : Type} [Field k'] {Q' : I' → I' → MvPolynomial (Fin 2) k'}

/-- Grading data with the same dot and crossing degrees are equal. -/
theorem gradingDatum_eq_of_degs {G₁ G₂ : KLR.GradingDatum Q'} (hX : G₁.degX = G₂.degX)
    (hΨ : G₁.degΨ = G₂.degΨ) : G₁ = G₂ := by
  cases G₁; cases G₂; cases hX; cases hΨ; rfl

/-- Membership in the grade of a tensor product algebra along equal grading data. -/
theorem tensorProductGrade_mem_of_eq [DecidableEq I'] {n : ℕ} {Λ' : Fin n → I' →₀ ℕ}
    {G₁ G₂ : KLR.GradingDatum (stendhalQ Q' Λ')} (h : G₁ = G₂) {ν : Multiset I'} {e : ℤ}
    {z : TensorProductAlgebra k' Q' Λ' ν} (hz : z ∈ tensorProductGrade G₁ ν e) :
    z ∈ tensorProductGrade G₂ ν e := h ▸ hz

/-- **The grading of red and black strands restricts to a red subfamily** as the grading of
red and black strands of the subfamily. -/
theorem redSubfamilyGrading_stendhalGradingDatum {n m : ℕ} (Λ' : Fin n → I' →₀ ℕ)
    (f : Fin m → Fin n) (hf : Function.Injective f) (G' : KLR.GradingDatum Q') (d' : I' → ℤ)
    (hd' : ∀ i, G'.degX i = 2 * d' i) :
    redSubfamilyGrading Λ' f hf (stendhalGradingDatum Λ' G' d' hd') =
      stendhalGradingDatum (Λ' ∘ f) G' d' hd' :=
  gradingDatum_eq_of_degs (funext fun a => by cases a <;> rfl)
    (funext fun a => funext fun b => by cases a <;> cases b <;> rfl)

/-- Membership in a grading along an equation of degrees. -/
theorem mem_of_degree_eq {M : Type*} {S : Type*} [SetLike S M] (𝒳 : ℤ → S) {a b : ℤ}
    (h : a = b) {x : M} (hx : x ∈ 𝒳 a) : x ∈ 𝒳 b := h ▸ hx

end Restrict

/-! ### The grading of the partial standardization at a cut with a spectator -/

section CutSpect

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {a r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + r) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (θ β : Multiset I) (E : AlgCat.{0} k) (hQ : KLRSymm Q)

/-- The submodules of the input of a partial standardization spanned by a grading by
subgroups. -/
abbrev cutSpectInputGrading (N : ModuleCat.{0} (cutSpectAlgebra Q Λ θ β E))
    (𝒩 : ℤ → AddSubgroup N) (m : ℤ) : Submodule k (CutSpectInput Q Λ θ β E N) :=
  Submodule.span k ((𝒩 m : Set N) : Set (CutSpectInput Q Λ θ β E N))

/-- **The grading of the partial standardization at a cut with a spectator**, by subgroups:
the grading `cutStdGrading` of the input. -/
def cutSpectGrading (N : ModuleCat.{0} (cutSpectAlgebra Q Λ θ β E)) (𝒩 : ℤ → AddSubgroup N)
    (n : ℤ) : AddSubgroup ((cutSpectFunctor Q Λ θ β E hQ).obj N) :=
  (cutStdGrading Λ G θ β (M := CutSpectInput Q Λ θ β E N)
    (cutSpectInputGrading Q Λ θ β E N 𝒩) n).toAddSubgroup

theorem mem_cutSpectGrading {N : ModuleCat.{0} (cutSpectAlgebra Q Λ θ β E)}
    {𝒩 : ℤ → AddSubgroup N} {n : ℤ} {z : (cutSpectFunctor Q Λ θ β E hQ).obj N} :
    z ∈ cutSpectGrading Q Λ G θ β E hQ N 𝒩 n ↔
      (show CutStandard Q Λ θ β (CutSpectInput Q Λ θ β E N) from z) ∈
        cutStdGrading Λ G θ β (M := CutSpectInput Q Λ θ β E N)
          (cutSpectInputGrading Q Λ θ β E N 𝒩) n := Iff.rfl

section Graded

variable {N : ModuleCat.{0} (cutSpectAlgebra Q Λ θ β E)} {𝒩 : ℤ → AddSubgroup N}
  (S : ℤ → Set E) (h1 : (1 : E) ∈ S 0)
  (hN : ∀ ⦃i₁ i₂ i' j : ℤ⦄ ⦃t : TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r) θ⦄
    ⦃l : TensorProductAlgebra k Q (Λ ∘ Fin.natAdd a) β⦄ ⦃e : E⦄ ⦃n : N⦄,
    t ∈ tensorProductGrade (cutPrefixGrading Λ G) θ i₁ →
    l ∈ tensorProductGrade (cutSuffixGrading Λ G) β i₂ → e ∈ S i' → n ∈ 𝒩 j →
    cutSpectTmul Q Λ θ β E (t ⊗ₜ[k] l) e • n ∈ 𝒩 (i₁ + i₂ + i' + j))

set_option hygiene false in
local notation "D𝒢" => tensorGrading (tensorProductGrade (cutPrefixGrading Λ G) θ)
  (tensorProductGrade (cutSuffixGrading Λ G) β)

include h1 hN in
/-- A grading on which the generators act by graded maps is closed under scalars. -/
theorem cutSpect_closure {j : ℤ} (c : k) {n : N} (hn : n ∈ 𝒩 j) : c • n ∈ 𝒩 j := by
  change algebraMap k (cutSpectAlgebra Q Λ θ β E) c • n ∈ 𝒩 j
  have h := hN (SetLike.algebraMap_mem_graded (tensorProductGrade (cutPrefixGrading Λ G) θ) c)
    (SetLike.GradedOne.one_mem (A := tensorProductGrade (cutSuffixGrading Λ G) β)) h1 hn
  rw [zero_add, zero_add, zero_add] at h
  exact h

include h1 hN in
/-- With a grading on which the generators act by graded maps, the spanned submodules are the
subgroups of the grading. -/
theorem mem_cutSpectInputGrading {m : ℤ} {n : CutSpectInput Q Λ θ β E N} :
    n ∈ cutSpectInputGrading Q Λ θ β E N 𝒩 m ↔ (show N from n) ∈ 𝒩 m := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact (𝒩 m).zero_mem
  | add x y _ _ hx hy => exact (𝒩 m).add_mem hx hy
  | smul c x _ hx => exact cutSpect_closure Q Λ G θ β E S h1 hN c hx

include h1 hN in
/-- The algebra of the two blocks acts on the graded input by graded maps. -/
theorem cutSpectInput_gradedSMul :
    SetLike.GradedSMul (D𝒢) (cutSpectInputGrading Q Λ θ β E N 𝒩) where
  smul_mem {i j x n} hx hn := by
    refine tensorGrading_map_mem _ _ (fun i => cutSpectInputGrading Q Λ θ β E N 𝒩 (i + j))
      ((LinearMap.applyₗ (R := k) n) ∘ₗ
        (Algebra.lsmul k k (CutSpectInput Q Λ θ β E N)).toLinearMap) (fun i₁ i₂ t l ht hl => ?_) hx
    rw [mem_cutSpectInputGrading Q Λ G θ β E S h1 hN] at hn ⊢
    have h := hN ht hl h1 hn
    rwa [add_zero] at h

include h1 hN in
/-- The spectator acts on the graded input by maps shifting degrees. -/
theorem cutSpectEnd_mem {i' j : ℤ} {e : E} (he : e ∈ S i') {n : CutSpectInput Q Λ θ β E N}
    (hn : n ∈ cutSpectInputGrading Q Λ θ β E N 𝒩 j) :
    cutSpectEnd Q Λ θ β E N e n ∈ cutSpectInputGrading Q Λ θ β E N 𝒩 (j + i') := by
  rw [mem_cutSpectInputGrading Q Λ G θ β E S h1 hN] at hn ⊢
  have h := hN (SetLike.GradedOne.one_mem (A := tensorProductGrade (cutPrefixGrading Λ G) θ))
    (SetLike.GradedOne.one_mem (A := tensorProductGrade (cutSuffixGrading Λ G) β)) he hn
  rw [zero_add, zero_add, add_comm] at h
  exact h

include h1 hN in
/-- **The generators `t ⊗ e` of `T^λ(θ + β) ⊗ E` act on the graded partial standardization
with a spectator by graded maps.** -/
theorem cutSpect_tmul_smul_mem {i i' j : ℤ} {t : TensorProductAlgebra k Q Λ (θ + β)}
    (ht : t ∈ tensorProductGrade G (θ + β) i) {e : E} (he : e ∈ S i')
    {z : (cutSpectFunctor Q Λ θ β E hQ).obj N} (hz : z ∈ cutSpectGrading Q Λ G θ β E hQ N 𝒩 j) :
    ((t ⊗ₜ[k] e : TensorProductAlgebra k Q Λ (θ + β) ⊗[k] E) • z) ∈
      cutSpectGrading Q Λ G θ β E hQ N 𝒩 (i + i' + j) := by
  change cutSpectStandardAction Q Λ θ β E N hQ (t ⊗ₜ e) z ∈
    cutStdGrading Λ G θ β (M := CutSpectInput Q Λ θ β E N)
      (cutSpectInputGrading Q Λ θ β E N 𝒩) (i + i' + j)
  rw [cutSpectStandardAction_tmul]
  have h2 := cutStandardMap_mem_cutStdGrading (G := G) (cutSpectEnd Q Λ θ β E N e) (p := i')
    (fun _ _ hx => cutSpectEnd_mem Q Λ G θ β E S h1 hN he hx) hz
  have h3 := cutStandardAction_mem_cutStdGrading hQ ht h2
  exact mem_of_degree_eq _ (by ring) h3

variable [h𝒩 : Decomposition 𝒩]

/-- The submodules of the input spanned by a grading form a grading. -/
@[instance_reducible] noncomputable def cutSpectInputDecomposition :
    Decomposition (cutSpectInputGrading Q Λ θ β E N 𝒩) :=
  let P : ℤ → Submodule k (CutSpectInput Q Λ θ β E N) := fun m =>
    { toAddSubmonoid := (𝒩 m).toAddSubmonoid
      smul_mem' := fun c _ hn => cutSpect_closure Q Λ G θ β E S h1 hN c hn }
  have heq : P = cutSpectInputGrading Q Λ θ β E N 𝒩 := funext fun _ => Submodule.ext fun _ =>
    (mem_cutSpectInputGrading Q Λ G θ β E S h1 hN).symm
  heq ▸ (⟨h𝒩.decompose', h𝒩.left_inv, h𝒩.right_inv⟩ : Decomposition P)

/-- **The grading of the partial standardization at a cut with a spectator is a grading.** -/
@[instance_reducible] noncomputable def cutSpectDecomposition :
    Decomposition (cutSpectGrading Q Λ G θ β E hQ N 𝒩) :=
  letI := cutSpectInputDecomposition Q Λ G θ β E S h1 hN
  letI := cutSpectInput_gradedSMul Q Λ G θ β E S h1 hN
  let h := cutStdDecomposition Λ G θ β (cutSpectInputGrading Q Λ θ β E N 𝒩)
  ⟨h.decompose', h.left_inv, h.right_inv⟩

end Graded

end CutSpect

/-! ### The grading of the standardization in stages -/

section Sing

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q) (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)

/-- The input of the inner stage of the standardization in stages. -/
abbrev singStageInput (n : ℕ) (Λ : Fin (n + 1) → I →₀ ℕ) (θ : Fin (n + 1) → Multiset I)
    (E : AlgCat.{0} k) (M : ModuleCat.{0} (singAlg Q (n + 1) Λ θ ⊗[k] E)) :
    ModuleCat.{0} (singAlg Q n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc) ⊗[k]
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E) : AlgCat.{0} k)) :=
  (ModuleCat.restrictScalars.{0} (singAssocIn Q n Λ θ E)).obj M

/-- The input of the last stage of the standardization in stages: the inner stage, as a module
over the algebra of the cut before the last red strand and the spectator. -/
abbrev singStageMid (n : ℕ) (Λ : Fin (n + 1) → I →₀ ℕ) (θ : Fin (n + 1) → Multiset I)
    (E : AlgCat.{0} k) (M : ModuleCat.{0} (singAlg Q (n + 1) Λ θ ⊗[k] E)) :
    ModuleCat.{0} (cutSpectAlgebra (a := n) (r := 1) Q Λ (singWeight n (θ ∘ Fin.castSucc))
      (θ (Fin.last n)) E) :=
  (ModuleCat.restrictScalars.{0} (singAssocOut Q n Λ θ E)).obj
    ((singStd Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E))).obj (singStageInput Q n Λ θ E M))

/-- **The grading of the standardization in stages**, by subgroups: at each stage, the grading
of the partial standardization at the cut before the last red strand of the graded inner
stage. -/
def singStdGrading : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (E : AlgCat.{0} k) → (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) →
    (ℤ → AddSubgroup M) → ℤ → AddSubgroup ((singStd Q hQ n Λ θ E).obj M)
  | 0, _, _, _, _, ℳ => ℳ
  | n + 1, Λ, θ, E, M, ℳ =>
    cutSpectGrading (a := n) (r := 1) Q Λ (stendhalGradingDatum Λ G d hd)
      (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E hQ (singStageMid Q hQ n Λ θ E M)
      (singStdGrading n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singStageInput Q n Λ θ E M) ℳ)

/-- Generators of the grading of the algebra of the singleton blocks: the pure tensors of
homogeneous elements of the factors. -/
def singAlgGen : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    ℤ → Set (singAlg Q n Λ θ)
  | 0, Λ, _ => fun i => {y | (show TensorProductAlgebra k Q Λ 0 from y) ∈
      tensorProductGrade (stendhalGradingDatum Λ G d hd) 0 i}
  | n + 1, Λ, θ => fun i => {y | ∃ (i₁ i₂ : ℤ)
      (x : singAlg Q n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)) (l : singLast Q Λ θ),
      i₁ + i₂ = i ∧ x ∈ singAlgGen n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc) i₁ ∧
      l ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.natAdd n) G d hd) (θ (Fin.last n)) i₂ ∧
      x ⊗ₜ[k] l = y}

/-- The unit is a generator of degree zero of the algebra of the singleton blocks. -/
theorem one_mem_singAlgGen : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (1 : singAlg Q n Λ θ) ∈ singAlgGen Q G d hd n Λ θ 0
  | 0, Λ, _ => (SetLike.GradedOne.one_mem
      (A := tensorProductGrade (stendhalGradingDatum Λ G d hd) (0 : Multiset I)) :
        (1 : TensorProductAlgebra k Q Λ 0) ∈ tensorProductGrade _ (0 : Multiset I) 0)
  | n + 1, Λ, θ => ⟨0, 0, 1, 1, rfl, one_mem_singAlgGen n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc),
      SetLike.GradedOne.one_mem (A := tensorProductGrade _ _), rfl⟩

/-- The generators of the spectator of the inner stage: pure tensors of homogeneous elements
of the last block and of generators of the spectator. -/
def singSpectGen (n : ℕ) (Λ : Fin (n + 1) → I →₀ ℕ) (θ : Fin (n + 1) → Multiset I)
    (E : AlgCat.{0} k) (S : ℤ → Set E) (i : ℤ) :
    Set (AlgCat.of k (singLast Q Λ θ ⊗[k] E) : AlgCat.{0} k) :=
  {y | ∃ (i₂ i₃ : ℤ) (l : singLast Q Λ θ) (e : E), i₂ + i₃ = i ∧
    l ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.natAdd n) G d hd) (θ (Fin.last n)) i₂ ∧
    e ∈ S i₃ ∧ l ⊗ₜ[k] e = y}

theorem one_mem_singSpectGen (n : ℕ) (Λ : Fin (n + 1) → I →₀ ℕ) (θ : Fin (n + 1) → Multiset I)
    (E : AlgCat.{0} k) {S : ℤ → Set E} (h1 : (1 : E) ∈ S 0) :
    (1 : (AlgCat.of k (singLast Q Λ θ ⊗[k] E) : AlgCat.{0} k)) ∈
      singSpectGen Q G d hd n Λ θ E S 0 :=
  ⟨0, 0, 1, 1, rfl, SetLike.GradedOne.one_mem (A := tensorProductGrade _ _), h1, rfl⟩

/-- **The generators of the algebra of the singleton blocks and of the spectator act on a graded
module by graded maps.** -/
def IsGradedSing (n : ℕ) (Λ : Fin n → I →₀ ℕ) (θ : Fin n → Multiset I) (E : AlgCat.{0} k)
    (S : ℤ → Set E) (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) (ℳ : ℤ → AddSubgroup M) :
    Prop :=
  ∀ ⦃i i' j : ℤ⦄ ⦃x : singAlg Q n Λ θ⦄ ⦃e : E⦄ ⦃m : M⦄, x ∈ singAlgGen Q G d hd n Λ θ i →
    e ∈ S i' → m ∈ ℳ j → ((x ⊗ₜ[k] e : singAlg Q n Λ θ ⊗[k] E) • m) ∈ ℳ (i + i' + j)

/-- The input of the inner stage is graded for the generators of the inner spectator. -/
theorem isGradedSing_singStageInput (n : ℕ) (Λ : Fin (n + 1) → I →₀ ℕ)
    (θ : Fin (n + 1) → Multiset I)
    (E : AlgCat.{0} k) (S : ℤ → Set E) (M : ModuleCat.{0} (singAlg Q (n + 1) Λ θ ⊗[k] E))
    (ℳ : ℤ → AddSubgroup M) (hM : IsGradedSing Q G d hd (n + 1) Λ θ E S M ℳ) :
    IsGradedSing Q G d hd n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singSpectGen Q G d hd n Λ θ E S)
      (singStageInput Q n Λ θ E M) ℳ := by
  intro i i' j x e' m hx he' hm
  obtain ⟨i₂, i₃, l, e, rfl, hl, he, rfl⟩ := he'
  have h := hM ⟨i, i₂, x, l, rfl, hx, hl, rfl⟩ he hm
  exact mem_of_degree_eq ℳ (by ring) h

/-- **The generators `t ⊗ e` of `T^λ(θ_1 + ⋯ + θ_n) ⊗ E` act on the graded standardization in
stages by graded maps**, if the generators of the singleton blocks and of the spectator act on
the input by graded maps. -/
theorem singStd_tmul_smul_mem : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (E : AlgCat.{0} k) → (S : ℤ → Set E) → (h1 : (1 : E) ∈ S 0) →
    (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) → (ℳ : ℤ → AddSubgroup M) →
    IsGradedSing Q G d hd n Λ θ E S M ℳ →
    ∀ ⦃i i' j : ℤ⦄ ⦃t : TensorProductAlgebra k Q Λ (singWeight n θ)⦄ ⦃e : E⦄
      ⦃z : (singStd Q hQ n Λ θ E).obj M⦄,
      t ∈ tensorProductGrade (stendhalGradingDatum Λ G d hd) (singWeight n θ) i → e ∈ S i' →
      z ∈ singStdGrading Q hQ G d hd n Λ θ E M ℳ j →
      ((t ⊗ₜ[k] e : TensorProductAlgebra k Q Λ (singWeight n θ) ⊗[k] E) • z) ∈
        singStdGrading Q hQ G d hd n Λ θ E M ℳ (i + i' + j)
  | 0, _, _, _, _, _, _, _, hM => fun _ _ _ _ _ _ ht he hz => hM ht he hz
  | n + 1, Λ, θ, E, S, h1, M, ℳ, hM => fun _ _ _ _ _ _ ht he hz =>
    cutSpect_tmul_smul_mem (a := n) (r := 1) Q Λ (stendhalGradingDatum Λ G d hd)
      (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E hQ S h1
      (fun i₁ i₂ i' j t l e m ht hl he hm => by
        have ht' := tensorProductGrade_mem_of_eq
          (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.castAdd_injective n 1) G d hd) ht
        have hl' := tensorProductGrade_mem_of_eq
          (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.natAdd_injective 1 n) G d hd) hl
        have h := singStd_tmul_smul_mem n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
          (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singSpectGen Q G d hd n Λ θ E S)
          (one_mem_singSpectGen Q G d hd n Λ θ E h1) (singStageInput Q n Λ θ E M) ℳ
          (isGradedSing_singStageInput Q G d hd n Λ θ E S M ℳ hM) ht'
          (⟨i₂, i', l, e, rfl, hl', he, rfl⟩ : (l ⊗ₜ[k] e : (AlgCat.of k (singLast Q Λ θ ⊗[k] E) :
            AlgCat.{0} k)) ∈ singSpectGen Q G d hd n Λ θ E S (i₂ + i')) hm
        exact mem_of_degree_eq _ (by ring) h)
      ht he hz

/-- The input of the last stage is graded for the generators of the cut before the last red
strand and of the spectator. -/
theorem singStageMid_tmul_smul_mem (n : ℕ) (Λ : Fin (n + 1) → I →₀ ℕ) (θ : Fin (n + 1) → Multiset I)
    (E : AlgCat.{0} k) (S : ℤ → Set E) (h1 : (1 : E) ∈ S 0)
    (M : ModuleCat.{0} (singAlg Q (n + 1) Λ θ ⊗[k] E)) (ℳ : ℤ → AddSubgroup M)
    (hM : IsGradedSing Q G d hd (n + 1) Λ θ E S M ℳ) ⦃i₁ i₂ i' j : ℤ⦄
    ⦃t : TensorProductAlgebra k Q (Λ ∘ Fin.castAdd 1) (singWeight n (θ ∘ Fin.castSucc))⦄
    ⦃l : TensorProductAlgebra k Q (Λ ∘ Fin.natAdd n) (θ (Fin.last n))⦄ ⦃e : E⦄
    ⦃m : singStageMid Q hQ n Λ θ E M⦄
    (ht : t ∈ tensorProductGrade (cutPrefixGrading Λ (stendhalGradingDatum Λ G d hd))
      (singWeight n (θ ∘ Fin.castSucc)) i₁)
    (hl : l ∈ tensorProductGrade (cutSuffixGrading Λ (stendhalGradingDatum Λ G d hd))
      (θ (Fin.last n)) i₂) (he : e ∈ S i')
    (hm : m ∈ singStdGrading Q hQ G d hd n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singStageInput Q n Λ θ E M) ℳ j) :
    cutSpectTmul Q Λ (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E (t ⊗ₜ[k] l) e • m ∈
      singStdGrading Q hQ G d hd n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singStageInput Q n Λ θ E M) ℳ
        (i₁ + i₂ + i' + j) := by
  have ht' := tensorProductGrade_mem_of_eq
    (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.castAdd_injective n 1) G d hd) ht
  have hl' := tensorProductGrade_mem_of_eq
    (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.natAdd_injective 1 n) G d hd) hl
  have h := singStd_tmul_smul_mem Q hQ G d hd n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
    (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singSpectGen Q G d hd n Λ θ E S)
    (one_mem_singSpectGen Q G d hd n Λ θ E h1) (singStageInput Q n Λ θ E M) ℳ
    (isGradedSing_singStageInput Q G d hd n Λ θ E S M ℳ hM) ht'
    (⟨i₂, i', l, e, rfl, hl', he, rfl⟩ : (l ⊗ₜ[k] e : (AlgCat.of k (singLast Q Λ θ ⊗[k] E) :
      AlgCat.{0} k)) ∈ singSpectGen Q G d hd n Λ θ E S (i₂ + i')) hm
  exact mem_of_degree_eq _ (by ring) h

/-- **The grading of the standardization in stages is a grading**, if the generators of the
singleton blocks and of the spectator act on the graded input by graded maps. -/
@[instance_reducible] noncomputable def singStdDecomposition : (n : ℕ) →
    (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) → (E : AlgCat.{0} k) → (S : ℤ → Set E) →
    (h1 : (1 : E) ∈ S 0) → (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) →
    (ℳ : ℤ → AddSubgroup M) → [Decomposition ℳ] → IsGradedSing Q G d hd n Λ θ E S M ℳ →
    Decomposition (singStdGrading Q hQ G d hd n Λ θ E M ℳ)
  | 0, _, _, _, _, _, _, _, h, _ => h
  | n + 1, Λ, θ, E, S, h1, M, ℳ, _, hM =>
    letI := singStdDecomposition n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singSpectGen Q G d hd n Λ θ E S)
      (one_mem_singSpectGen Q G d hd n Λ θ E h1) (singStageInput Q n Λ θ E M) ℳ
      (isGradedSing_singStageInput Q G d hd n Λ θ E S M ℳ hM)
    cutSpectDecomposition (a := n) (r := 1) Q Λ (stendhalGradingDatum Λ G d hd)
      (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E hQ S h1
      (singStageMid_tmul_smul_mem Q hQ G d hd n Λ θ E S h1 M ℳ hM)

end Sing

/-! ### The standardizations of the two blocks at a cut -/

section Outer

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q) (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  (j r : ℕ) (Λ : Fin (j + r) → I →₀ ℕ) (θ : Fin (j + r) → Multiset I) (E : AlgCat.{0} k)
  (S : ℤ → Set E)

/-- The generators of the spectator of the first stage of `singOuter`: pure tensors of
generators of the singleton blocks of the second block and of the spectator. -/
def singOuterGen₁ (i : ℤ) :
    Set (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
      AlgCat.{0} k) :=
  {y | ∃ (i₁ i₂ : ℤ) (x : singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)) (e : E),
    i₁ + i₂ = i ∧ x ∈ singAlgGen Q G d hd r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) i₁ ∧
    e ∈ S i₂ ∧ x ⊗ₜ[k] e = y}

/-- The generators of the spectator of the second stage of `singOuter`: pure tensors of
homogeneous elements of the standardized first block and of generators of the spectator. -/
def singOuterGen₂ (i : ℤ) :
    Set (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
      (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E) : AlgCat.{0} k) :=
  {y | ∃ (i₁ i₂ : ℤ) (t : TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
      (singWeight j (θ ∘ Fin.castAdd r))) (e : E), i₁ + i₂ = i ∧
    t ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.castAdd r) G d hd)
      (singWeight j (θ ∘ Fin.castAdd r)) i₁ ∧ e ∈ S i₂ ∧ t ⊗ₜ[k] e = y}

variable {S} in
theorem one_mem_singOuterGen₁ (h1 : (1 : E) ∈ S 0) :
    (1 : (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
      AlgCat.{0} k)) ∈ singOuterGen₁ Q G d hd j r Λ θ E S 0 :=
  ⟨0, 0, 1, 1, rfl, one_mem_singAlgGen Q G d hd r _ _, h1, rfl⟩

variable {S} in
theorem one_mem_singOuterGen₂ (h1 : (1 : E) ∈ S 0) :
    (1 : (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
      (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E) : AlgCat.{0} k)) ∈
        singOuterGen₂ Q G d hd j r Λ θ E S 0 :=
  ⟨0, 0, 1, 1, rfl, SetLike.GradedOne.one_mem (A := tensorProductGrade _ _), h1, rfl⟩

/-- The output of the first stage of `singOuter`, as a module over the second block and the
standardized first block. -/
abbrev singOuterW (M : ModuleCat.{0} (singAlg Q j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) ⊗[k]
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
        AlgCat.{0} k))) :
    ModuleCat.{0} (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k]
      (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
        (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E) : AlgCat.{0} k)) :=
  (ModuleCat.restrictScalars.{0} (Algebra.TensorProduct.leftComm k
      (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j))
      (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r) (singWeight j (θ ∘ Fin.castAdd r)))
      E).toAlgHom.toRingHom).obj
    ((singStd Q hQ j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E))).obj M)

/-- **The grading of the standardizations of the two blocks at a cut** (`singOuter`): the
grading of the standardization in stages of the second block of the graded standardization in
stages of the first block. -/
def singOuterGrading
    (M : ModuleCat.{0} (singAlg Q j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) ⊗[k]
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
        AlgCat.{0} k)))
    (ℳ : ℤ → AddSubgroup M) : ℤ → AddSubgroup ((singOuter Q hQ j r Λ θ E).obj M) :=
  singStdGrading Q hQ G d hd r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)
    (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
      (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E)) (singOuterW Q hQ j r Λ θ E M)
    (singStdGrading Q hQ G d hd j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E)) M ℳ)

variable {S} (h1 : (1 : E) ∈ S 0)
  (M : ModuleCat.{0} (singAlg Q j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) ⊗[k]
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
        AlgCat.{0} k)))
  (ℳ : ℤ → AddSubgroup M)
  (hM : IsGradedSing Q G d hd j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
    (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E))
    (singOuterGen₁ Q G d hd j r Λ θ E S) M ℳ)

include h1 hM in
/-- The output of the first stage is graded for the generators of the second stage. -/
theorem isGradedSing_singOuterW :
    IsGradedSing Q G d hd r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)
      (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
        (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E)) (singOuterGen₂ Q G d hd j r Λ θ E S)
      (singOuterW Q hQ j r Λ θ E M)
      (singStdGrading Q hQ G d hd j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
        (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E)) M ℳ) := by
  intro i i' j' x e₂ m hx he₂ hm
  obtain ⟨i₁, i₂, t, e, rfl, ht, he, rfl⟩ := he₂
  have h := singStd_tmul_smul_mem Q hQ G d hd j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
    (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E))
    (singOuterGen₁ Q G d hd j r Λ θ E S) (one_mem_singOuterGen₁ Q G d hd j r Λ θ E h1) M ℳ hM ht
    (⟨i, i₂, x, e, rfl, hx, he, rfl⟩ : (x ⊗ₜ[k] e : (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j)
      (θ ∘ Fin.natAdd j) ⊗[k] E) : AlgCat.{0} k)) ∈ singOuterGen₁ Q G d hd j r Λ θ E S (i + i₂))
    hm
  exact mem_of_degree_eq _ (by ring) h

include h1 hM in
/-- **The generators of the two blocks and of the spectator act on the graded standardizations
of the two blocks by graded maps.** -/
theorem singOuter_tmul_smul_mem {i₁ i₂ i' j' : ℤ}
    {t : TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r) (singWeight j (θ ∘ Fin.castAdd r))}
    {l : TensorProductAlgebra k Q (Λ ∘ Fin.natAdd j) (singWeight r (θ ∘ Fin.natAdd j))} {e : E}
    {y : (singOuter Q hQ j r Λ θ E).obj M}
    (ht : t ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.castAdd r) G d hd)
      (singWeight j (θ ∘ Fin.castAdd r)) i₁)
    (hl : l ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.natAdd j) G d hd)
      (singWeight r (θ ∘ Fin.natAdd j)) i₂) (he : e ∈ S i')
    (hy : y ∈ singOuterGrading Q hQ G d hd j r Λ θ E M ℳ j') :
    cutSpectTmul Q Λ (singWeight j (θ ∘ Fin.castAdd r)) (singWeight r (θ ∘ Fin.natAdd j)) E
        (t ⊗ₜ[k] l) e • y ∈ singOuterGrading Q hQ G d hd j r Λ θ E M ℳ (i₁ + i₂ + i' + j') := by
  have h := singStd_tmul_smul_mem Q hQ G d hd r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)
    (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
      (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E)) (singOuterGen₂ Q G d hd j r Λ θ E S)
    (one_mem_singOuterGen₂ Q G d hd j r Λ θ E h1) (singOuterW Q hQ j r Λ θ E M) _
    (isGradedSing_singOuterW Q hQ G d hd j r Λ θ E h1 M ℳ hM) hl
    (⟨i₁, i', t, e, rfl, ht, he, rfl⟩ : (t ⊗ₜ[k] e : (AlgCat.of k (TensorProductAlgebra k Q
      (Λ ∘ Fin.castAdd r) (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E) : AlgCat.{0} k)) ∈
        singOuterGen₂ Q G d hd j r Λ θ E S (i₁ + i')) hy
  exact mem_of_degree_eq _ (by ring) h

/-- **The grading of the standardizations of the two blocks at a cut is a grading.** -/
@[instance_reducible] noncomputable def singOuterDecomposition [Decomposition ℳ] :
    Decomposition (singOuterGrading Q hQ G d hd j r Λ θ E M ℳ) :=
  letI := singStdDecomposition Q hQ G d hd j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
    (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E))
    (singOuterGen₁ Q G d hd j r Λ θ E S) (one_mem_singOuterGen₁ Q G d hd j r Λ θ E h1) M ℳ hM
  singStdDecomposition Q hQ G d hd r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)
    (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r)
      (singWeight j (θ ∘ Fin.castAdd r)) ⊗[k] E)) (singOuterGen₂ Q G d hd j r Λ θ E S)
    (one_mem_singOuterGen₂ Q G d hd j r Λ θ E h1) (singOuterW Q hQ j r Λ θ E M) _
    (isGradedSing_singOuterW Q hQ G d hd j r Λ θ E h1 M ℳ hM)

end Outer

/-! ### The standardizations of the first and the last block of `S_+` -/

namespace CupCap

section PlusOuter

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q) (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ) (j : ℕ) (hj : j ≤ ℓ) (β : Multiset I)
  (θh : Fin j → Multiset I) (θt : Fin (ℓ - j) → Multiset I)

set_option hygiene false in
local notation "Hd" => TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) (singWeight j θh)
set_option hygiene false in
local notation "Tl" => TensorProductAlgebra k Q (plusTailLabels Λ j hj) (singWeight (ℓ - j) θt)
set_option hygiene false in
local notation "Cp" => TensorProductAlgebra k Q Λc β
set_option hygiene false in
local notation "St" => singAlg Q (ℓ - j) (plusTailLabels Λ j hj) θt

/-- The generators of the spectator `T^{μ μ*}(β) ⊗ (T^{λ_{j+1}} ⊗ ⋯ ⊗ T^{λ_ℓ})` of the first
stage of `plusOuterStd`. -/
def plusOuterGen₁ (i : ℤ) : Set (AlgCat.of k (Cp ⊗[k] St) : AlgCat.{0} k) :=
  {y | ∃ (i₁ i₂ : ℤ) (c : Cp) (x : St), i₁ + i₂ = i ∧
    c ∈ tensorProductGrade (stendhalGradingDatum Λc G d hd) β i₁ ∧
    x ∈ singAlgGen Q G d hd (ℓ - j) (plusTailLabels Λ j hj) θt i₂ ∧ c ⊗ₜ[k] x = y}

/-- The generators of the spectator `T^{λ_1…λ_j} ⊗ T^{μ μ*}(β)` of the second stage of
`plusOuterStd`. -/
def plusOuterGen₂ (i : ℤ) : Set (AlgCat.of k (Hd ⊗[k] Cp) : AlgCat.{0} k) :=
  {y | ∃ (i₁ i₂ : ℤ) (h : Hd) (c : Cp), i₁ + i₂ = i ∧
    h ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.castLE hj) G d hd) (singWeight j θh) i₁ ∧
    c ∈ tensorProductGrade (stendhalGradingDatum Λc G d hd) β i₂ ∧ h ⊗ₜ[k] c = y}

theorem one_mem_plusOuterGen₁ :
    (1 : (AlgCat.of k (Cp ⊗[k] St) : AlgCat.{0} k)) ∈ plusOuterGen₁ Q G d hd Λ Λc j hj β θt 0 :=
  ⟨0, 0, 1, 1, rfl, SetLike.GradedOne.one_mem (A := tensorProductGrade _ _),
    one_mem_singAlgGen Q G d hd _ _ _, rfl⟩

theorem one_mem_plusOuterGen₂ :
    (1 : (AlgCat.of k (Hd ⊗[k] Cp) : AlgCat.{0} k)) ∈ plusOuterGen₂ Q G d hd Λ Λc j hj β θh 0 :=
  ⟨0, 0, 1, 1, rfl, SetLike.GradedOne.one_mem (A := tensorProductGrade _ _),
    SetLike.GradedOne.one_mem (A := tensorProductGrade _ _), rfl⟩

/-- The output of the first stage of `plusOuterStd`, as a module over the singleton blocks of
the last block and the spectator of the second stage. -/
abbrev plusOuterW (M : ModuleCat.{0} (plusSingAlg Q Λ Λc j hj β θh θt)) :
    ModuleCat.{0} (St ⊗[k] (AlgCat.of k (Hd ⊗[k] Cp) : AlgCat.{0} k)) :=
  (ModuleCat.restrictScalars.{0} (show St ⊗[k] (AlgCat.of k (Hd ⊗[k] Cp) : AlgCat.{0} k) →+*
        Hd ⊗[k] (AlgCat.of k (Cp ⊗[k] St) : AlgCat.{0} k) from
      (tensorRotate (k := k) St Hd Cp).toAlgHom.toRingHom)).obj
    ((singStd Q hQ j (Λ ∘ Fin.castLE hj) θh (AlgCat.of k (Cp ⊗[k] St))).obj M)

/-- **The grading of the standardizations of the first and the last block of `S_+`**
(`plusOuterStd`). -/
def plusOuterGrading (M : ModuleCat.{0} (plusSingAlg Q Λ Λc j hj β θh θt))
    (ℳ : ℤ → AddSubgroup M) : ℤ → AddSubgroup ((plusOuterStd Q hQ Λ Λc j hj β θh θt).obj M) :=
  singStdGrading Q hQ G d hd (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k (Hd ⊗[k] Cp))
    (plusOuterW Q hQ Λ Λc j hj β θh θt M)
    (singStdGrading Q hQ G d hd j (Λ ∘ Fin.castLE hj) θh (AlgCat.of k (Cp ⊗[k] St)) M ℳ)

variable (M : ModuleCat.{0} (plusSingAlg Q Λ Λc j hj β θh θt)) (ℳ : ℤ → AddSubgroup M)
  (hM : IsGradedSing Q G d hd j (Λ ∘ Fin.castLE hj) θh (AlgCat.of k (Cp ⊗[k] St))
    (plusOuterGen₁ Q G d hd Λ Λc j hj β θt) M ℳ)

include hM in
/-- The output of the first stage is graded for the generators of the second stage. -/
theorem isGradedSing_plusOuterW :
    IsGradedSing Q G d hd (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k (Hd ⊗[k] Cp))
      (plusOuterGen₂ Q G d hd Λ Λc j hj β θh) (plusOuterW Q hQ Λ Λc j hj β θh θt M)
      (singStdGrading Q hQ G d hd j (Λ ∘ Fin.castLE hj) θh (AlgCat.of k (Cp ⊗[k] St)) M ℳ) := by
  intro i i' j' x e₂ m hx he₂ hm
  obtain ⟨i₁, i₂, h, c, rfl, hh, hc, rfl⟩ := he₂
  have H := singStd_tmul_smul_mem Q hQ G d hd j (Λ ∘ Fin.castLE hj) θh
    (AlgCat.of k (Cp ⊗[k] St)) (plusOuterGen₁ Q G d hd Λ Λc j hj β θt)
    (one_mem_plusOuterGen₁ Q G d hd Λ Λc j hj β θt) M ℳ hM hh
    (⟨i₂, i, c, x, rfl, hc, hx, rfl⟩ : (c ⊗ₜ[k] x : (AlgCat.of k (Cp ⊗[k] St) : AlgCat.{0} k)) ∈
      plusOuterGen₁ Q G d hd Λ Λc j hj β θt (i₂ + i)) hm
  exact mem_of_degree_eq _ (by ring) H

include hM in
/-- **The generators of the three blocks act on the graded standardizations of the first and
the last block of `S_+` by graded maps.** -/
theorem plusOuter_tmul_smul_mem {i₁ i₂ i₃ j' : ℤ} {h : Hd} {c : Cp} {t : Tl}
    {y : (plusOuterStd Q hQ Λ Λc j hj β θh θt).obj M}
    (hh : h ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.castLE hj) G d hd)
      (singWeight j θh) i₁)
    (hc : c ∈ tensorProductGrade (stendhalGradingDatum Λc G d hd) β i₂)
    (ht : t ∈ tensorProductGrade (stendhalGradingDatum (plusTailLabels Λ j hj) G d hd)
      (singWeight (ℓ - j) θt) i₃)
    (hy : y ∈ plusOuterGrading Q hQ G d hd Λ Λc j hj β θh θt M ℳ j') :
    ((h ⊗ₜ[k] (c ⊗ₜ[k] t) : PlusFactorAlgebra Q Λ Λc j hj (singWeight j θh) β
        (singWeight (ℓ - j) θt)) • y) ∈
      plusOuterGrading Q hQ G d hd Λ Λc j hj β θh θt M ℳ (i₁ + i₂ + i₃ + j') := by
  have H := singStd_tmul_smul_mem Q hQ G d hd (ℓ - j) (plusTailLabels Λ j hj) θt
    (AlgCat.of k (Hd ⊗[k] Cp)) (plusOuterGen₂ Q G d hd Λ Λc j hj β θh)
    (one_mem_plusOuterGen₂ Q G d hd Λ Λc j hj β θh) (plusOuterW Q hQ Λ Λc j hj β θh θt M) _
    (isGradedSing_plusOuterW Q hQ G d hd Λ Λc j hj β θh θt M ℳ hM) ht
    (⟨i₁, i₂, h, c, rfl, hh, hc, rfl⟩ : (h ⊗ₜ[k] c : (AlgCat.of k (Hd ⊗[k] Cp) : AlgCat.{0} k)) ∈
      plusOuterGen₂ Q G d hd Λ Λc j hj β θh (i₁ + i₂)) hy
  exact mem_of_degree_eq _ (by ring) H

/-- **The grading of the standardizations of the first and the last block of `S_+` is a
grading.** -/
@[instance_reducible] noncomputable def plusOuterDecomposition [Decomposition ℳ] :
    Decomposition (plusOuterGrading Q hQ G d hd Λ Λc j hj β θh θt M ℳ) :=
  letI := singStdDecomposition Q hQ G d hd j (Λ ∘ Fin.castLE hj) θh (AlgCat.of k (Cp ⊗[k] St))
    (plusOuterGen₁ Q G d hd Λ Λc j hj β θt) (one_mem_plusOuterGen₁ Q G d hd Λ Λc j hj β θt) M ℳ hM
  singStdDecomposition Q hQ G d hd (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k (Hd ⊗[k] Cp))
    (plusOuterGen₂ Q G d hd Λ Λc j hj β θh) (one_mem_plusOuterGen₂ Q G d hd Λ Λc j hj β θh)
    (plusOuterW Q hQ Λ Λc j hj β θh θt M) _
    (isGradedSing_plusOuterW Q hQ G d hd Λ Λc j hj β θh θt M ℳ hM)

end PlusOuter

end CupCap

end Categorification.Stendhal
