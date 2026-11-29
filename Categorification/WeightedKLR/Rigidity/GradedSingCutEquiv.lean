/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedSingStd
import Categorification.WeightedKLR.Rigidity.SingCutEquivUnit
import Categorification.WeightedKLR.Rigidity.GradedBlocksStandardMap

/-!
# The splitting of the graded standardization with singleton blocks at a cut

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
standardization functor of Definition 5.4) with the grading of §5, as used in §7.3 (proof of
Lemma 7.19, where the standardization with singleton blocks is computed in stages).

The grading of a partial standardization at a cut is spanned by the elements `t • 𝟙(n)` with `t`
homogeneous in `T^λ(θ + β)` and `n` homogeneous, so an additive map raising the degrees of these
elements by `p` raises all degrees by `p` (`cutStandard_addHom_mem_grade`). Homogeneous elements
of the two blocks act on the unit through homogeneous elements of `T^λ(θ + β)`
(`cutInputMap_grade_lift`, `cutSpectUnit_cutInputMap_smul`), so the same holds for the
standardization in stages with the elements `(t ⊗ e) • 𝟙(m)` and its iterated unit
(`singStd_addHom_mem_grade`); the iterated unit is degree-preserving (`singStdUnit_mem_grade`).

The splitting `singSplit` of the singleton blocks at a cut is graded (`isGradedSing_singSplit`),
and the comparison `singCutEquiv` of the standardization in stages of all red strands with the
partial standardization at the cut of the standardizations of the two blocks is
degree-preserving (`singCutEquiv_mem_grade`), since it is intertwining and takes the iterated
unit to the unit (`singCutEquiv_unit`).

## Main results

* `Stendhal.cutStandard_addHom_mem_grade`, `Stendhal.singStd_addHom_mem_grade`: additive maps
  out of graded partial standardizations and graded standardizations in stages.
* `Stendhal.singStdUnit_mem_grade`: the iterated unit is degree-preserving.
* `Stendhal.isGradedSing_singSplit`: the splitting of the singleton blocks is graded.
* `Stendhal.singCutEquiv_mem_grade`: `singCutEquiv` is degree-preserving.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Categorification.Stendhal
open CategoryTheory KLR KLRAlgebra TypeA Categorification.Graded DirectSum
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower
attribute [local instance high] CommRing.toCommSemiring

section Gen

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ}
  {G : GradingDatum (stendhalQ Q Λ)} {θ β : Multiset I}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (cutFactorAlgebra Q Λ θ β) M]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) M]

/-- **Additive maps out of the graded partial standardization at a cut.** An additive map that
raises the degrees of the elements `t • 𝟙(n)` (with `t` homogeneous in `T^λ(θ + β)` and `n`
homogeneous) by `p` raises all degrees by `p`. -/
theorem cutStandard_addHom_mem_grade (hsym : KLRSymm Q) {X : Type*} [AddCommGroup X]
    (𝒳 : ℤ → AddSubgroup X) {ℳ : ℤ → Submodule k M} (ψ : CutStandard Q Λ θ β M →+ X)
    {p : ℤ} (hψ : ∀ ⦃i j : ℤ⦄ ⦃t : TensorProductAlgebra k Q Λ (θ + β)⦄ ⦃n : M⦄,
      t ∈ tensorProductGrade G (θ + β) i → n ∈ ℳ j →
        ψ (cutStandardAction Q Λ θ β M hsym t (cutStandardUnit Q Λ θ β M n)) ∈ 𝒳 (i + j + p))
    {d : ℤ} {z : CutStandard Q Λ θ β M} (hz : z ∈ cutStdGrading Λ G θ β ℳ d) :
    ψ z ∈ 𝒳 (d + p) := by
  let gen : ℤ → Set (CutStandard Q Λ θ β M) := fun e =>
    {y | ∃ (i j : ℤ) (t : TensorProductAlgebra k Q Λ (θ + β)) (n : M), i + j = e ∧
      t ∈ tensorProductGrade G (θ + β) i ∧ n ∈ ℳ j ∧
      cutStandardAction Q Λ θ β M hsym t (cutStandardUnit Q Λ θ β M n) = y}
  have hspan := cutStandard_map_mem_grade (G := G) hsym (fun e => Submodule.span k (gen e))
    LinearMap.id (p := 0) (fun i j t n ht hn =>
      Submodule.subset_span ⟨i, j, t, n, (add_zero _).symm, ht, hn, rfl⟩) hz
  rw [add_zero] at hspan
  change z ∈ Submodule.span k (gen d) at hspan
  clear hz
  suffices h : ∀ c : k, ψ (c • z) ∈ 𝒳 (d + p) by simpa using h 1
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, t, n, rfl, ht, hn, rfl⟩ := hy
    intro c
    rw [← LinearMap.map_smul, ← LinearMap.map_smul]
    exact hψ ht ((ℳ j).smul_mem c hn)
  | zero => intro c; rw [smul_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact add_mem (hx c) (hy c)
  | smul c' x _ hx => intro c; rw [smul_smul]; exact hx _

/-- **Homogeneous pure tensors of the two blocks lift to homogeneous affine elements.** -/
theorem cutInputMap_grade_lift {i₁ i₂ : ℤ} {t : TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r) θ}
    {l : TensorProductAlgebra k Q (Λ ∘ Fin.natAdd a) β}
    (ht : t ∈ tensorProductGrade (cutPrefixGrading Λ G) θ i₁)
    (hl : l ∈ tensorProductGrade (cutSuffixGrading Λ G) β i₂) :
    ∃ z ∈ tensorGrading (G.grade α) (G.grade δ) (i₁ + i₂),
      cutInputMap Q Λ θ β z = (t ⊗ₜ[k] l : cutFactorAlgebra Q Λ θ β) := by
  obtain ⟨z₁, hz₁, rfl⟩ := redSubfamilyProjection_grade_lift Λ (Fin.castAdd r)
    (Fin.castAdd_injective a r) G θ ht
  obtain ⟨z₂, hz₂, rfl⟩ := redSubfamilyProjection_grade_lift Λ (Fin.natAdd a)
    (Fin.natAdd_injective r a) G β hl
  exact ⟨z₁ ⊗ₜ[k] z₂, tmul_mem_tensorGrading hz₁ hz₂, rfl⟩

/-- The unit intertwines the action of the affine algebra of the two blocks. -/
theorem cutStandardUnit_cutInputMap_smul (hsym : KLRSymm Q) (z : TensorKLR (stendhalQ Q Λ) α δ)
    (n : M) :
    cutStandardUnit Q Λ θ β M (cutInputMap Q Λ θ β z • n) =
      cutStandardAction Q Λ θ β M hsym
        (cutAffineMap Q Λ θ β (concat (stendhalQ Q Λ) _ _ z)) (cutStandardUnit Q Λ θ β M n) := by
  rw [cutAffineMap_apply, cutStandardAction_concat_unit]

end Gen

section SpectGen

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {a r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (hQ : KLRSymm Q) {Λ : Fin (a + r) → I →₀ ℕ}
  {G : GradingDatum (stendhalQ Q Λ)} {θ β : Multiset I} {E : AlgCat.{0} k}

/-- The affine algebra of the two blocks and the spectator act on the unit of the partial
standardization with a spectator through `T^λ(θ + β) ⊗ E`. -/
theorem cutSpectUnit_cutInputMap_smul (N : ModuleCat.{0} (cutSpectAlgebra Q Λ θ β E))
    (z : TensorKLR (stendhalQ Q Λ) α δ) {D : cutFactorAlgebra Q Λ θ β}
    (hz : cutInputMap Q Λ θ β z = D) (t₀ : TensorProductAlgebra k Q Λ (θ + β)) (e : E)
    (y : N) :
    cutStandardAction Q Λ θ β (CutSpectInput Q Λ θ β E N) hQ t₀
        (cutSpectUnit Q hQ Λ θ β E N (cutSpectTmul Q Λ θ β E D e • y)) =
      cutSpectStandardAction Q Λ θ β E N hQ
        ((t₀ * cutAffineMap Q Λ θ β (concat (stendhalQ Q Λ) _ _ z)) ⊗ₜ[k] e)
        (cutSpectUnit Q hQ Λ θ β E N y) := by
  subst hz
  have hy : cutSpectTmul Q Λ θ β E (cutInputMap Q Λ θ β z) e • y =
      cutSpectTmul Q Λ θ β E (cutInputMap Q Λ θ β z) 1 • cutSpectTmul Q Λ θ β E 1 e • y := by
    rw [← mul_smul, cutSpectTmul_mul, mul_one, one_mul]
  rw [cutSpectStandardAction_tmul, map_mul, Module.End.mul_apply]
  refine congrArg (cutStandardAction Q Λ θ β (CutSpectInput Q Λ θ β E N) hQ t₀) ?_
  refine (congrArg (cutSpectUnit Q hQ Λ θ β E N) hy).trans ?_
  exact cutStandardUnit_cutInputMap_smul (M := CutSpectInput Q Λ θ β E N) hQ z
    (cutSpectEnd Q Λ θ β E N e y)

end SpectGen

section Sing

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q) (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)

/-- **Additive maps out of the graded standardization in stages.** If the generators of the
singleton blocks and of the spectator act on the input by graded maps, an additive map that
raises the degrees of the elements `(t ⊗ e) • 𝟙(m)` (with `t` homogeneous in
`T^λ(θ_1 + ⋯ + θ_n)`, `e` a generator of the spectator and `m` homogeneous) by `p` raises all
degrees by `p`. -/
theorem singStd_addHom_mem_grade {X : Type} [AddCommGroup X] (𝒳 : ℤ → AddSubgroup X) :
    (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (E : AlgCat.{0} k) → (S : ℤ → Set E) → (h1 : (1 : E) ∈ S 0) →
    (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) → (ℳ : ℤ → AddSubgroup M) →
    IsGradedSing Q G d hd n Λ θ E S M ℳ →
    ∀ (ψ : (singStd Q hQ n Λ θ E).obj M →+ X) (p : ℤ),
      (∀ ⦃i i' j : ℤ⦄ ⦃t : TensorProductAlgebra k Q Λ (singWeight n θ)⦄ ⦃e : E⦄ ⦃m : M⦄,
        t ∈ tensorProductGrade (stendhalGradingDatum Λ G d hd) (singWeight n θ) i →
        e ∈ S i' → m ∈ ℳ j →
        ψ ((t ⊗ₜ[k] e : TensorProductAlgebra k Q Λ (singWeight n θ) ⊗[k] E) •
          singStdUnit Q hQ n Λ θ E M m) ∈ 𝒳 (i + i' + j + p)) →
      ∀ ⦃d' : ℤ⦄ ⦃z : (singStd Q hQ n Λ θ E).obj M⦄,
        z ∈ singStdGrading Q hQ G d hd n Λ θ E M ℳ d' → ψ z ∈ 𝒳 (d' + p)
  | 0, Λ, _, _, _, h1, _, _, _ => fun ψ p hψ d' z hz => by
    have h := hψ (SetLike.GradedOne.one_mem
      (A := tensorProductGrade (stendhalGradingDatum Λ G d hd) (singWeight 0 _))) h1 hz
    rw [← Algebra.TensorProduct.one_def, one_smul, zero_add, zero_add] at h
    exact h
  | n + 1, Λ, θ, E, S, h1, M, ℳ, hM => fun ψ p hψ d' z hz => by
    have hN := singStageMid_tmul_smul_mem Q hQ G d hd n Λ θ E S h1 M ℳ hM
    refine cutStandard_addHom_mem_grade (M := CutSpectInput (a := n) (r := 1) Q Λ
      (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E (singStageMid Q hQ n Λ θ E M)) hQ 𝒳 ψ
      (fun i j t y ht hy => ?_) hz
    rw [mem_cutSpectInputGrading Q Λ _ _ _ E S h1 hN] at hy
    let ψ' : (singStd Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E))).obj (singStageInput Q n Λ θ E M) →+ X :=
      AddMonoidHom.mk' (fun y => ψ (cutStandardAction (a := n) (r := 1) Q Λ
        (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n))
        (CutSpectInput (a := n) (r := 1) Q Λ (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E
          (singStageMid Q hQ n Λ θ E M)) hQ t
        (cutStandardUnit (a := n) (r := 1) Q Λ (singWeight n (θ ∘ Fin.castSucc))
          (θ (Fin.last n))
          (CutSpectInput (a := n) (r := 1) Q Λ (singWeight n (θ ∘ Fin.castSucc))
            (θ (Fin.last n)) E (singStageMid Q hQ n Λ θ E M)) y)))
        (fun y y' => by simp only [map_add])
    have h := singStd_addHom_mem_grade 𝒳 n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singSpectGen Q G d hd n Λ θ E S)
      (one_mem_singSpectGen Q G d hd n Λ θ E h1) (singStageInput Q n Λ θ E M) ℳ
      (isGradedSing_singStageInput Q G d hd n Λ θ E S M ℳ hM) ψ' (i + p)
      (fun i₀ i'₀ j₀ t' e' m ht' he' hm => ?_) hy
    · exact mem_of_degree_eq 𝒳 (by ring) h
    obtain ⟨i₂, i₃, l, e, rfl, hl, he, rfl⟩ := he'
    have ht'' := tensorProductGrade_mem_of_eq
      (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.castAdd_injective n 1) G d hd).symm ht'
    have hl'' := tensorProductGrade_mem_of_eq
      (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.natAdd_injective 1 n) G d hd).symm hl
    obtain ⟨z', hz', hze⟩ := cutInputMap_grade_lift ht'' hl''
    have hc := cutAffineMap_mem_grade (Λ := Λ) (θ := singWeight n (θ ∘ Fin.castSucc))
      (β := θ (Fin.last n)) ((stendhalGradingDatum Λ G d hd).concat_mem_grade hz')
    have hmul : t * cutAffineMap (a := n) (r := 1) Q Λ (singWeight n (θ ∘ Fin.castSucc))
        (θ (Fin.last n)) (concat (stendhalQ Q Λ) _ _ z') ∈
        tensorProductGrade (stendhalGradingDatum Λ G d hd)
          (singWeight n (θ ∘ Fin.castSucc) + θ (Fin.last n)) (i + (i₀ + i₂)) :=
      SetLike.GradedMul.mul_mem ht hc
    have hm' : (show M from m) ∈ ℳ j₀ := hm
    have h := hψ hmul he hm'
    have e1 := cutSpectUnit_cutInputMap_smul (a := n) (r := 1) Q hQ
      (singStageMid Q hQ n Λ θ E M) z' hze t e
      (singStdUnit Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singInObj Q n Λ θ E M) m)
    change ψ (cutStandardAction _ _ _ _ _ hQ t (cutSpectUnit Q hQ (a := n) (r := 1) Λ _ _ E _
      (cutSpectTmul (a := n) (r := 1) Q Λ _ _ E (t' ⊗ₜ[k] l) e • _))) ∈ _
    rw [e1]
    exact mem_of_degree_eq 𝒳 (by ring) h

/-- **The iterated unit of the standardization in stages is degree-preserving.** -/
theorem singStdUnit_mem_grade : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (E : AlgCat.{0} k) → (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) →
    (ℳ : ℤ → AddSubgroup M) → ∀ ⦃j : ℤ⦄ ⦃m : M⦄, m ∈ ℳ j →
      singStdUnit Q hQ n Λ θ E M m ∈ singStdGrading Q hQ G d hd n Λ θ E M ℳ j
  | 0, _, _, _, _, _ => fun _ _ hm => hm
  | n + 1, Λ, θ, E, M, ℳ => fun _ _ hm =>
    cutStandardUnit_mem_cutStdGrading (Submodule.subset_span
      (singStdUnit_mem_grade n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singStageInput Q n Λ θ E M) ℳ hm))

/-- Identifying equal labels preserves degrees, for the gradings induced by a grading of the
black strands. -/
theorem tensorProductAlgebraCast_mem_grade {n : ℕ} {Λ₁ Λ₂ : Fin n → I →₀ ℕ} (h : Λ₁ = Λ₂)
    (ν : Multiset I) {i : ℤ} {x : TensorProductAlgebra k Q Λ₁ ν}
    (hx : x ∈ tensorProductGrade (stendhalGradingDatum Λ₁ G d hd) ν i) :
    tensorProductAlgebraCast Q h ν x ∈ tensorProductGrade (stendhalGradingDatum Λ₂ G d hd) ν i := by
  subst h
  exact hx

/-- **The splitting of the singleton blocks at a cut is graded**: if the generators of the first
block and of the singleton blocks of the second block with the spectator act on a module by
graded maps, the generators of all singleton blocks with the spectator act on its restriction
along `singSplit` by graded maps. -/
theorem isGradedSing_singSplit (j : ℕ) : (r : ℕ) → (Λ : Fin (j + r) → I →₀ ℕ) →
    (θ : Fin (j + r) → Multiset I) → (E : AlgCat.{0} k) → (S : ℤ → Set E) →
    (M : ModuleCat.{0} (singAlg Q j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) ⊗[k]
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
        AlgCat.{0} k))) → (ℳ : ℤ → AddSubgroup M) →
    IsGradedSing Q G d hd j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E))
      (singOuterGen₁ Q G d hd j r Λ θ E S) M ℳ →
    IsGradedSing Q G d hd (j + r) Λ θ E S
      ((ModuleCat.restrictScalars.{0} (singSplit Q j r Λ θ E).toRingHom).obj M) ℳ
  | 0, Λ, θ, E, S, M, ℳ, hM => fun i i' j' x e m hx he hm => by
    have h := hM (x := x) (e := (1 : singAlg Q 0 (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)) ⊗ₜ[k] e)
      hx ⟨0, i', 1, e, zero_add i', one_mem_singAlgGen Q G d hd 0 _ _, he, rfl⟩ hm
    exact mem_of_degree_eq ℳ (by ring) h
  | r + 1, Λ, θ, E, S, M, ℳ, hM => by
    have hM' : IsGradedSing Q G d hd j ((Λ ∘ Fin.castSucc) ∘ Fin.castAdd r)
        ((θ ∘ Fin.castSucc) ∘ Fin.castAdd r)
        (AlgCat.of k (singAlg Q r ((Λ ∘ Fin.castSucc) ∘ Fin.natAdd j)
          ((θ ∘ Fin.castSucc) ∘ Fin.natAdd j) ⊗[k]
            cutLastSpect Q (j + r) Λ (θ (Fin.last (j + r))) E))
        (singOuterGen₁ Q G d hd j r (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
          (cutLastSpect Q (j + r) Λ (θ (Fin.last (j + r))) E)
          (singSpectGen Q G d hd (j + r) Λ θ E S))
        (singStepZ Q j r Λ θ E M) ℳ := by
      intro i i' j' y g m hy hg hm
      obtain ⟨i₁, i₂, x₂, e', rfl, hx₂, he', rfl⟩ := hg
      obtain ⟨i₃, i₄, l, e, rfl, hl, he, rfl⟩ := he'
      have hl' := tensorProductAlgebraCast_mem_grade Q G d hd (natAdd_natAdd_labels j r Λ)
        (θ (Fin.last (j + r))) hl
      have h := hM (x := y) hy ⟨i₁ + i₃, i₄, x₂ ⊗ₜ[k] tensorProductAlgebraCast Q
        (natAdd_natAdd_labels j r Λ) (θ (Fin.last (j + r))) l, e, rfl,
        ⟨i₁, i₃, x₂, _, rfl, hx₂, hl', rfl⟩, he, rfl⟩ hm
      exact mem_of_degree_eq ℳ (by ring) h
    have ih := isGradedSing_singSplit j r (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (cutLastSpect Q (j + r) Λ (θ (Fin.last (j + r))) E) (singSpectGen Q G d hd (j + r) Λ θ E S)
      (singStepZ Q j r Λ θ E M) ℳ hM'
    intro i i' j' x e m hx he hm
    obtain ⟨i₁, i₂, x₀, l, rfl, hx₀, hl, rfl⟩ := hx
    have h := ih hx₀ (⟨i₂, i', l, e, rfl, hl, he, rfl⟩ :
      (l ⊗ₜ[k] e : cutLastSpect Q (j + r) Λ (θ (Fin.last (j + r))) E) ∈
        singSpectGen Q G d hd (j + r) Λ θ E S (i₂ + i')) hm
    have e1 : singSplit Q j (r + 1) Λ θ E ((x₀ ⊗ₜ[k] l) ⊗ₜ[k] e) =
        Algebra.TensorProduct.map (AlgHom.id k _) (singHeadMap Q j r Λ θ E)
          (singSplit Q j r (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
            (cutLastSpect Q (j + r) Λ (θ (Fin.last (j + r))) E)
            (x₀ ⊗ₜ[k] (l ⊗ₜ[k] e))) := by
      rw [singSplit.eq_2]
      rfl
    change singSplit Q j (r + 1) Λ θ E ((x₀ ⊗ₜ[k] l) ⊗ₜ[k] e) • (show M from m) ∈ ℳ _
    rw [e1]
    exact mem_of_degree_eq ℳ (by ring) h

end Sing

section Cut

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q) (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  (j r : ℕ) (Λ : Fin (j + r) → I →₀ ℕ) (θ : Fin (j + r) → Multiset I) (E : AlgCat.{0} k)
  {S : ℤ → Set E} (h1 : (1 : E) ∈ S 0)
  (M : ModuleCat.{0} (singAlg Q j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) ⊗[k]
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
        AlgCat.{0} k)))
  (ℳ : ℤ → AddSubgroup M)
  (hM : IsGradedSing Q G d hd j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r)
    (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E))
    (singOuterGen₁ Q G d hd j r Λ θ E S) M ℳ)

include h1 hM in
/-- **The splitting of the standardization with singleton blocks at a cut is degree-preserving**:
`singCutEquiv` maps the grading of the standardization in stages of all red strands into the
grading of the partial standardization at the cut of the graded standardizations of the two
blocks. -/
theorem singCutEquiv_mem_grade {e : ℤ}
    {z : (singStd Q hQ (j + r) Λ θ E).obj
      ((ModuleCat.restrictScalars.{0} (singSplit Q j r Λ θ E).toRingHom).obj M)}
    (hz : z ∈ singStdGrading Q hQ G d hd (j + r) Λ θ E
      ((ModuleCat.restrictScalars.{0} (singSplit Q j r Λ θ E).toRingHom).obj M) ℳ e) :
    (singCutEquiv Q hQ j r Λ θ E M).equiv z ∈
      cutSpectGrading Q Λ (stendhalGradingDatum Λ G d hd) _ _ E hQ
        ((singOuter Q hQ j r Λ θ E).obj M) (singOuterGrading Q hQ G d hd j r Λ θ E M ℳ) e := by
  have h := singStd_addHom_mem_grade Q hQ G d hd
    (cutSpectGrading Q Λ (stendhalGradingDatum Λ G d hd) _ _ E hQ
      ((singOuter Q hQ j r Λ θ E).obj M) (singOuterGrading Q hQ G d hd j r Λ θ E M ℳ))
    (j + r) Λ θ E S h1 _ ℳ (isGradedSing_singSplit Q G d hd j r Λ θ E S M ℳ hM)
    (singCutEquiv Q hQ j r Λ θ E M).equiv.toAddMonoidHom 0
    (fun i i' e' t x m ht hx hm => ?_) hz
  · rwa [add_zero] at h
  have hN : ∀ ⦃i₁ i₂ i' j' : ℤ⦄
      ⦃t : TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r) (singWeight j (θ ∘ Fin.castAdd r))⦄
      ⦃l : TensorProductAlgebra k Q (Λ ∘ Fin.natAdd j) (singWeight r (θ ∘ Fin.natAdd j))⦄
      ⦃e : E⦄ ⦃y : (singOuter Q hQ j r Λ θ E).obj M⦄,
      t ∈ tensorProductGrade (cutPrefixGrading Λ (stendhalGradingDatum Λ G d hd))
        (singWeight j (θ ∘ Fin.castAdd r)) i₁ →
      l ∈ tensorProductGrade (cutSuffixGrading Λ (stendhalGradingDatum Λ G d hd))
        (singWeight r (θ ∘ Fin.natAdd j)) i₂ → e ∈ S i' →
      y ∈ singOuterGrading Q hQ G d hd j r Λ θ E M ℳ j' →
      cutSpectTmul Q Λ (singWeight j (θ ∘ Fin.castAdd r)) (singWeight r (θ ∘ Fin.natAdd j)) E
        (t ⊗ₜ[k] l) e • y ∈ singOuterGrading Q hQ G d hd j r Λ θ E M ℳ (i₁ + i₂ + i' + j') :=
    fun _ _ _ _ _ _ _ _ ht hl he hy => singOuter_tmul_smul_mem Q hQ G d hd j r Λ θ E h1 M ℳ hM
      (tensorProductGrade_mem_of_eq (redSubfamilyGrading_stendhalGradingDatum Λ _
        (Fin.castAdd_injective j r) G d hd) ht)
      (tensorProductGrade_mem_of_eq (redSubfamilyGrading_stendhalGradingDatum Λ _
        (Fin.natAdd_injective r j) G d hd) hl) he hy
  have hso := singStdUnit_mem_grade Q hQ G d hd r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) _
    (singOuterW Q hQ j r Λ θ E M) _ (singStdUnit_mem_grade Q hQ G d hd j (Λ ∘ Fin.castAdd r)
      (θ ∘ Fin.castAdd r) _ M ℳ hm)
  have hu : cutSpectUnit Q hQ (a := j) (r := r) Λ _ _ E ((singOuter Q hQ j r Λ θ E).obj M)
      (singOuterUnit Q hQ j r Λ θ E M m) ∈
      cutSpectGrading Q Λ (stendhalGradingDatum Λ G d hd) _ _ E hQ
        ((singOuter Q hQ j r Λ θ E).obj M) (singOuterGrading Q hQ G d hd j r Λ θ E M ℳ) e' :=
    cutStandardUnit_mem_cutStdGrading (Submodule.subset_span hso)
  have hct : castTensorProductAlgebra Q Λ (singWeight_add j r θ) t ∈
      tensorProductGrade (stendhalGradingDatum Λ G d hd) _ i := by
    have key : ∀ {ν ν' : Multiset I} (h : ν = ν') {z : TensorProductAlgebra k Q Λ ν},
        z ∈ tensorProductGrade (stendhalGradingDatum Λ G d hd) ν i →
          castTensorProductAlgebra Q Λ h z ∈
            tensorProductGrade (stendhalGradingDatum Λ G d hd) ν' i := by
      intro ν ν' h z hz
      subst h
      exact hz
    exact key _ ht
  have hact := cutSpect_tmul_smul_mem Q Λ (stendhalGradingDatum Λ G d hd) _ _ E hQ S h1 hN
    hct hx hu
  have e1 := (singCutEquiv Q hQ j r Λ θ E M).map_smul (t ⊗ₜ[k] x)
    (singStdUnit Q hQ (j + r) Λ θ E _ m)
  have e2 := singCutEquiv_unit Q hQ j r Λ θ E M m
  rw [add_zero]
  refine (congrArg (· ∈ cutSpectGrading Q Λ (stendhalGradingDatum Λ G d hd) _ _ E hQ
    ((singOuter Q hQ j r Λ θ E).obj M) (singOuterGrading Q hQ G d hd j r Λ θ E M ℳ)
      (i + i' + e')) (e1.trans (congrArg _ e2))).mpr ?_
  exact hact

end Cut

end Categorification.Stendhal
