/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedKPaperLeft
import Categorification.WeightedKLR.Rigidity.GradedKCutPhiEquiv
import Categorification.WeightedKLR.Rigidity.PlusOuterTensorUnit
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KPaper

/-!
# The right side of Lemma 7.19 (K) as a graded isomorphism

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Lemma 7.19
(K), `K S(Z) ≅ S_+(Z ⊠ L)`, with the gradings of §5 and §7.3: the right identification
`PlusStandard(Y ⊠ L) ≅ S_+(Z ⊠ L)` (`kPaperRightEquiv`) is a graded isomorphism.

The iterated unit of the standardization in stages moves the generators of the singleton blocks
to homogeneous elements of `T^λ(θ_1 + ⋯ + θ_n)` (`singStdUnit_tmul_smul`). With the homogeneity
principle for additive maps out of the standardization in stages (`singStd_addHom_mem_grade`),
applied to both stages of the standardizations of the two blocks, the identification
`Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` is degree-preserving: it intertwines the three blocks and takes
the units to the units (`cutPairEquiv_unit`, `plusOuterTensorEquiv_unit`).

## Main definitions

* `Stendhal.CupCap.kPaperRightInputGrading`: the grading of `plusOuterStd (Z ⊠ L)`.
* `Stendhal.CupCap.kPaperPlusGrading`: the grading of `S_+(Z ⊠ L)`.

## Main results

* `Stendhal.singStdUnit_tmul_smul`: the iterated unit on the generators.
* `Stendhal.blocksStandardMap_preservesGrading`: functoriality of the graded three-block
  standardization.
* `Stendhal.CupCap.kPaperRightInputEquiv_mem`, `Stendhal.CupCap.kPaperRightInputGradedEquiv`:
  `Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` is a graded isomorphism.
* `Stendhal.CupCap.kPaperRightGradedEquiv`: `PlusStandard(Y ⊠ L) ≅ S_+(Z ⊠ L)` is a graded
  isomorphism.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory KLR KLRAlgebra TypeA Categorification.Graded DirectSum MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower
attribute [local instance high] CommRing.toCommSemiring

section Sing

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q) (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)

/-- The iterated unit of the standardization in stages is additive. -/
theorem singStdUnit_add : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (E : AlgCat.{0} k) → (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) → (m m' : M) →
    singStdUnit Q hQ n Λ θ E M (m + m') =
      singStdUnit Q hQ n Λ θ E M m + singStdUnit Q hQ n Λ θ E M m'
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, Λ, θ, E, M, m, m' =>
    (congrArg (cutSpectUnit Q hQ (a := n) (r := 1) Λ (singWeight n (θ ∘ Fin.castSucc))
        (θ (Fin.last n)) E _)
      (singStdUnit_add n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singInObj Q n Λ θ E M) m m')).trans
      (map_add (cutStandardUnit Q Λ _ _ _) _ _)

/-- **The iterated unit on the generators of the singleton blocks**: for a generator `x` of
degree `i` of the algebra of the singleton blocks, `1 ⊗ (x ⊗ e) m = (t ⊗ e) (1 ⊗ m)` for some
`t ∈ T^λ(θ_1 + ⋯ + θ_n)` homogeneous of degree `i`. -/
theorem singStdUnit_tmul_smul : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (E : AlgCat.{0} k) → (M : ModuleCat.{0} (singAlg Q n Λ θ ⊗[k] E)) →
    ∀ ⦃i : ℤ⦄ ⦃x : singAlg Q n Λ θ⦄ (e : E) (m : M), x ∈ singAlgGen Q G d hd n Λ θ i →
    ∃ t ∈ tensorProductGrade (stendhalGradingDatum Λ G d hd) (singWeight n θ) i,
      singStdUnit Q hQ n Λ θ E M ((x ⊗ₜ[k] e : singAlg Q n Λ θ ⊗[k] E) • m) =
        (t ⊗ₜ[k] e : TensorProductAlgebra k Q Λ (singWeight n θ) ⊗[k] E) •
          singStdUnit Q hQ n Λ θ E M m
  | 0, _, _, _, _ => fun _ x _ _ hx => ⟨x, hx, rfl⟩
  | n + 1, Λ, θ, E, M => fun _ _ e m hx => by
    obtain ⟨i₁, i₂, x₀, l, rfl, hx₀, hl, rfl⟩ := hx
    obtain ⟨t₀, ht₀, h₀⟩ := singStdUnit_tmul_smul n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singInObj Q n Λ θ E M)
      (l ⊗ₜ[k] e : (AlgCat.of k (singLast Q Λ θ ⊗[k] E) : AlgCat.{0} k)) m hx₀
    have ht'' := tensorProductGrade_mem_of_eq
      (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.castAdd_injective n 1) G d hd).symm ht₀
    have hl'' := tensorProductGrade_mem_of_eq
      (redSubfamilyGrading_stendhalGradingDatum Λ _ (Fin.natAdd_injective 1 n) G d hd).symm hl
    obtain ⟨z', hz', hze⟩ := cutInputMap_grade_lift ht'' hl''
    have hc := cutAffineMap_mem_grade (Λ := Λ) (θ := singWeight n (θ ∘ Fin.castSucc))
      (β := θ (Fin.last n)) ((stendhalGradingDatum Λ G d hd).concat_mem_grade hz')
    refine ⟨_, hc, ?_⟩
    have e1 := cutSpectUnit_cutInputMap_smul (a := n) (r := 1) Q hQ
      (singOutObj Q n Λ θ E ((singStd Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E))).obj (singInObj Q n Λ θ E M))) z' hze 1 e
      (singStdUnit Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singInObj Q n Λ θ E M) m)
    let N := singOutObj Q n Λ θ E ((singStd Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
      (AlgCat.of k (singLast Q Λ θ ⊗[k] E))).obj (singInObj Q n Λ θ E M))
    have e2 := fun w => LinearMap.congr_fun (map_one (cutStandardAction (a := n) (r := 1) Q Λ
      (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) (CutSpectInput (a := n) (r := 1) Q Λ
        (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E N) hQ)) w
    refine (congrArg (cutSpectUnit Q hQ (a := n) (r := 1) Λ (singWeight n (θ ∘ Fin.castSucc))
      (θ (Fin.last n)) E N) h₀).trans ((e2 _).symm.trans (e1.trans ?_))
    exact congrArg (fun t => cutSpectStandardAction (a := n) (r := 1) Q Λ
      (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E N hQ (t ⊗ₜ[k] e)
      (cutSpectUnit Q hQ (a := n) (r := 1) Λ (singWeight n (θ ∘ Fin.castSucc))
        (θ (Fin.last n)) E N (singStdUnit Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
          (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singInObj Q n Λ θ E M) m))) (one_mul _)

end Sing

section BlocksMap

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {a m r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + (m + r)) → I →₀ ℕ}
  {G : GradingDatum (stendhalQ Q Λ)} {θ β γ : Multiset I} {hQ : KLRSymm Q}
  {N N' : Type} [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebra Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N]
  [AddCommGroup N'] [Module k N'] [Module (blocksFactorAlgebra Q Λ θ β γ) N']
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N']

/-- The semiring structure of the algebra of three blocks, through its ring structure (so that
linear maps over it elaborate). -/
private abbrev blocksNonAssocSemiring' : NonAssocSemiring (blocksFactorAlgebra Q Λ θ β γ) :=
  Semiring.toNonAssocSemiring

attribute [local instance high] blocksNonAssocSemiring'

/-- **Functoriality of the graded partial standardization with three blocks**: a
degree-preserving map of modules over the three blocks induces a degree-preserving map. -/
theorem blocksStandardMap_preservesGrading {𝒩 : ℤ → Submodule k N} {𝒩' : ℤ → Submodule k N'}
    (g : N →ₗ[blocksFactorAlgebra Q Λ θ β γ] N') (hg : ∀ ⦃e : ℤ⦄ ⦃x : N⦄, x ∈ 𝒩 e → g x ∈ 𝒩' e) :
    PreservesGrading (blocksStdGrading Λ G θ β γ hQ 𝒩) (blocksStdGrading Λ G θ β γ hQ 𝒩')
      (blocksStandardMap Q Λ θ β γ hQ g) :=
  cutStandardMap_preservesGrading (blocksMidHom Q Λ θ β γ hQ g)
    (cutStandardMap_preservesGrading (blocksInnerHom Q Λ θ β γ g) hg)

end BlocksMap

namespace CupCap

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  (θ : Fin (j + (ℓ - j)) → Multiset I) (hQ : KLRSymm Q)
  (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  (Λc : Fin 2 → I →₀ ℕ) (ν₀ : Multiset I) (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

set_option hygiene false in
local notation "Λ'" => cutLabels j hj Λ
set_option hygiene false in
local notation "w₁" => singWeight j (θ ∘ Fin.castAdd (ℓ - j))
set_option hygiene false in
local notation "w₂" => singWeight (ℓ - j) (θ ∘ Fin.natAdd j)
set_option hygiene false in
local notation "Kk" => AlgCat.of k k
set_option hygiene false in
local notation "θh" => θ ∘ Fin.castAdd (ℓ - j)
set_option hygiene false in
local notation "θt" => θ ∘ Fin.natAdd j
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj w₁ ν₀ w₂
set_option hygiene false in
local notation "Hd" => TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) w₁
set_option hygiene false in
local notation "Tl" => TensorProductAlgebra k Q (plusTailLabels Λ j hj) w₂
set_option hygiene false in
local notation "Cp" => TensorProductAlgebra k Q Λc ν₀
set_option hygiene false in
local notation "PTI" => plusTensorInput Q Λ Λc j hj ν₀ θh θt Z L'
set_option hygiene false in
local notation "PO" => (plusOuterStd Q hQ Λ Λc j hj ν₀ θh θt).obj PTI
set_option hygiene false in
local notation "PW" => PlusWrap Q Λ Λc j hj w₁ ν₀ w₂ PO

variable {Z : ModuleCat (kPaperAlg j hj Q Λ θ)} {ℳ : ℤ → AddSubgroup Z}
  (hk : ∀ (c : k) ⦃e : ℤ⦄ ⦃m : Z⦄, m ∈ ℳ e → c • m ∈ ℳ e)
  (hZ : IsGradedKPaper j hj Q Λ θ G d hd Z ℳ)
  (ℒk : ℤ → Submodule k L')
  [hℒkS : SetLike.GradedSMul (tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀) ℒk]

/-- The grading of `Z` as a grading by `k`-submodules. -/
def kPaperZGrading (e : ℤ) : Submodule k Z where
  toAddSubmonoid := (ℳ e).toAddSubmonoid
  smul_mem' c _ hm := hk c hm

variable (Z) in
/-- **The grading of the input `Z ⊠ L` of `S_+`**: the tensor product grading. -/
def kPaperInputGrading (e : ℤ) : AddSubgroup PTI :=
  (tensorGrading (kPaperZGrading j hj Q Λ θ hk) ℒk e).toAddSubgroup

include hZ in
/-- The singleton blocks of the first block and the spectator of the first stage act on the
graded input `Z ⊠ L` by graded maps. -/
theorem isGradedSing_kPaperInput :
    IsGradedSing Q G d hd j (Λ ∘ Fin.castLE hj) θh (AlgCat.of k (Cp ⊗[k]
      singAlg Q (ℓ - j) (plusTailLabels Λ j hj) θt))
      (plusOuterGen₁ Q G d hd Λ Λc j hj ν₀ θt) PTI
      (kPaperInputGrading j hj Q Λ θ Λc ν₀ L' Z hk ℒk) := by
  intro i i' e x g m hx hg hm
  obtain ⟨i₁, i₂, c, x', rfl, hc, hx', rfl⟩ := hg
  let f : Z ⊗[k] L' →ₗ[k] Z ⊗[k] L' :=
    { toFun := fun z => ((x ⊗ₜ[k] (c ⊗ₜ[k] x') : plusSingAlg Q Λ Λc j hj ν₀ θh θt) •
        (show PTI from z) : PTI)
      map_add' := fun z z' => smul_add _ (show PTI from z) (show PTI from z')
      map_smul' := fun c' z => by
        rw [RingHom.id_apply]
        exact smul_comm _ c' (show PTI from z) }
  refine tensorGrading_map_mem (kPaperZGrading j hj Q Λ θ hk) ℒk
    (fun e' => tensorGrading (kPaperZGrading j hj Q Λ θ hk) ℒk (i + (i₁ + i₂) + e')) f
    (fun e₁ e₂ z v hz hv => ?_) hm
  have hz' := hZ hx hx' (show z ∈ ℳ e₁ from hz)
  have hv' := hℒkS.smul_mem hc hv
  have h := tmul_mem_tensorGrading (ℳ := kPaperZGrading j hj Q Λ θ hk) (𝒩 := ℒk)
    (show (((x ⊗ₜ[k] x' : kPaperAlg j hj Q Λ θ) • z : Z)) ∈
      kPaperZGrading j hj Q Λ θ hk (i + i₂ + e₁) from hz') hv'
  refine mem_of_degree_eq (tensorGrading (kPaperZGrading j hj Q Λ θ hk) ℒk)
    (show i + i₂ + e₁ + (i₁ + e₂) = i + (i₁ + i₂) + (e₁ + e₂) by ring) ?_
  exact (congrArg (· ∈ tensorGrading (kPaperZGrading j hj Q Λ θ hk) ℒk (i + i₂ + e₁ + (i₁ + e₂)))
    (midSpect_tmul_smul (k := k) x c x' z v)).mpr h

variable (Z) in
/-- **The grading of the outer standardizations `plusOuterStd (Z ⊠ L)`** of the first and the
last block of `S_+`. -/
abbrev kPaperOuterGrading : ℤ → AddSubgroup PO :=
  plusOuterGrading Q hQ G d hd Λ Λc j hj ν₀ θh θt PTI
    (kPaperInputGrading j hj Q Λ θ Λc ν₀ L' Z hk ℒk)

include hZ in
/-- **The three blocks act on the graded outer standardizations of `Z ⊠ L` by graded maps.** -/
theorem kPaperOuter_tmul_smul_mem {i₁ i₂ i₃ e : ℤ} {h : Hd} {c : Cp} {t : Tl} {y : PO}
    (hh : h ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.castLE hj) G d hd) w₁ i₁)
    (hc : c ∈ tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀ i₂)
    (ht : t ∈ tensorProductGrade (stendhalGradingDatum (plusTailLabels Λ j hj) G d hd) w₂ i₃)
    (hy : y ∈ kPaperOuterGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk ℒk e) :
    ((h ⊗ₜ[k] (c ⊗ₜ[k] t) : PF) • y) ∈
      kPaperOuterGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk ℒk (i₁ + i₂ + i₃ + e) :=
  plusOuter_tmul_smul_mem Q hQ G d hd Λ Λc j hj ν₀ θh θt PTI _
    (isGradedSing_kPaperInput j hj Q Λ θ G d hd Λc ν₀ L' hk hZ ℒk) hh hc ht hy

include hZ in
/-- The grading of the outer standardizations of `Z ⊠ L` is closed under scalars. -/
theorem kPaperOuter_smul_mem (c : k) {e : ℤ} {y : PO}
    (hy : y ∈ kPaperOuterGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk ℒk e) :
    c • y ∈ kPaperOuterGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk ℒk e := by
  have h := kPaperOuter_tmul_smul_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk
    (SetLike.algebraMap_mem_graded (tensorProductGrade
      (stendhalGradingDatum (Λ ∘ Fin.castLE hj) G d hd) w₁) c)
    (SetLike.GradedOne.one_mem (A := tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀))
    (SetLike.GradedOne.one_mem
      (A := tensorProductGrade (stendhalGradingDatum (plusTailLabels Λ j hj) G d hd) w₂)) hy
  rw [zero_add, zero_add, zero_add, ← Algebra.TensorProduct.one_def,
    ← Algebra.TensorProduct.algebraMap_apply] at h
  exact h

variable (Z) in
/-- **The grading of the input of the partial standardization of `λ⁺` in `S_+(Z ⊠ L)`**: the
grading of the outer standardizations of `Z ⊠ L`, as `k`-submodules. -/
def kPaperRightInputGrading (e : ℤ) : Submodule k (PlusInput Q Λ Λc j hj w₁ ν₀ w₂ PW) where
  toAddSubmonoid := (kPaperOuterGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk ℒk e).toAddSubmonoid
  smul_mem' c _ hy := kPaperOuter_smul_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk c hy

/-- The grading of `Z` by `k`-submodules is a grading. -/
@[instance_reducible] def kPaperZDecomposition [h : Decomposition ℳ] :
    Decomposition (kPaperZGrading j hj Q Λ θ hk) :=
  ⟨h.decompose', h.left_inv, h.right_inv⟩

/-- The grading of `Z ⊠ L` is a grading. -/
@[instance_reducible] noncomputable def kPaperInputDecomposition [Decomposition ℳ]
    [Decomposition ℒk] : Decomposition (kPaperInputGrading j hj Q Λ θ Λc ν₀ L' Z hk ℒk) :=
  letI := kPaperZDecomposition j hj Q Λ θ hk
  let h := tensorDecomposition (kPaperZGrading j hj Q Λ θ hk) ℒk
  ⟨h.decompose', h.left_inv, h.right_inv⟩

/-- **The grading of the input of the partial standardization of `λ⁺` in `S_+(Z ⊠ L)` is a
grading.** -/
@[instance_reducible] noncomputable def kPaperRightInputDecomposition [Decomposition ℳ]
    [Decomposition ℒk] :
    Decomposition (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) :=
  letI := kPaperInputDecomposition j hj Q Λ θ Λc ν₀ L' hk ℒk
  let h := plusOuterDecomposition Q hQ G d hd Λ Λc j hj ν₀ θh θt PTI _
    (isGradedSing_kPaperInput j hj Q Λ θ G d hd Λc ν₀ L' hk hZ ℒk)
  ⟨h.decompose', h.left_inv, h.right_inv⟩

set_option hygiene false in
local notation "St" => singAlg Q (ℓ - j) (Λ' ∘ Fin.natAdd j) θt

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (so that linear maps over it elaborate). -/
private abbrev pfNonAssocSemiring : NonAssocSemiring PF := Semiring.toNonAssocSemiring

attribute [local instance high] pfNonAssocSemiring

variable (Z) in
/-- **The identification `Y ⊠ L ≅ plusOuterStd (Z ⊠ L)`** of the right side of (K): the
standardizations of the two blocks are `plusOuterPair` (`cutPairEquiv`), and the outer
standardizations commute with `⊠ L` (`plusOuterTensorEquiv`). -/
abbrev kPaperRightInputEquiv :
    MidSpect (k := k) (KPaperY j hj Q Λ θ hQ Z) L' ≃ₗ[PF] PW :=
  (kPaperMidEquiv j hj Q Λ θ hQ Z Λc ν₀ L').trans (kPaperOuterEquiv j hj Q Λ θ hQ Z Λc ν₀ L')

/-- **`Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` on the unit**: `(1 ⊗ (1 ⊗ z)) ⊠ v ↦ 1 ⊗ (1 ⊗ (z ⊠ v))`. -/
theorem kPaperRightInputEquiv_unit (z : Z) (v : L') :
    kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z (midSpectTmul (k := k)
        (singOuterUnit Q hQ j (ℓ - j) Λ' θ Kk (kPaperZ j hj Q Λ θ Z) z) v) =
      singStdUnit Q hQ (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k (Hd ⊗[k] Cp))
        (plusOuterW Q hQ Λ Λc j hj ν₀ θh θt PTI)
        (singStdUnit Q hQ j (Λ ∘ Fin.castLE hj) θh
          (AlgCat.of k (Cp ⊗[k] singAlg Q (ℓ - j) (plusTailLabels Λ j hj) θt)) PTI
          (midSpectTmul (k := k) z v)) :=
  (congrArg (kPaperOuterEquiv j hj Q Λ θ hQ Z Λc ν₀ L')
    (congrArg (fun y => midSpectTmul (k := k) y v) (cutPairEquiv_unit Q hQ Λ j hj θ Z z))).trans
    (plusOuterTensorEquiv_unit Q hQ Λ Λc j hj ν₀ θh θt Z L' z v)

/-- **`Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` intertwines the two blocks**: the action of `l ⊗ (h ⊗ c)`
on the standardizations of the two blocks (`h` in the first block, `l` in the second, `c` a
scalar) corresponds to `c (h ⊗ (1 ⊗ l))`. -/
theorem kPaperRightInputEquiv_smul (y : KPaperY j hj Q Λ θ hQ Z) (v : L')
    (l : TensorProductAlgebra k Q (Λ' ∘ Fin.natAdd j) w₂)
    (h : TensorProductAlgebra k Q (Λ' ∘ Fin.castAdd (ℓ - j)) w₁) (c : k) :
    kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z (midSpectTmul (k := k)
        (show KPaperY j hj Q Λ θ hQ Z from
          (l ⊗ₜ[k] (h ⊗ₜ[k] c) : TensorProductAlgebra k Q (Λ' ∘ Fin.natAdd j) w₂ ⊗[k]
            (AlgCat.of k (TensorProductAlgebra k Q (Λ' ∘ Fin.castAdd (ℓ - j)) w₁ ⊗[k] Kk) :
              AlgCat k)) •
            (show (singStd Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) θt
              (AlgCat.of k (TensorProductAlgebra k Q (Λ' ∘ Fin.castAdd (ℓ - j)) w₁ ⊗[k] Kk))).obj
                (singOuterW Q hQ j (ℓ - j) Λ' θ Kk (kPaperZ j hj Q Λ θ Z)) from y)) v) =
      c • ((h ⊗ₜ[k] ((1 : Cp) ⊗ₜ[k] l) : PF) •
        kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z (midSpectTmul (k := k) y v)) := by
  have e1 : (show KPaperY j hj Q Λ θ hQ Z from
      (l ⊗ₜ[k] (h ⊗ₜ[k] c) : TensorProductAlgebra k Q (Λ' ∘ Fin.natAdd j) w₂ ⊗[k]
        (AlgCat.of k (TensorProductAlgebra k Q (Λ' ∘ Fin.castAdd (ℓ - j)) w₁ ⊗[k] Kk) :
          AlgCat k)) •
        (show (singStd Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) θt
          (AlgCat.of k (TensorProductAlgebra k Q (Λ' ∘ Fin.castAdd (ℓ - j)) w₁ ⊗[k] Kk))).obj
            (singOuterW Q hQ j (ℓ - j) Λ' θ Kk (kPaperZ j hj Q Λ θ Z)) from y)) =
      c • ((h ⊗ₜ[k] l : cutFactorAlgebra Q Λ' w₁ w₂) • y) := by
    change (cutSpectTmul Q Λ' w₁ w₂ Kk (h ⊗ₜ[k] l) c) •
        (show (singOuter Q hQ j (ℓ - j) Λ' θ Kk).obj (kPaperZ j hj Q Λ θ Z) from y) =
      c • ((cutSpectTmul Q Λ' w₁ w₂ Kk (h ⊗ₜ[k] l) 1) •
        (show (singOuter Q hQ j (ℓ - j) Λ' θ Kk).obj (kPaperZ j hj Q Λ θ Z) from y))
    rw [← smul_assoc, ← cutSpectTmul_smul_right, smul_eq_mul, mul_one]
  rw [e1]
  have e2 : midSpectTmul (k := k) (c • ((h ⊗ₜ[k] l : cutFactorAlgebra Q Λ' w₁ w₂) • y)) v =
      c • ((h ⊗ₜ[k] ((1 : Cp) ⊗ₜ[k] l) : PF) • midSpectTmul (k := k) y v) := by
    rw [midSpect_tmul_smul (k := k) h (1 : Cp) l y v, one_smul]
    exact (TensorProduct.smul_tmul' c _ v).symm
  refine (congrArg (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z) e2).trans ?_
  refine (((kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).restrictScalars k).map_smul c
    _).trans ?_
  exact congrArg (c • ·) ((kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).map_smul _ _)

set_option hygiene false in
local notation "Hc" => TensorProductAlgebra k Q (Λ' ∘ Fin.castAdd (ℓ - j)) w₁
set_option hygiene false in
local notation "E₁" => AlgCat.of k (St ⊗[k] Kk)
set_option hygiene false in
local notation "E₂" => AlgCat.of k (Hc ⊗[k] Kk)
set_option hygiene false in
local notation "OW" => singOuterW Q hQ j (ℓ - j) Λ' θ Kk (kPaperZ j hj Q Λ θ Z)

/-- The additive map `m ↦ Φ((1 ⊗ m) ⊠ v)` out of the first stage of the standardizations of
the two blocks. -/
def kPaperRightInnerHom (v : L') :
    (singStd Q hQ j (Λ' ∘ Fin.castAdd (ℓ - j)) θh E₁).obj (kPaperZ j hj Q Λ θ Z) →+ PW :=
  AddMonoidHom.mk' (fun m => kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z
    (midSpectTmul (k := k) (singStdUnit Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) θt E₂ OW m) v))
    fun m m' => by
      rw [singStdUnit_add]
      exact (congrArg (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z)
        (TensorProduct.add_tmul _ _ v)).trans (map_add _ _ _)

include hk hZ hℒkS in
/-- **The first stage**: `Φ((1 ⊗ m) ⊠ v)` is homogeneous of degree `a + b` for `m` homogeneous
of degree `a` in the standardization of the first block and `v` of degree `b`. -/
theorem kPaperRightInnerHom_mem {a b : ℤ}
    {m : (singStd Q hQ j (Λ' ∘ Fin.castAdd (ℓ - j)) θh E₁).obj (kPaperZ j hj Q Λ θ Z)}
    (hm : m ∈ singStdGrading Q hQ G d hd j (Λ' ∘ Fin.castAdd (ℓ - j)) θh E₁
      (kPaperZ j hj Q Λ θ Z) ℳ a) {v : L'} (hv : v ∈ ℒk b) :
    kPaperRightInnerHom j hj Q Λ θ hQ Λc ν₀ L' v m ∈
      kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk (a + b) := by
  refine singStd_addHom_mem_grade Q hQ G d hd
    (fun n => (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk n).toAddSubgroup)
    j (Λ' ∘ Fin.castAdd (ℓ - j)) θh E₁ (singOuterGen₁ Q G d hd j (ℓ - j) Λ' θ Kk kPaperScalarGen)
    (one_mem_singOuterGen₁ Q G d hd j (ℓ - j) Λ' θ Kk (one_mem_kPaperScalarGen (k := k)))
    (kPaperZ j hj Q Λ θ Z) ℳ (isGradedSing_kPaperZ j hj Q Λ θ G d hd hk hZ)
    (kPaperRightInnerHom j hj Q Λ θ hQ Λc ν₀ L' v) b ?_ hm
  intro i i' e t g z ht hg hz
  obtain ⟨i₁, i₂, x, c, rfl, hx, hc, rfl⟩ := hg
  change i₂ = 0 at hc
  subst hc
  obtain ⟨x', hx', hU⟩ := singStdUnit_tmul_smul Q hQ G d hd (ℓ - j) (Λ' ∘ Fin.natAdd j) θt E₂ OW
    (t ⊗ₜ[k] c : E₂) (singStdUnit Q hQ j (Λ' ∘ Fin.castAdd (ℓ - j)) θh E₁
      (kPaperZ j hj Q Λ θ Z) z) hx
  have key : kPaperRightInnerHom j hj Q Λ θ hQ Λc ν₀ L' v
      ((t ⊗ₜ[k] (x ⊗ₜ[k] c) : Hc ⊗[k] E₁) • singStdUnit Q hQ j (Λ' ∘ Fin.castAdd (ℓ - j)) θh E₁
        (kPaperZ j hj Q Λ θ Z) z) =
      c • ((t ⊗ₜ[k] ((1 : Cp) ⊗ₜ[k] x') : PF) • (show PW from
        singStdUnit Q hQ (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k (Hd ⊗[k] Cp))
          (plusOuterW Q hQ Λ Λc j hj ν₀ θh θt PTI)
          (singStdUnit Q hQ j (Λ ∘ Fin.castLE hj) θh
            (AlgCat.of k (Cp ⊗[k] singAlg Q (ℓ - j) (plusTailLabels Λ j hj) θt)) PTI
            (midSpectTmul (k := k) z v)))) := by
    refine (congrArg (fun y => kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z
      (midSpectTmul (k := k) (show KPaperY j hj Q Λ θ hQ Z from y) v)) hU).trans ?_
    refine (kPaperRightInputEquiv_smul j hj Q Λ θ hQ Λc ν₀ L' _ v x' t c).trans ?_
    exact congrArg (fun w => c • ((t ⊗ₜ[k] ((1 : Cp) ⊗ₜ[k] x') : PF) • w))
      (kPaperRightInputEquiv_unit j hj Q Λ θ hQ Λc ν₀ L' z v)
  have hu := singStdUnit_mem_grade Q hQ G d hd (ℓ - j) (plusTailLabels Λ j hj) θt
    (AlgCat.of k (Hd ⊗[k] Cp)) (plusOuterW Q hQ Λ Λc j hj ν₀ θh θt PTI) _
    (singStdUnit_mem_grade Q hQ G d hd j (Λ ∘ Fin.castLE hj) θh
      (AlgCat.of k (Cp ⊗[k] singAlg Q (ℓ - j) (plusTailLabels Λ j hj) θt)) PTI
      (kPaperInputGrading j hj Q Λ θ Λc ν₀ L' Z hk ℒk)
      (tmul_mem_tensorGrading (ℳ := kPaperZGrading j hj Q Λ θ hk) (𝒩 := ℒk)
        (show z ∈ kPaperZGrading j hj Q Λ θ hk e from hz) hv))
  have hact := kPaperOuter_tmul_smul_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk ht
    (SetLike.GradedOne.one_mem (A := tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀))
    hx' hu
  have hfin := kPaperOuter_smul_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk c hact
  change kPaperRightInnerHom j hj Q Λ θ hQ Λc ν₀ L' v _ ∈
    kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk (i + (i₁ + 0) + e + b)
  rw [key]
  exact mem_of_degree_eq (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk)
    (show i + 0 + i₁ + (e + b) = i + (i₁ + 0) + e + b by ring) hfin

/-- The additive map `y ↦ Φ(y ⊠ v)` out of the standardizations of the two blocks. -/
def kPaperRightOuterHom (v : L') :
    (singStd Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) θt E₂).obj OW →+ PW :=
  AddMonoidHom.mk' (fun y => kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z
    (midSpectTmul (k := k) (show KPaperY j hj Q Λ θ hQ Z from y) v))
    fun _ _ => (congrArg (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z)
      (TensorProduct.add_tmul _ _ v)).trans (map_add _ _ _)

include hk hZ hℒkS in
/-- **`Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` preserves degrees on pure tensors**: `Φ(y ⊠ v)` is
homogeneous of degree `a + b` for `y` homogeneous of degree `a` in the standardizations of the
two blocks and `v` of degree `b`. -/
theorem kPaperRightOuterHom_mem {a b : ℤ}
    {y : (singStd Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) θt E₂).obj OW}
    (hy : y ∈ singOuterGrading Q hQ G d hd j (ℓ - j) Λ' θ Kk (kPaperZ j hj Q Λ θ Z) ℳ a)
    {v : L'} (hv : v ∈ ℒk b) :
    kPaperRightOuterHom j hj Q Λ θ hQ Λc ν₀ L' v y ∈
      kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk (a + b) := by
  refine singStd_addHom_mem_grade Q hQ G d hd
    (fun n => (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk n).toAddSubgroup)
    (ℓ - j) (Λ' ∘ Fin.natAdd j) θt E₂ (singOuterGen₂ Q G d hd j (ℓ - j) Λ' θ Kk kPaperScalarGen)
    (one_mem_singOuterGen₂ Q G d hd j (ℓ - j) Λ' θ Kk (one_mem_kPaperScalarGen (k := k))) OW
    (singStdGrading Q hQ G d hd j (Λ' ∘ Fin.castAdd (ℓ - j)) θh E₁ (kPaperZ j hj Q Λ θ Z) ℳ)
    (isGradedSing_singOuterW Q hQ G d hd j (ℓ - j) Λ' θ Kk (one_mem_kPaperScalarGen (k := k))
      (kPaperZ j hj Q Λ θ Z) ℳ (isGradedSing_kPaperZ j hj Q Λ θ G d hd hk hZ))
    (kPaperRightOuterHom j hj Q Λ θ hQ Λc ν₀ L' v) b ?_ hy
  intro i i' e t g m ht hg hm
  obtain ⟨i₁, i₂, h, c, rfl, hh, hc, rfl⟩ := hg
  change i₂ = 0 at hc
  subst hc
  have hin := kPaperRightInnerHom_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hm hv
  have key : kPaperRightOuterHom j hj Q Λ θ hQ Λc ν₀ L' v
      ((t ⊗ₜ[k] (h ⊗ₜ[k] c) : TensorProductAlgebra k Q (Λ' ∘ Fin.natAdd j) w₂ ⊗[k] E₂) •
        singStdUnit Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) θt E₂ OW m) =
      c • ((h ⊗ₜ[k] ((1 : Cp) ⊗ₜ[k] t) : PF) •
        kPaperRightInnerHom j hj Q Λ θ hQ Λc ν₀ L' v m) :=
    kPaperRightInputEquiv_smul j hj Q Λ θ hQ Λc ν₀ L' _ v t h c
  have hact := kPaperOuter_tmul_smul_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hh
    (SetLike.GradedOne.one_mem (A := tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀))
    ht hin
  have hfin := kPaperOuter_smul_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk c hact
  change kPaperRightOuterHom j hj Q Λ θ hQ Λc ν₀ L' v _ ∈
    kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk (i + (i₁ + 0) + e + b)
  rw [key]
  exact mem_of_degree_eq (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk)
    (show i₁ + 0 + i + (e + b) = i + (i₁ + 0) + e + b by ring) hfin

include hk hZ hℒkS in
/-- **`Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` is degree-preserving**, for the tensor product grading
of `Y ⊠ L`. -/
theorem kPaperRightInputEquiv_mem {n : ℤ} {x : MidSpect (k := k) (KPaperY j hj Q Λ θ hQ Z) L'}
    (hx : x ∈ tensorGrading (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk n) :
    kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z x ∈
      kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk n :=
  tensorGrading_map_mem (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk
    (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk)
    ((kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).restrictScalars k).toLinearMap
    (fun _ _ _ _ hy hv => kPaperRightOuterHom_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk
      ((mem_cutSpectInputGrading Q Λ' (stendhalGradingDatum Λ' G d hd) w₁ w₂ Kk kPaperScalarGen
        (one_mem_kPaperScalarGen (k := k))
        (kPaperY_cutSpectTmul_smul_mem j hj Q Λ θ hQ G d hd hk hZ)).1 hy) hv) hx

/-- **`Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` as a graded isomorphism**, for the tensor product grading
of `Y ⊠ L` and the grading of the outer standardizations of `Z ⊠ L`. -/
noncomputable def kPaperRightInputGradedEquiv [Decomposition ℳ] [Decomposition ℒk] :
    kCutInputGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) L'
        (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk ≃ᵍ[k]
      kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk :=
  letI := kPaperYDecomposition j hj Q Λ θ hQ G d hd hk hZ
  letI := kCutInputDecomposition j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) L'
    (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk
  letI := kPaperRightInputDecomposition j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk
  GradedEquiv.ofPreserves (ℳ := kCutInputGrading j hj Q Λ Λc w₁ w₂ ν₀
      (KPaperY j hj Q Λ θ hQ Z) L' (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk)
    ((kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).restrictScalars k)
    fun _ _ hx => kPaperRightInputEquiv_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hx

set_option hygiene false in
local notation "Gpb" => stendhalGradingDatum (plusBlockLabels Λ Λc j hj) G d hd
set_option hygiene false in
local notation "SP" => (plusStagedStd Q hQ Λ Λc j hj ν₀ θh θt).obj PTI

variable (Z) in
/-- **The grading of `S_+(Z ⊠ L)`**: the grading of the partial standardization of `λ⁺` with
three blocks (`blocksStdGrading`) of the graded outer standardizations of `Z ⊠ L`. -/
def kPaperPlusGrading (n : ℤ) : Submodule k SP :=
  (blocksStdGrading (plusBlockLabels Λ Λc j hj) Gpb w₁ ν₀ w₂ hQ
    (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) n).comap
      (kPaperStagedCarrier j hj Q Λ θ hQ Z Λc ν₀ L').symm.toLinearMap

include hℒkS in
/-- The map of three-block standardizations induced by `Y ⊠ L ≅ plusOuterStd (Z ⊠ L)` is
degree-preserving. -/
theorem kPaperRightStd_mem [Decomposition ℳ] [Decomposition ℒk] {n : ℤ}
    {x : KCutSource j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L'}
    (hx : x ∈ kCutSourceGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L' G d hd
      (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk n) :
    plusStandardMap Q Λ Λc j hj w₁ ν₀ w₂ hQ
        (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).toLinearMap x ∈
      blocksStdGrading (plusBlockLabels Λ Λc j hj) Gpb w₁ ν₀ w₂ hQ
        (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) n :=
  blocksStandardMap_preservesGrading (G := Gpb)
    (𝒩 := kCutInputGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) L'
      (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk)
    (𝒩' := kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk)
    (plusInputHom Q Λ Λc j hj w₁ ν₀ w₂
      (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).toLinearMap)
    (fun _ _ hy => (kPaperRightInputGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ
      ℒk).map_mem' hy) hx

include hℒkS in
/-- The inverse map of three-block standardizations is degree-preserving. -/
theorem kPaperRightStd_symm_mem [Decomposition ℳ] [Decomposition ℒk] {n : ℤ}
    {y : PlusStandard Q Λ Λc j hj w₁ ν₀ w₂ PW hQ}
    (hy : y ∈ blocksStdGrading (plusBlockLabels Λ Λc j hj) Gpb w₁ ν₀ w₂ hQ
      (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) n) :
    plusStandardMap Q Λ Λc j hj w₁ ν₀ w₂ hQ
        (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).symm.toLinearMap y ∈
      kCutSourceGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L' G d hd
        (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk n :=
  blocksStandardMap_preservesGrading (G := Gpb)
    (𝒩 := kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk)
    (𝒩' := kCutInputGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) L'
      (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk)
    (plusInputHom Q Λ Λc j hj w₁ ν₀ w₂
      (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z).symm.toLinearMap)
    (fun _ _ h => (kPaperRightInputGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ
      ℒk).symm_map_mem' h) hy

/-- The isomorphism of three-block standardizations induced by `Y ⊠ L ≅ plusOuterStd (Z ⊠ L)`,
as a graded isomorphism. -/
noncomputable def kPaperRightStdGradedEquiv [Decomposition ℳ] [Decomposition ℒk] :
    kCutSourceGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L' G d hd
        (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk ≃ᵍ[k]
      blocksStdGrading (plusBlockLabels Λ Λc j hj) Gpb w₁ ν₀ w₂ hQ
        (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) where
  toLinearEquiv := plusStandardEquiv Q Λ Λc j hj w₁ ν₀ w₂ hQ
    (kPaperRightInputEquiv j hj Q Λ θ hQ Λc ν₀ L' Z)
  map_mem' _ _ hx := kPaperRightStd_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hx
  symm_map_mem' _ _ hy := kPaperRightStd_symm_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hy

/-- The identification `kPaperStagedCarrier` maps the grading of the three-block
standardization into `kPaperPlusGrading`. -/
theorem kPaperStagedCarrier_mem {n : ℤ} {x : PlusStandard Q Λ Λc j hj w₁ ν₀ w₂ PW hQ}
    (hx : x ∈ blocksStdGrading (plusBlockLabels Λ Λc j hj) Gpb w₁ ν₀ w₂ hQ
      (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) n) :
    kPaperStagedCarrier j hj Q Λ θ hQ Z Λc ν₀ L' x ∈
      kPaperPlusGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk n :=
  show (kPaperStagedCarrier j hj Q Λ θ hQ Z Λc ν₀ L').symm
      (kPaperStagedCarrier j hj Q Λ θ hQ Z Λc ν₀ L' x) ∈ _ from
    ((kPaperStagedCarrier j hj Q Λ θ hQ Z Λc ν₀ L').symm_apply_apply x).symm ▸ hx

/-- The inverse of `kPaperStagedCarrier` maps `kPaperPlusGrading` into the grading of the
three-block standardization. -/
theorem kPaperStagedCarrier_symm_mem {n : ℤ} {y : SP}
    (hy : y ∈ kPaperPlusGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk n) :
    (kPaperStagedCarrier j hj Q Λ θ hQ Z Λc ν₀ L').symm y ∈
      blocksStdGrading (plusBlockLabels Λ Λc j hj) Gpb w₁ ν₀ w₂ hQ
        (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) n := hy

/-- The identification of the three-block standardization of `plusOuterStd (Z ⊠ L)` with
`S_+(Z ⊠ L)` (`kPaperStagedCarrier`), as a graded isomorphism. -/
def kPaperStagedGradedEquiv :
    blocksStdGrading (plusBlockLabels Λ Λc j hj) Gpb w₁ ν₀ w₂ hQ
        (kPaperRightInputGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) ≃ᵍ[k]
      kPaperPlusGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk where
  toLinearEquiv := kPaperStagedCarrier j hj Q Λ θ hQ Z Λc ν₀ L'
  map_mem' _ _ hx := kPaperStagedCarrier_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hx
  symm_map_mem' _ _ hy := kPaperStagedCarrier_symm_mem j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hy

/-- **Webster, arXiv:1309.3796v3, Lemma 7.19 (K), the right identification, graded**: the
identification `PlusStandard(Y ⊠ L) ≅ S_+(Z ⊠ L)` (`kPaperRightEquiv`) is an isomorphism of
graded `k`-modules, for the grading `kCutSourceGrading` of the left side (with the grading of
`Y` spanned by the standardizations of the two blocks) and `kPaperPlusGrading`. -/
noncomputable def kPaperRightGradedEquiv [Decomposition ℳ] [Decomposition ℒk] :
    kCutSourceGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L' G d hd
        (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk ≃ᵍ[k]
      kPaperPlusGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk :=
  (kPaperRightStdGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk).trans
    (kPaperStagedGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk)

theorem kPaperRightGradedEquiv_apply [Decomposition ℳ] [Decomposition ℒk]
    (x : KCutSource j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L') :
    kPaperRightGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk x =
      kPaperRightEquiv j hj Q Λ θ hQ Z Λc ν₀ L' x := rfl

end CupCap

end Categorification.Stendhal
