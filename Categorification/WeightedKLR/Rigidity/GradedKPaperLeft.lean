/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedKPaperS

/-!
# The left side of Lemma 7.19 (K) as a graded isomorphism

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Lemma 7.19
(K), `K S(Z) ≅ S_+(Z ⊠ L)`, with the gradings of §5 and §7.3: the left identification
`K^σ(S(Z)) ≅ K^σ(S_cut Y)` (`kPaperLeftEquiv`) is a graded isomorphism.

For a grading `ℳ` of `Z` by subgroups, closed under scalars, on which the generators of the two
blocks act by graded maps (`IsGradedKPaper`), and which is a grading:

* the grading of the standardizations `Y` of the two blocks is a grading on which the two
  blocks act by graded maps (`kPaperYDecomposition`, `kPaperY_gradedSMul`);
* the grading of the standardization in stages `S(Z)` (`kPaperSGrading`) is a grading on which
  `T^λ(θ_h + θ_t)` acts by graded maps (`kPaperSDecomposition`, `kPaperS_gradedSMul`), and
  `S(Z) ≅ S_cut(Y)` is a graded isomorphism (`kPaperSGradedEquiv`);
* the balanced tensor product grading of `K^σ(S(Z))` (`kPaperLeftGrading`, the reflection
  translated by `s`) is a grading of `k`-modules (`kPaperLeftDecomposition`) and
  `K^σ(S(Z)) ≅ K^σ(S_cut Y)` is a graded isomorphism onto `kCutTargetGrading`
  (`kPaperLeftGradedEquiv`).

## Main definitions

* `Stendhal.CupCap.kPaperYGrading`, `Stendhal.CupCap.kPaperSGrading`,
  `Stendhal.CupCap.kPaperLeftGrading`: the gradings.
* `Stendhal.CupCap.kPaperSGradedEquiv`, `Stendhal.CupCap.kPaperLeftGradedEquiv`: the graded
  isomorphisms.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory KLR KLRAlgebra TypeA Categorification.Graded DirectSum MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower
attribute [local instance high] CommRing.toCommSemiring

section Outer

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
/-- **The two blocks and the spectator act on the graded standardizations of the two blocks by
graded maps**, with the gradings of the blocks restricted from the grading of all red
strands. -/
theorem singOuter_cutSpectTmul_smul_mem ⦃i₁ i₂ i' j' : ℤ⦄
    ⦃t : TensorProductAlgebra k Q (Λ ∘ Fin.castAdd r) (singWeight j (θ ∘ Fin.castAdd r))⦄
    ⦃l : TensorProductAlgebra k Q (Λ ∘ Fin.natAdd j) (singWeight r (θ ∘ Fin.natAdd j))⦄
    ⦃e : E⦄ ⦃y : (singOuter Q hQ j r Λ θ E).obj M⦄
    (ht : t ∈ tensorProductGrade (cutPrefixGrading Λ (stendhalGradingDatum Λ G d hd))
      (singWeight j (θ ∘ Fin.castAdd r)) i₁)
    (hl : l ∈ tensorProductGrade (cutSuffixGrading Λ (stendhalGradingDatum Λ G d hd))
      (singWeight r (θ ∘ Fin.natAdd j)) i₂) (he : e ∈ S i')
    (hy : y ∈ singOuterGrading Q hQ G d hd j r Λ θ E M ℳ j') :
    cutSpectTmul Q Λ (singWeight j (θ ∘ Fin.castAdd r)) (singWeight r (θ ∘ Fin.natAdd j)) E
      (t ⊗ₜ[k] l) e • y ∈ singOuterGrading Q hQ G d hd j r Λ θ E M ℳ (i₁ + i₂ + i' + j') :=
  singOuter_tmul_smul_mem Q hQ G d hd j r Λ θ E h1 M ℳ hM
    (tensorProductGrade_mem_of_eq (redSubfamilyGrading_stendhalGradingDatum Λ _
      (Fin.castAdd_injective j r) G d hd) ht)
    (tensorProductGrade_mem_of_eq (redSubfamilyGrading_stendhalGradingDatum Λ _
      (Fin.natAdd_injective r j) G d hd) hl) he hy

end Outer

namespace CupCap

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  (θ : Fin (j + (ℓ - j)) → Multiset I) (hQ : KLRSymm Q)
  (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)

set_option hygiene false in
local notation "Λ'" => cutLabels j hj Λ
set_option hygiene false in
local notation "w₁" => singWeight j (θ ∘ Fin.castAdd (ℓ - j))
set_option hygiene false in
local notation "w₂" => singWeight (ℓ - j) (θ ∘ Fin.natAdd j)
set_option hygiene false in
local notation "Kk" => AlgCat.of k k
set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ (w₁ + w₂)
set_option hygiene false in
local notation "Gt" => stendhalGradingDatum Λ G d hd
set_option hygiene false in
local notation "Gc" => stendhalGradingDatum (cutLabels j hj Λ) G d hd

variable {Z : ModuleCat (kPaperAlg j hj Q Λ θ)} {ℳ : ℤ → AddSubgroup Z}
  (hk : ∀ (c : k) ⦃e : ℤ⦄ ⦃m : Z⦄, m ∈ ℳ e → c • m ∈ ℳ e)
  (hZ : IsGradedKPaper j hj Q Λ θ G d hd Z ℳ)

variable (Z ℳ) in
/-- **The grading of the standardizations `Y` of the two blocks of `Z`**: the submodules
spanned by the grading of the standardizations of the two blocks. -/
abbrev kPaperYGrading : ℤ → Submodule k (KPaperY j hj Q Λ θ hQ Z) :=
  cutSpectInputGrading Q Λ' w₁ w₂ Kk ((singOuter Q hQ j (ℓ - j) Λ' θ Kk).obj
    (kPaperZ j hj Q Λ θ Z)) (singOuterGrading Q hQ G d hd j (ℓ - j) Λ' θ Kk
      (kPaperZ j hj Q Λ θ Z) ℳ)

include hk hZ in
/-- The two blocks act on the standardizations of the two blocks of `Z` by graded maps. -/
theorem kPaperY_cutSpectTmul_smul_mem :
    ∀ ⦃i₁ i₂ i' j' : ℤ⦄ ⦃t : TensorProductAlgebra k Q (Λ' ∘ Fin.castAdd (ℓ - j)) w₁⦄
      ⦃l : TensorProductAlgebra k Q (Λ' ∘ Fin.natAdd j) w₂⦄ ⦃e : Kk⦄
      ⦃y : (singOuter Q hQ j (ℓ - j) Λ' θ Kk).obj (kPaperZ j hj Q Λ θ Z)⦄,
      t ∈ tensorProductGrade (cutPrefixGrading Λ' (Gc)) w₁ i₁ →
      l ∈ tensorProductGrade (cutSuffixGrading Λ' (Gc)) w₂ i₂ → e ∈ kPaperScalarGen i' →
      y ∈ singOuterGrading Q hQ G d hd j (ℓ - j) Λ' θ Kk (kPaperZ j hj Q Λ θ Z) ℳ j' →
      cutSpectTmul Q Λ' w₁ w₂ Kk (t ⊗ₜ[k] l) e • y ∈
        singOuterGrading Q hQ G d hd j (ℓ - j) Λ' θ Kk (kPaperZ j hj Q Λ θ Z) ℳ
          (i₁ + i₂ + i' + j') :=
  singOuter_cutSpectTmul_smul_mem Q hQ G d hd j (ℓ - j) Λ' θ Kk
    (one_mem_kPaperScalarGen (k := k)) (kPaperZ j hj Q Λ θ Z) ℳ
    (isGradedSing_kPaperZ j hj Q Λ θ G d hd hk hZ)

include hk hZ in
/-- **The two blocks act on the graded standardizations `Y` of the two blocks by graded
maps.** -/
theorem kPaperY_gradedSMul :
    SetLike.GradedSMul (tensorGrading (tensorProductGrade (cutPrefixGrading Λ' (Gc)) w₁)
      (tensorProductGrade (cutSuffixGrading Λ' (Gc)) w₂))
      (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) :=
  cutSpectInput_gradedSMul Q Λ' (Gc) w₁ w₂ Kk kPaperScalarGen (one_mem_kPaperScalarGen (k := k))
    (kPaperY_cutSpectTmul_smul_mem j hj Q Λ θ hQ G d hd hk hZ)

/-- **The grading of the standardizations `Y` of the two blocks is a grading.** -/
@[instance_reducible] noncomputable def kPaperYDecomposition [Decomposition ℳ] :
    Decomposition (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) :=
  letI := singOuterDecomposition Q hQ G d hd j (ℓ - j) Λ' θ Kk
    (one_mem_kPaperScalarGen (k := k)) (kPaperZ j hj Q Λ θ Z) ℳ
    (isGradedSing_kPaperZ j hj Q Λ θ G d hd hk hZ)
  cutSpectInputDecomposition Q Λ' (Gc) w₁ w₂ Kk kPaperScalarGen
    (one_mem_kPaperScalarGen (k := k)) (kPaperY_cutSpectTmul_smul_mem j hj Q Λ θ hQ G d hd hk hZ)

variable (Z ℳ) in
/-- **The grading of the standardization in stages `S(Z)`**, by `ℤ`-submodules: the grading
`singStdGrading` of the standardization in stages of all red strands. -/
def kPaperSGrading (e : ℤ) : Submodule ℤ (KPaperS j hj Q Λ θ hQ Z) :=
  AddSubgroup.toIntSubmodule (singStdGrading Q hQ G d hd (j + (ℓ - j)) Λ' θ Kk
    ((ModuleCat.restrictScalars (singSplit Q j (ℓ - j) Λ' θ Kk).toRingHom).obj
      (kPaperZ j hj Q Λ θ Z)) ℳ e)

include hk hZ in
/-- The singleton blocks act on the restriction of `Z` along the splitting by graded maps. -/
theorem isGradedSing_kPaperSplit :
    IsGradedSing Q G d hd (j + (ℓ - j)) Λ' θ Kk kPaperScalarGen
      ((ModuleCat.restrictScalars (singSplit Q j (ℓ - j) Λ' θ Kk).toRingHom).obj
        (kPaperZ j hj Q Λ θ Z)) ℳ :=
  isGradedSing_singSplit Q G d hd j (ℓ - j) Λ' θ Kk kPaperScalarGen (kPaperZ j hj Q Λ θ Z) ℳ
    (isGradedSing_kPaperZ j hj Q Λ θ G d hd hk hZ)

/-- **The grading of the standardization in stages `S(Z)` is a grading.** -/
@[instance_reducible] noncomputable def kPaperSDecomposition [Decomposition ℳ] :
    Decomposition (kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ) :=
  let h := singStdDecomposition Q hQ G d hd (j + (ℓ - j)) Λ' θ Kk kPaperScalarGen
    (one_mem_kPaperScalarGen (k := k))
    ((ModuleCat.restrictScalars (singSplit Q j (ℓ - j) Λ' θ Kk).toRingHom).obj
      (kPaperZ j hj Q Λ θ Z)) ℳ (isGradedSing_kPaperSplit j hj Q Λ θ G d hd hk hZ)
  ⟨h.decompose', h.left_inv, h.right_inv⟩

/-- The inverse reweighting of the tensor product algebra preserves degrees. -/
theorem castTensorProductAlgebra_symm_mem_grade {n : ℕ} {Λ₀ : Fin n → I →₀ ℕ}
    (G₀ : GradingDatum (stendhalQ Q Λ₀)) {ν ν' : Multiset I} (h : ν = ν') {e : ℤ}
    {z : TensorProductAlgebra k Q Λ₀ ν'} (hz : z ∈ tensorProductGrade G₀ ν' e) :
    (castTensorProductAlgebra Q Λ₀ h).symm z ∈ tensorProductGrade G₀ ν e := by
  subst h
  exact hz

include hk hZ in
/-- **`T^λ(θ_h + θ_t)` acts on the graded standardization in stages `S(Z)` by graded maps.** -/
theorem kPaperS_smul_mem {i e : ℤ} {t : T} (ht : t ∈ tensorProductGrade (Gt) (w₁ + w₂) i)
    {m : KPaperS j hj Q Λ θ hQ Z} (hm : m ∈ kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ e) :
    t • m ∈ kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ (i + e) := by
  have ht' := castTensorProductAlgebra_symm_mem_grade Q (Gc) (singWeight_add j (ℓ - j) θ)
    (castLabelsTensorProductAlgebra_symm_mem_grade (Nat.add_sub_of_le hj) Λ G d hd ht)
  have h := singStd_tmul_smul_mem Q hQ G d hd (j + (ℓ - j)) Λ' θ Kk kPaperScalarGen
    (one_mem_kPaperScalarGen (k := k))
    ((ModuleCat.restrictScalars (singSplit Q j (ℓ - j) Λ' θ Kk).toRingHom).obj
      (kPaperZ j hj Q Λ θ Z)) ℳ (isGradedSing_kPaperSplit j hj Q Λ θ G d hd hk hZ) ht'
    (one_mem_kPaperScalarGen (k := k)) hm
  rw [add_zero] at h
  exact h

/-- The integers act on the standardization in stages through `T^λ(θ_h + θ_t)`. -/
instance kPaperS_intIsScalarTower :
    @IsScalarTower ℤ T (KPaperS j hj Q Λ θ hQ Z) Algebra.toSMul _ _ :=
  AddCommGroup.intIsScalarTower

include hk hZ in
/-- `T^λ(θ_h + θ_t)` acts on the graded `S(Z)` by graded maps, as a `GradedSMul`. -/
theorem kPaperS_gradedSMul :
    SetLike.GradedSMul (tensorGradeZ Q Λ w₁ w₂ G d hd)
      (kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ) :=
  ⟨fun _ _ _ _ ht hm => kPaperS_smul_mem j hj Q Λ θ hQ G d hd hk hZ ht hm⟩

include hk hZ in
/-- **`S(Z) ≅ S_cut(Y)` preserves degrees**, for the gradings by `ℤ`-submodules. -/
theorem kPaperSEquiv_preservesGrading :
    PreservesGrading (kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ)
      (kCutStdGradingZ j hj Q Λ w₁ w₂ (KPaperY j hj Q Λ θ hQ Z) hQ G d hd
        (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ))
      (kPaperSEquiv j hj Q Λ θ hQ Z).toLinearMap :=
  fun _ _ hm => kPaperSEquiv_mem_grade j hj Q Λ θ hQ G d hd hk hZ hm

/-- **`S(Z) ≅ S_cut(Y)` is a graded isomorphism** (Webster, arXiv:1309.3796v3, proof of
Lemma 7.19 (K)), for the gradings by `ℤ`-submodules. -/
noncomputable def kPaperSGradedEquiv [Decomposition ℳ] :
    kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ ≃ᵍ[T]
      kCutStdGradingZ j hj Q Λ w₁ w₂ (KPaperY j hj Q Λ θ hQ Z) hQ G d hd
        (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) :=
  letI := kPaperSDecomposition j hj Q Λ θ hQ G d hd hk hZ
  letI := kPaperYDecomposition j hj Q Λ θ hQ G d hd hk hZ
  letI := kPaperY_gradedSMul j hj Q Λ θ hQ G d hd hk hZ
  GradedEquiv.ofPreserves (kPaperSEquiv j hj Q Λ θ hQ Z)
    (kPaperSEquiv_preservesGrading j hj Q Λ θ hQ G d hd hk hZ)

/-! ### The grading of the left side `K^σ(S(Z))` -/

section Left

variable (Λc : Fin 2 → I →₀ ℕ) (ν₀ : Multiset I) (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']
  (ℒ : ℤ → AddSubgroup (CapCoef Q Λc ν₀ L')) [Decomposition ℒ]
  (hbal : CapBalanced Λc ν₀ G d) (hℒ : IsGradedCoeff (Λc := Λc) (ν₀ := ν₀) G d hd ℒ) (s : ℤ)

set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((w₁ + w₂) + ν₀)
set_option hygiene false in
local notation "Gb" => stendhalGradingDatum (plusLabels Λ Λc j hj) G d hd
set_option hygiene false in
local notation "KL" => KPaperLeft j hj Q Λ θ hQ Z Λc ν₀ L'

variable (Z ℳ) in
/-- **The grading of the left side `K^σ(S(Z))` of (K)**, by `ℤ`-submodules: the balanced tensor
product grading of the grading of `K^σ` translated by `s` and of `kPaperSGrading`. -/
def kPaperLeftGradingZ : ℤ → Submodule ℤ KL :=
  balancedGrading Tp T (reflCapGrade j hj Λ (w₁ + w₂) G d hd ℒ hbal hℒ s)
    (kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ)

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
/-- `T^{λ⁺}` acts on the graded left side `K^σ(S(Z))` by graded maps. -/
theorem smul_mem_kPaperLeftGradingZ (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a) {i e : ℤ} {b : Tp}
    (hb : b ∈ tensorProductGrade (Gb) ((w₁ + w₂) + ν₀) i) {x : KL}
    (hx : x ∈ kPaperLeftGradingZ j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' ℒ hbal hℒ s e) :
    b • x ∈ kPaperLeftGradingZ j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' ℒ hbal hℒ s (i + e) := by
  have : SetLike.GradedSMul
      (fun i => (tensorProductGrade (Gb) ((w₁ + w₂) + ν₀) i).restrictScalars ℤ)
      (reflCapGrade j hj Λ (w₁ + w₂) G d hd ℒ hbal hℒ s) :=
    ⟨fun _ _ _ _ hb hz => smul_mem_reflCapGrade G d hd ℒ hbal hℒ hΨ hb hz⟩
  exact (gradedSMul_balanced (B := Tp) (A := T)
    (ℳ := reflCapGrade j hj Λ (w₁ + w₂) G d hd ℒ hbal hℒ s)
    (𝒩 := kPaperSGrading j hj Q Λ θ hQ G d hd Z ℳ)
    (fun i => (tensorProductGrade (Gb) ((w₁ + w₂) + ν₀) i).restrictScalars ℤ)).smul_mem
      (show b ∈ (tensorProductGrade (Gb) ((w₁ + w₂) + ν₀) i).restrictScalars ℤ from hb) hx

variable (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)

variable (Z ℳ) in
/-- **The grading of the left side `K^σ(S(Z))` of (K)**, as a grading of `k`-modules (`k` acts
through `T^{λ⁺}`). -/
def kPaperLeftGrading (n : ℤ) : Submodule k KL where
  toAddSubmonoid :=
    (kPaperLeftGradingZ j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' ℒ hbal hℒ s n).toAddSubmonoid
  smul_mem' c x hx := by
    have h := smul_mem_kPaperLeftGradingZ j hj Q Λ θ hQ G d hd Λc ν₀ L' ℒ hbal hℒ s hΨ
      (b := algebraMap k Tp c) (i := 0)
      (by rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (SetLike.GradedOne.one_mem
            (A := tensorProductGrade (Gb) ((w₁ + w₂) + ν₀)))) hx
    rw [zero_add] at h
    exact h

/-- **The grading of the left side `K^σ(S(Z))` of (K) is a grading.** -/
@[instance_reducible] noncomputable def kPaperLeftDecomposition [Decomposition ℳ] :
    Decomposition (kPaperLeftGrading j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' ℒ hbal hℒ s hΨ) :=
  letI := kPaperSDecomposition j hj Q Λ θ hQ G d hd hk hZ
  letI := kPaperS_gradedSMul j hj Q Λ θ hQ G d hd hk hZ
  let h : Decomposition (kPaperLeftGradingZ j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' ℒ hbal hℒ s) :=
    balancedDecomposition (tensorGradeZ Q Λ w₁ w₂ G d hd)
      (fun _ _ _ _ hm ht => op_smul_mem_reflCapGrade G d hd ℒ hbal hℒ hΨ ht hm)
  ⟨h.decompose', h.left_inv, h.right_inv⟩

/-- **The left identification of Lemma 7.19 (K) is a graded isomorphism** (Webster,
arXiv:1309.3796v3, proof of Lemma 7.19 (K)): `K^σ(S(Z)) ≅ K^σ(S_cut Y)` (`kPaperLeftEquiv`)
maps the balanced tensor product grading of `K^σ(S(Z))` onto that of `K^σ(S_cut Y)`
(`kCutTargetGrading`), both with the reflection translated by `s`. Hypotheses: `ℳ` is a grading
of `Z` closed under scalars (`hk`) on which the generators of the two blocks act by graded maps
(`hZ`), and the crossing degrees are symmetric (`hΨ`). -/
noncomputable def kPaperLeftGradedEquiv [Decomposition ℳ] :
    kPaperLeftGrading j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' ℒ hbal hℒ s hΨ ≃ᵍ[k]
      kCutTargetGrading j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L' G d hd ℒ hbal hℒ
        (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) s hΨ where
  toLinearEquiv := (kPaperLeftEquiv j hj Q Λ θ hQ Z Λc ν₀ L').restrictScalars k
  map_mem' _ _ hx := mapRight_mem_balancedGrading (B := Tp) (A := T)
    (fun _ _ hy => (kPaperSGradedEquiv j hj Q Λ θ hQ G d hd hk hZ).map_mem' hy) hx
  symm_map_mem' _ _ hy := mapRight_mem_balancedGrading (B := Tp) (A := T)
    (fun _ _ hy => (kPaperSGradedEquiv j hj Q Λ θ hQ G d hd hk hZ).symm_map_mem' hy) hy

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
theorem kPaperLeftGradedEquiv_apply [Decomposition ℳ] (x : KL) :
    kPaperLeftGradedEquiv j hj Q Λ θ hQ G d hd hk hZ Λc ν₀ L' ℒ hbal hℒ s hΨ x =
      kPaperLeftEquiv j hj Q Λ θ hQ Z Λc ν₀ L' x := rfl

end Left

end CupCap

end Categorification.Stendhal
