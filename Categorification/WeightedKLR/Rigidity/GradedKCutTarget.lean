/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KCutData
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KCapSum
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KCutLift
import Categorification.WeightedKLR.Rigidity.CupCapGradedFunctor
import Categorification.WeightedKLR.Rigidity.GradedCutStandardMap
import Categorification.WeightedKLR.RedStrands.LastRedBlackGrading

/-!
# The grading of the left side of Lemma 7.19 (K) at the cut

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Lemma 7.19
(K), with the grading of `K^{λ⁺}_λ` of §7.3 (Definition 7.15 and the grading after it) and the
translation by `s` of the graded coevaluation functor (Definition 7.18,
`gradedCoevaluationFunctor`).

The left side of (K) at the cut is `K^σ ⊗_{T^λ} S_cut(Y)` (`KCutTarget`), a balanced tensor
product over `ℤ`. For a grading `𝒴` of `Y` and a translation `s ∈ ℤ`, its grading
(`kCutTargetGrading`) is the balanced tensor product grading of the grading of `K^σ` translated
by `s` (`reflCapGrade`, the grading `capGrade` of `K^{λ⁺}_λ` in degree `n + s`) and of the
grading of the partial standardization (`kCutStdGrading`, the grading of `cutStandardGFin`).
It is a grading of `k`-modules (`kCutTargetDecomposition`), and `T^{λ⁺}` acts by graded maps
(`smul_mem_kCutTargetGrading`) when the crossing degrees of the grading datum are symmetric.

## Main definitions

* `Stendhal.CupCap.reflCapGrade`: the translated grading of the reflection `K^σ`.
* `Stendhal.CupCap.kCutStdGrading`: the grading of `S_cut(Y)`.
* `Stendhal.CupCap.kCutTargetGrading`: the grading of `K^σ ⊗_{T^λ} S_cut(Y)`.

## Main results

* `Stendhal.CupCap.capSum_mem_reflCapGrade`: the cap generators at a position, for a
  coefficient of degree `r`, have degree `r - s`.
* `Stendhal.CupCap.tmul_mem_kCutTargetGrading`, `Stendhal.CupCap.smul_mem_kCutTargetGrading`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra Categorification.Graded DirectSum MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-! ### Relabelling and reweighting preserve degrees -/

section Cast

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- Reweighting the tensor product algebra along `ν = ν'` preserves degrees. -/
theorem castTensorProductAlgebra_mem_tensorProductGrade {ℓ : ℕ} {Λ : Fin ℓ → I →₀ ℕ}
    (G : GradingDatum (stendhalQ Q Λ)) {ν ν' : Multiset I} (h : ν = ν') {e : ℤ}
    {z : TensorProductAlgebra k Q Λ ν} (hz : z ∈ tensorProductGrade G ν e) :
    castTensorProductAlgebra Q Λ h z ∈ tensorProductGrade G ν' e := by
  subst h
  exact hz

/-- Relabelling the red strands along `n = n'` preserves degrees, for the gradings induced by
a grading of the black strands. -/
theorem castLabelsTensorProductAlgebra_mem_grade {n n' : ℕ} (h : n = n') (Λ : Fin n' → I →₀ ℕ)
    (G : GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i) {ν : Multiset I} {e : ℤ}
    {z : TensorProductAlgebra k Q (Λ ∘ Fin.cast h) ν}
    (hz : z ∈ tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.cast h) G d hd) ν e) :
    castLabelsTensorProductAlgebra Q h Λ ν z ∈
      tensorProductGrade (stendhalGradingDatum Λ G d hd) ν e := by
  subst h
  exact hz

/-- The inverse relabelling preserves degrees. -/
theorem castLabelsTensorProductAlgebra_symm_mem_grade {n n' : ℕ} (h : n = n')
    (Λ : Fin n' → I →₀ ℕ) (G : GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
    {ν : Multiset I} {e : ℤ} {z : TensorProductAlgebra k Q Λ ν}
    (hz : z ∈ tensorProductGrade (stendhalGradingDatum Λ G d hd) ν e) :
    (castLabelsTensorProductAlgebra Q h Λ ν).symm z ∈
      tensorProductGrade (stendhalGradingDatum (Λ ∘ Fin.cast h) G d hd) ν e := by
  subst h
  exact hz

omit [DecidableEq I] in
/-- The crossing degrees of the grading induced on the red and black strands are symmetric if
those of the black strands are. -/
theorem stendhalGradingDatum_degΨ_symm_of_symm {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ)
    (G : GradingDatum Q)
    (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i) (hsym : ∀ a b, G.degΨ a b = G.degΨ b a) :
    ∀ a b, (stendhalGradingDatum Λ G d hd).degΨ a b =
      (stendhalGradingDatum Λ G d hd).degΨ b a := by
  rintro (a | a) (b | b)
  · exact hsym a b
  · rfl
  · rfl
  · rfl

end Cast

/-! ### Transfer of decompositions to other scalars -/

section Transfer

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A decomposition of an `R`-module grading is a decomposition of the underlying grading by
subgroups. -/
@[instance_reducible] def restrictScalarsIntDecomposition (ℳ : ℤ → Submodule R M)
    [h : Decomposition ℳ] : Decomposition (fun n => (ℳ n).restrictScalars ℤ) :=
  ⟨h.decompose', h.left_inv, h.right_inv⟩

/-- A decomposition by subgroups is a decomposition by `ℤ`-submodules. -/
@[instance_reducible] def toIntSubmoduleDecomposition (ℳ : ℤ → AddSubgroup M)
    [h : Decomposition ℳ] : Decomposition (fun n => (ℳ n).toIntSubmodule) :=
  ⟨h.decompose', h.left_inv, h.right_inv⟩

end Transfer

/-! ### The translated grading of the reflection `K^σ` -/

namespace CupCap

section ReflectedCap

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {ν ν₀ : Multiset I}
  (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  (ℒ : ℤ → AddSubgroup L) [Decomposition ℒ]
  (hbal : CapBalanced Λc ν₀ G d) (hℒ : IsGradedCoeff (Λc := Λc) (ν₀ := ν₀) G d hd ℒ)

set_option hygiene false in
local notation "Gt" => stendhalGradingDatum Λ G d hd
set_option hygiene false in
local notation "Gb" => stendhalGradingDatum (plusLabels Λ Λc j hj) G d hd
set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀)
set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ ν

variable (j hj Λ ν) in
/-- The grading of `K^{λ⁺}_λ` as a grading of `ℤ`-submodules of the reflection `K^σ`. -/
def reflCapGradeZero (n : ℤ) : Submodule ℤ (ReflectedCap j hj Q Λ Λc ν ν₀ L) :=
  (capGrade Λ j hj ν G d hd ℒ hbal hℒ n).toIntSubmodule

variable (j hj Λ ν) in
/-- **The grading of the reflection `K^σ` translated by `s`**: in degree `n`, the degree
`n + s` part of `K^{λ⁺}_λ` (as for `coevGrade`). -/
def reflCapGrade (s : ℤ) : ℤ → Submodule ℤ (ReflectedCap j hj Q Λ Λc ν ν₀ L) :=
  shift (reflCapGradeZero j hj Λ ν G d hd ℒ hbal hℒ) (-s)

theorem mem_reflCapGrade {s n : ℤ} {z : ReflectedCap j hj Q Λ Λc ν ν₀ L} :
    z ∈ reflCapGrade j hj Λ ν G d hd ℒ hbal hℒ s n ↔
      (z : Cap k Q Λ Λc j hj ν ν₀ L) ∈ capGrade Λ j hj ν G d hd ℒ hbal hℒ (n + s) := by
  change z ∈ capGrade Λ j hj ν G d hd ℒ hbal hℒ (n - -s) ↔ _
  rw [sub_neg_eq_add]

instance reflCapGradeZeroDecomposition :
    Decomposition (reflCapGradeZero j hj Λ ν G d hd ℒ hbal hℒ) :=
  toIntSubmoduleDecomposition (capGrade Λ j hj ν G d hd ℒ hbal hℒ)

instance reflCapGradeDecomposition (s : ℤ) :
    Decomposition (reflCapGrade j hj Λ ν G d hd ℒ hbal hℒ s) :=
  inferInstanceAs (Decomposition (shift (reflCapGradeZero j hj Λ ν G d hd ℒ hbal hℒ) (-s)))

/-- `T^{λ⁺}` acts on `K^σ` by graded maps (through the horizontal reflection), for symmetric
crossing degrees. -/
theorem smul_mem_reflCapGrade (hsym : ∀ a b, G.degΨ a b = G.degΨ b a) {s i e : ℤ} {b : Tp}
    (hb : b ∈ tensorProductGrade (Gb) (ν + ν₀) i) {z : ReflectedCap j hj Q Λ Λc ν ν₀ L}
    (hz : z ∈ reflCapGrade j hj Λ ν G d hd ℒ hbal hℒ s e) :
    b • z ∈ reflCapGrade j hj Λ ν G d hd ℒ hbal hℒ s (i + e) := by
  rw [mem_reflCapGrade] at hz ⊢
  have hb' := tensorFlip_mem_grade (Gb)
    (stendhalGradingDatum_degΨ_symm_of_symm _ G d hd hsym) hb
  have h := capRightHom_mem_capGrade G d hd ℒ hbal hℒ hb' hz
  rw [← add_assoc] at h
  exact h

/-- `T^λ` acts on `K^σ` from the right by graded maps, for symmetric crossing degrees. -/
theorem op_smul_mem_reflCapGrade (hsym : ∀ a b, G.degΨ a b = G.degΨ b a) {s i e : ℤ} {t : T}
    (ht : t ∈ tensorProductGrade (Gt) ν i) {z : ReflectedCap j hj Q Λ Λc ν ν₀ L}
    (hz : z ∈ reflCapGrade j hj Λ ν G d hd ℒ hbal hℒ s e) :
    op t • z ∈ reflCapGrade j hj Λ ν G d hd ℒ hbal hℒ s (e + i) := by
  rw [mem_reflCapGrade] at hz ⊢
  have ht' := tensorFlip_mem_grade (Gt)
    (stendhalGradingDatum_degΨ_symm_of_symm _ G d hd hsym) ht
  have h := capLeftHom_mem_capGrade G d hd ℒ hbal hℒ ht' hz
  rw [show i + (e + s) = e + i + s by omega] at h
  exact h

/-- **The cap generators have the degree of their coefficient** in `K^{λ⁺}_λ`. -/
theorem capElt_mem_capGrade (s' : Seq (stendhalWeight ℓ ν))
    (n : Fin (Multiset.card (stendhalWeight ℓ ν) + 1)) {r : ℤ} {v : L} (hv : v ∈ ℒ r) :
    (Submodule.Quotient.mk (capElt 1 s' n v 1) : Cap k Q Λ Λc j hj ν ν₀ L) ∈
      capGrade Λ j hj ν G d hd ℒ hbal hℒ r := by
  refine mk_mem_capGrade G d hd ℒ hbal hℒ ?_
  rw [capElt, mk_act, map_one]
  have h := smul_mem_capTildeGrade G d hd ℒ hbal hℒ
    (envMk_mem_envGrade G d hd (SetLike.GradedOne.one_mem (A := stendhalGrade (Gt) ν))
      (SetLike.GradedOne.one_mem (A := stendhalGrade (Gb) (ν + ν₀))))
    (capMk_mem_capTildeGrade (j := j) (hj := hj) G d hd ℒ hbal hℒ (s', n) hv)
  rwa [zero_add, zero_add] at h

/-- **The sum of the cap generators at a position**, for a coefficient of degree `r`, has
degree `r - s` in the translated grading of `K^σ`. -/
theorem capSum_mem_reflCapGrade (s : ℤ) (n : Fin (Multiset.card (stendhalWeight ℓ ν) + 1))
    {r : ℤ} {v : L} (hv : v ∈ ℒ r) :
    capSum j hj Q Λ Λc ν ν₀ n v ∈ reflCapGrade j hj Λ ν G d hd ℒ hbal hℒ s (r - s) := by
  refine Submodule.sum_mem _ fun s' _ => ?_
  rw [mem_reflCapGrade, sub_add_cancel]
  exact capElt_mem_capGrade G d hd ℒ hbal hℒ s' n hv

end ReflectedCap

/-! ### The grading of `K^σ ⊗_{T^λ} S_cut(Y)` -/

section Target

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ)
  (θ γ ν₀ : Multiset I)
  (Y : Type) [AddCommGroup Y] [Module k Y]
  [Module (cutFactorAlgebra Q (cutLabels j hj Λ) θ γ) Y]
  [IsScalarTower k (cutFactorAlgebra Q (cutLabels j hj Λ) θ γ) Y] (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L']
  (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  (ℒ : ℤ → AddSubgroup (CapCoef Q Λc ν₀ L')) [Decomposition ℒ]
  (hbal : CapBalanced Λc ν₀ G d) (hℒ : IsGradedCoeff (Λc := Λc) (ν₀ := ν₀) G d hd ℒ)
  (𝒴 : ℤ → Submodule k Y)

set_option hygiene false in
local notation "Gt" => stendhalGradingDatum Λ G d hd
set_option hygiene false in
local notation "Gb" => stendhalGradingDatum (plusLabels Λ Λc j hj) G d hd
set_option hygiene false in
local notation "Gc" => stendhalGradingDatum (cutLabels j hj Λ) G d hd
set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ (θ + γ)
set_option hygiene false in
local notation "KT" => KCutTarget j hj Q Λ Λc θ γ ν₀ Y hQ L'
set_option hygiene false in
local notation "KS" => KCutStd j hj Q Λ θ γ Y hQ

/-- **The grading of the partial standardization at the cut**: the grading of
`cutStandardGFin` at the labels `cutLabels`. -/
def kCutStdGrading : ℤ → Submodule k KS :=
  cutStdGrading (cutLabels j hj Λ) (Gc) θ γ 𝒴

/-- The grading of the partial standardization at the cut, by `ℤ`-submodules. -/
def kCutStdGradingZ (n : ℤ) : Submodule ℤ KS :=
  (kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴 n).restrictScalars ℤ

/-- `T^λ(θ + γ)` acts on the graded partial standardization at the cut by graded maps. -/
theorem smul_mem_kCutStdGrading {i e : ℤ} {t : T} (ht : t ∈ tensorProductGrade (Gt) (θ + γ) i)
    {z : KS} (hz : z ∈ kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴 e) :
    t • z ∈ kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴 (i + e) :=
  cutStandardAction_mem_cutStdGrading hQ
    (castLabelsTensorProductAlgebra_symm_mem_grade (Nat.add_sub_of_le hj) Λ G d hd ht) hz

/-- The integers act on the reflection `K^σ` through `T^{λ⁺}` (the scalar tower of the balanced
tensor product over `ℤ`). -/
instance reflCap_intIsScalarTower :
    @IsScalarTower ℤ Tp (ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L'))
      Algebra.toSMul _ _ :=
  AddCommGroup.intIsScalarTower

variable (s : ℤ)

/-- **The grading of the left side of (K) at the cut**, by `ℤ`-submodules: the balanced tensor
product grading of the grading of `K^σ` translated by `s` and of `kCutStdGrading`. -/
def kCutTargetGradingZ : ℤ → Submodule ℤ KT :=
  balancedGrading Tp T (reflCapGrade j hj Λ (θ + γ) G d hd ℒ hbal hℒ s)
    (kCutStdGradingZ j hj Q Λ θ γ Y hQ G d hd 𝒴)

theorem tmul_mem_kCutTargetGradingZ {i e : ℤ} {z : ReflectedCap j hj Q Λ Λc (θ + γ) ν₀
    (CapCoef Q Λc ν₀ L')} (hz : z ∈ reflCapGrade j hj Λ (θ + γ) G d hd ℒ hbal hℒ s i)
    {y : KS} (hy : y ∈ kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴 e) :
    (BalancedTensor.tmul z y : KT) ∈
      kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s (i + e) :=
  tmul_mem_balancedGrading (B := Tp) (A := T) hz (show y ∈ kCutStdGradingZ j hj Q Λ θ γ Y hQ
    G d hd 𝒴 e from hy)

/-- `T^{λ⁺}` acts on the left side of (K) at the cut by graded maps. -/
theorem smul_mem_kCutTargetGradingZ (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a) {i e : ℤ} {b : Tp}
    (hb : b ∈ tensorProductGrade (Gb) ((θ + γ) + ν₀) i) {x : KT}
    (hx : x ∈ kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s e) :
    b • x ∈ kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s (i + e) := by
  have : SetLike.GradedSMul (fun i => (tensorProductGrade (Gb) ((θ + γ) + ν₀) i).restrictScalars ℤ)
      (reflCapGrade j hj Λ (θ + γ) G d hd ℒ hbal hℒ s) :=
    ⟨fun _ _ _ _ hb hz => smul_mem_reflCapGrade G d hd ℒ hbal hℒ hΨ hb hz⟩
  exact (gradedSMul_balanced (B := Tp) (A := T)
    (ℳ := reflCapGrade j hj Λ (θ + γ) G d hd ℒ hbal hℒ s)
    (𝒩 := kCutStdGradingZ j hj Q Λ θ γ Y hQ G d hd 𝒴)
    (fun i => (tensorProductGrade (Gb) ((θ + γ) + ν₀) i).restrictScalars ℤ)).smul_mem
      (show b ∈ (tensorProductGrade (Gb) ((θ + γ) + ν₀) i).restrictScalars ℤ from hb) hx

variable (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)

/-- **The grading of the left side of (K) at the cut**, as a grading of `k`-modules
(`k` acts through `T^{λ⁺}`). -/
def kCutTargetGrading (n : ℤ) : Submodule k KT where
  toAddSubmonoid :=
    (kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s n).toAddSubmonoid
  smul_mem' c x hx := by
    have h := smul_mem_kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
      (b := algebraMap k Tp c) (i := 0)
      (by rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (SetLike.GradedOne.one_mem
            (A := tensorProductGrade (Gb) ((θ + γ) + ν₀)))) hx
    rw [zero_add] at h
    exact h

theorem mem_kCutTargetGrading {n : ℤ} {x : KT} :
    x ∈ kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ n ↔
      x ∈ kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s n := Iff.rfl

theorem tmul_mem_kCutTargetGrading {i e : ℤ} {z : ReflectedCap j hj Q Λ Λc (θ + γ) ν₀
    (CapCoef Q Λc ν₀ L')} (hz : z ∈ reflCapGrade j hj Λ (θ + γ) G d hd ℒ hbal hℒ s i)
    {y : KS} (hy : y ∈ kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴 e) :
    (BalancedTensor.tmul z y : KT) ∈
      kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ (i + e) :=
  tmul_mem_kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hz hy

/-- **`T^{λ⁺}(θ + (ν₀ + γ))` acts on the graded left side of (K) at the cut by graded maps**
(`kCutRep`, through `θ + (ν₀ + γ) = (θ + γ) + ν₀`). -/
theorem kCutRep_mem_kCutTargetGrading {i e : ℤ}
    {t : TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (θ + (ν₀ + γ))}
    (ht : t ∈ tensorProductGrade (Gb) (θ + (ν₀ + γ)) i) {x : KT}
    (hx : x ∈ kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ e) :
    kCutRep j hj Q Λ Λc θ γ ν₀ Y hQ L' t x ∈
      kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ (i + e) :=
  smul_mem_kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
    (castTensorProductAlgebra_mem_tensorProductGrade (Gb) (plusWeight_eq θ γ ν₀) ht) hx

/-- **The image of a unit under `Φ` has degree shifted by `-s`**: for `y ∈ Y` of degree `a` and
a coefficient `v` of degree `b`, `(∑_s cap(s, n, v)) ⊗ (1 ⊗ y)` has degree `a + b - s`. -/
theorem capSum_tmul_kCutUnit_mem {a b : ℤ} {y : Y} (hy : y ∈ 𝒴 a) {v : L'}
    (hv : toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v ∈ ℒ b) :
    (BalancedTensor.tmul (capSum j hj Q Λ Λc (θ + γ) ν₀ (cutPos j hj θ γ)
        (toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v)) (kCutUnit j hj Q Λ θ γ Y hQ y) : KT) ∈
      kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ (a + b + -s) := by
  have h := tmul_mem_kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
    (capSum_mem_reflCapGrade G d hd ℒ hbal hℒ s (cutPos j hj θ γ) hv)
    (cutStandardUnit_mem_cutStdGrading (G := Gc) hy)
  rwa [show b - s + a = a + b + -s by omega] at h

/-- **`Φ` on the units is homogeneous of degree `-s`**: the comparison map `Φ` of (K) at the
cut (`kCutPhi`) sends the unit `1 ⊗ (y ⊠ v)` of `S_+(Y ⊠ L')`, for `y` of degree `a` and `v` of
degree `b`, to an element of degree `a + b - s`. -/
theorem kCutPhi_plusStandardUnit_mem [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']
    {a b : ℤ} {y : Y} (hy : y ∈ 𝒴 a) {v : L'}
    (hv : toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v ∈ ℒ b) :
    kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L' (plusStandardUnit hQ (midSpectTmul (k := k) y v)) ∈
      kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ (a + b + -s) := by
  rw [kCutPhi_unit]
  exact capSum_tmul_kCutUnit_mem j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ hy hv

section Decomposition

variable [Decomposition 𝒴]
  [h𝒴 : SetLike.GradedSMul (tensorGrading
    (tensorProductGrade (cutPrefixGrading (cutLabels j hj Λ) (Gc)) θ)
    (tensorProductGrade (cutSuffixGrading (cutLabels j hj Λ) (Gc)) γ)) 𝒴]

/-- The integers act on the reflection `K^σ` through `(T^λ)ᵐᵒᵖ`. -/
instance reflCap_intIsScalarTower_op :
    @IsScalarTower ℤ Tᵐᵒᵖ (ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L'))
      Algebra.toSMul _ _ :=
  AddCommGroup.intIsScalarTower

/-- The integers act on the partial standardization at the cut through `T^λ`. -/
instance kCutStd_intIsScalarTower : @IsScalarTower ℤ T KS Algebra.toSMul _ _ :=
  AddCommGroup.intIsScalarTower

instance kCutStdGradingDecomposition :
    Decomposition (kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴) :=
  cutStdDecomposition (cutLabels j hj Λ) (Gc) θ γ 𝒴

instance kCutStdGradingZDecomposition :
    Decomposition (kCutStdGradingZ j hj Q Λ θ γ Y hQ G d hd 𝒴) :=
  restrictScalarsIntDecomposition (kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴)

/-- The grading of `T^λ(θ + γ)` by `ℤ`-submodules, for the `ℤ`-module structure of the
`ℤ`-algebra `T^λ(θ + γ)`. -/
abbrev tensorGradeZ (i : ℤ) : @Submodule ℤ T _ _ Algebra.toModule :=
  @Submodule.restrictScalars ℤ k T _ _ _ Algebra.toModule _ _
    (by exact AddCommGroup.intIsScalarTower) (tensorProductGrade (Gt) (θ + γ) i)

instance tensorGradeZDecomposition : Decomposition (tensorGradeZ Q Λ θ γ G d hd) :=
  let h : Decomposition (tensorProductGrade (Gt) (θ + γ)) := inferInstance
  ⟨h.decompose', h.left_inv, h.right_inv⟩

instance kCutStdGradingZ_gradedSMul :
    SetLike.GradedSMul (tensorGradeZ Q Λ θ γ G d hd)
      (kCutStdGradingZ j hj Q Λ θ γ Y hQ G d hd 𝒴) :=
  ⟨fun _ _ _ _ ht hz => smul_mem_kCutStdGrading j hj Q Λ θ γ Y hQ G d hd 𝒴 ht hz⟩

/-- The grading of the left side of (K) at the cut by `ℤ`-submodules is a grading. -/
@[instance_reducible] noncomputable def kCutTargetGradingZDecomposition :
    Decomposition (kCutTargetGradingZ j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s) :=
  balancedDecomposition (tensorGradeZ Q Λ θ γ G d hd)
    (fun _ _ _ _ hm ht => op_smul_mem_reflCapGrade G d hd ℒ hbal hℒ hΨ ht hm)

/-- **The grading of the left side of (K) at the cut is a grading.** -/
@[instance_reducible] noncomputable def kCutTargetDecomposition :
    Decomposition (kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ) :=
  let h := kCutTargetGradingZDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
  ⟨h.decompose', h.left_inv, h.right_inv⟩

end Decomposition

end Target

end CupCap

end Categorification.Stendhal
