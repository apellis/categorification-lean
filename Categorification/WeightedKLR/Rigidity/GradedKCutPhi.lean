/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedKCutTarget
import Categorification.WeightedKLR.Rigidity.BlocksStandardIterUnit

/-!
# The comparison map of Lemma 7.19 (K) at the cut is homogeneous

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Lemma 7.19
(K), `K S(Z) ≅ S_+(Z ⊠ L)`, at the cut, with the gradings of §5 and §7.3.

The right side `S_+(Y ⊠ L')` carries the grading of the iterated partial standardization
(`blocksStdGrading`, the grading of `blocksStandardGFin`) of the tensor product grading of
`Y ⊠ L'` (`kCutInputGrading`). The left side `K^σ ⊗_{T^λ} S_cut(Y)` carries the grading
`kCutTargetGrading`, built from the grading of `K^{λ⁺}_λ` translated by `s`. The comparison map
`Φ : S_+(Y ⊠ L') → K^σ ⊗ S_cut(Y)` (`kCutPhi`) lowers degrees by `s`
(`kCutPhi_mem_kCutTargetGrading`): it is linear over `T^{λ⁺}`, which acts by graded maps on
both sides, and it sends the unit `1 ⊗ (y ⊠ v)` to `(∑ cap(·, n, v)) ⊗ (1 ⊗ y)`.

## Main definitions

* `Stendhal.CupCap.kCutInputGrading`: the tensor product grading of `Y ⊠ L'`.
* `Stendhal.CupCap.kCutSourceGrading`: the grading of `S_+(Y ⊠ L')`.

## Main results

* `Stendhal.CupCap.kCutPhi_mem_kCutTargetGrading`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra Categorification.Graded DirectSum MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ)
  (θ γ ν₀ : Multiset I)
  (Y : Type) [AddCommGroup Y] [Module k Y]
  [Module (cutFactorAlgebra Q (cutLabels j hj Λ) θ γ) Y]
  [IsScalarTower k (cutFactorAlgebra Q (cutLabels j hj Λ) θ γ) Y] (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']
  (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  (ℒ : ℤ → AddSubgroup (CapCoef Q Λc ν₀ L')) [Decomposition ℒ]
  (hbal : CapBalanced Λc ν₀ G d) (hℒ : IsGradedCoeff (Λc := Λc) (ν₀ := ν₀) G d hd ℒ)
  (𝒴 : ℤ → Submodule k Y) (ℒk : ℤ → Submodule k L')

set_option hygiene false in
local notation "Gpb" => stendhalGradingDatum (plusBlockLabels Λ Λc j hj) G d hd
set_option hygiene false in
local notation "KT" => KCutTarget j hj Q Λ Λc θ γ ν₀ Y hQ L'
set_option hygiene false in
local notation "KSrc" => KCutSource j hj Q Λ Λc θ γ ν₀ Y hQ L'
set_option hygiene false in
local notation "Pin" => PlusInput Q Λ Λc j hj θ ν₀ γ (MidSpect (k := k) Y L')

/-- **The grading of `Y ⊠ L'`**: the tensor product grading. -/
def kCutInputGrading : ℤ → Submodule k Pin := tensorGrading 𝒴 ℒk

/-- **The grading of the right side `S_+(Y ⊠ L')` of (K) at the cut**: the grading of the
iterated partial standardization with three blocks (the grading of `blocksStandardGFin`). -/
def kCutSourceGrading : ℤ → Submodule k KSrc :=
  blocksStdGrading (plusBlockLabels Λ Λc j hj) (Gpb) θ ν₀ γ hQ
    (kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk)

/-- The action of `T^{λ⁺}` on the left side, through the labels of the three blocks. -/
def kCutBlocksRep :
    TensorProductAlgebra k Q (plusBlockLabels Λ Λc j hj) (θ + (ν₀ + γ)) →ₐ[k]
      Module.End k KT :=
  (kCutRep j hj Q Λ Λc θ γ ν₀ Y hQ L').comp
    (castLabelsTensorProductAlgebra Q (plusBlock_card j hj) (plusLabels Λ Λc j hj)
      (θ + (ν₀ + γ))).toAlgHom

theorem kCutPhi_blocksStandardAction
    (t : TensorProductAlgebra k Q (plusBlockLabels Λ Λc j hj) (θ + (ν₀ + γ))) (u : KSrc) :
    kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L'
        (blocksStandardAction Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ _ hQ t u) =
      kCutBlocksRep j hj Q Λ Λc θ γ ν₀ Y hQ L' t (kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L' u) := by
  have h := kCutPhi_action j hj Q Λ Λc θ γ ν₀ Y hQ L'
    (castLabelsTensorProductAlgebra Q (plusBlock_card j hj) (plusLabels Λ Λc j hj)
      (θ + (ν₀ + γ)) t) u
  exact (congrArg (fun t' => kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L'
    (blocksStandardAction Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ _ hQ t' u))
      (AlgEquiv.symm_apply_apply (castLabelsTensorProductAlgebra Q (plusBlock_card j hj)
        (plusLabels Λ Λc j hj) (θ + (ν₀ + γ))) t)).symm.trans h

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
/-- `T^{λ⁺}` acts by graded maps on the left side, through the labels of the three blocks. -/
theorem kCutBlocksRep_mem (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a) {i e : ℤ}
    {t : TensorProductAlgebra k Q (plusBlockLabels Λ Λc j hj) (θ + (ν₀ + γ))}
    (ht : t ∈ tensorProductGrade (Gpb) (θ + (ν₀ + γ)) i) {x : KT}
    (hx : x ∈ kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ e) :
    kCutBlocksRep j hj Q Λ Λc θ γ ν₀ Y hQ L' t x ∈
      kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ (i + e) :=
  kCutRep_mem_kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
    (castLabelsTensorProductAlgebra_mem_grade (plusBlock_card j hj) (plusLabels Λ Λc j hj) G d hd
      ht) hx

/-- `Φ` on the units of `S_+(Y ⊠ L')` is homogeneous of degree `-s`. -/
theorem kCutPhi_plusStandardUnit_mem_of_mem (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)
    (hℒk : ∀ ⦃b : ℤ⦄ ⦃v : L'⦄, v ∈ ℒk b → toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v ∈ ℒ b)
    {i : ℤ} {n : Pin} (hn : n ∈ kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk i) :
    kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L' (plusStandardUnit hQ n) ∈
      kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ (i + -s) := by
  induction hn using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, b, y, v, rfl, hy, hv, rfl⟩ := ht
    exact kCutPhi_plusStandardUnit_mem j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ hy
      (hℒk hv)
  | zero =>
    convert zero_mem (kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
      (i + -s)) using 1
    exact (congrArg (kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L') (plusStandardUnit hQ).map_zero).trans
      (kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L').map_zero
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    exact (congrArg (kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L')
      ((plusStandardUnit (N := MidSpect (k := k) Y L') hQ).map_add x y)).trans
      ((kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L').map_add _ _)
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    exact (congrArg (kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L')
      ((plusStandardUnit (N := MidSpect (k := k) Y L') hQ).map_smul c x)).trans
      ((kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L').map_smul _ _)

/-- **The comparison map of (K) at the cut is homogeneous of degree `-s`**: `Φ` sends the
degree `e` part of `S_+(Y ⊠ L')` into the degree `e - s` part of `K^σ ⊗_{T^λ} S_cut(Y)`, for
the grading of `K^{λ⁺}_λ` translated by `s`. Hypotheses: symmetric crossing degrees `hΨ`
(for the horizontal reflections), and the grading `ℒ` of the cap coefficients restricts that
of `L'` (`hℒk`). -/
theorem kCutPhi_mem_kCutTargetGrading (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)
    (hℒk : ∀ ⦃b : ℤ⦄ ⦃v : L'⦄, v ∈ ℒk b → toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v ∈ ℒ b)
    {e : ℤ} {u : KSrc} (hu : u ∈ kCutSourceGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk e) :
    kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L' u ∈
      kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ (e + -s) := by
  have h := blocksStandard_map_mem_grade (plusBlockLabels Λ Λc j hj) (Gpb) θ ν₀ γ hQ
    (kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ)
    (σ := kCutBlocksRep j hj Q Λ Λc θ γ ν₀ Y hQ L')
    (fun _ _ _ _ ht hx => kCutBlocksRep_mem j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
      ht hx)
    (kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L')
    (kCutPhi_blocksStandardAction j hj Q Λ Λc θ γ ν₀ Y hQ L') (p := -s)
    (𝒩 := kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk)
    (fun _ n hn => by
      rw [blocksIterUnit_eq_blocksStandardUnit]
      exact kCutPhi_plusStandardUnit_mem_of_mem j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴
        ℒk s hΨ hℒk hn) hu
  exact h

end Categorification.Stendhal.CupCap
