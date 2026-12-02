/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockICTranspose

/-!
# Right orthogonality for induction from the right black-block corner

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. In the mirrored
orthogonality calculation used to expand the trace proof, induction from the corner
with the black block to the right of the window is coinduction from the corner with
that block to its left. The transposed trace pairing and the trace-dual end generators
give right orthogonality to every module annihilated by the left corner idempotent.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR TypeA Equiv
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u

variable {I : Type} [DecidableEq I] {k : Type u} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {ν ν₀ : Multiset I}
  {ρ₁ : Perm (Fin (Multiset.card (stendhalWeight 0 ν))) → List ℕ}
  {ρ₂ : Perm (Fin (Multiset.card (stendhalWeight 2 ν₀))) → List ℕ}
  {ρ₃ : Perm (Fin (Multiset.card (stendhalWeight (0 + 2) (ν + ν₀)))) → List ℕ}
  [DecidableEq (EndGen ν₀ ρ₁)]
  (hQ : KLRSymm Q)
  (hρ₁ : ∀ a, IsReduced (Multiset.card (stendhalWeight 0 ν)) (ρ₁ a) ∧
    wordProd (Multiset.card (stendhalWeight 0 ν)) (ρ₁ a) = a)
  (hρ₂ : ∀ b, IsReduced (Multiset.card (stendhalWeight 2 ν₀)) (ρ₂ b) ∧
    wordProd (Multiset.card (stendhalWeight 2 ν₀)) (ρ₂ b) = b)
  (hρ₃ : ∀ w, IsReduced (Multiset.card (stendhalWeight (0 + 2) (ν + ν₀))) (ρ₃ w) ∧
    wordProd (Multiset.card (stendhalWeight (0 + 2) (ν + ν₀))) (ρ₃ w) = w)

local notation "T" => StendhalAlgebra k Q Λ ν
local notation "Tc" => StendhalAlgebra k Q Λc ν₀
local notation "Tp" => StendhalAlgebra k Q (plusLabels Λ Λc 0 le_rfl) (ν + ν₀)
local notation "B" => T ⊗[k] Tc
local notation "leftEmbed" => blockTensor Q Λ Λc ν ν₀
local notation "rightEmbed" => blockTensorSwap Q Λ Λc ν ν₀
local notation "τ" => blockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃

private theorem blockTrace_mul_rightEmbed (x : Tp) (d : B) :
    τ (x * rightEmbed d) = τ x * d := by
  rw [blockTensorSwap_apply, blockTrace_mul_blockTensorR, tensorComm_tensorComm]

section DualBasis

variable [DecidableEq (FrontGen 0 ν ν₀)]

private def dualWindowGen (c : FrontGen 0 ν ν₀) : Tp :=
  (dualElt Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ c).1

private def dualWindowCoord (c : FrontGen 0 ν ν₀) : Tp →ₗ[k] B :=
  LinearMap.comp τ (LinearMap.mulRight k (frontRightGen Q Λ Λc ρ₃ c).1)

omit [DecidableEq (FrontGen 0 ν ν₀)] in
include hQ hρ₁ hρ₂ hρ₃ in
private theorem dualWindowCoord_mul (c : FrontGen 0 ν ν₀) (d : B) (y : Tp) :
    dualWindowCoord hQ hρ₁ hρ₂ hρ₃ c (leftEmbed d * y) =
      d * dualWindowCoord hQ hρ₁ hρ₂ hρ₃ c y := by
  change τ ((leftEmbed d * y) * (frontRightGen Q Λ Λc ρ₃ c).1) =
    d * τ (y * (frontRightGen Q Λ Λc ρ₃ c).1)
  rw [mul_assoc, blockTrace_blockTensor_mul]

include hQ hρ₁ hρ₂ hρ₃ in
private theorem blockTensor_one_mul_eq_sum_dualWindow [Fintype (FrontGen 0 ν ν₀)]
    (y : Tp) :
    leftEmbed 1 * y = ∑ c, leftEmbed (dualWindowCoord hQ hρ₁ hρ₂ hρ₃ c y) *
      dualWindowGen hQ hρ₁ hρ₂ hρ₃ c := by
  classical
  let yL := endProj Q Λ Λc ν ν₀ y
  have hsum := congrArg Subtype.val (sum_smul_dualElt hQ hρ₁ hρ₂ hρ₃ yL)
  rw [Submodule.coe_sum] at hsum
  rw [show leftEmbed 1 * y = yL.1 by
    rw [show yL.1 = (endProj Q Λ Λc ν ν₀ y).1 from rfl, endProj_apply, blockTensor_one]]
  refine hsum.symm.trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [smul_endCorner_coe]
  change leftEmbed (τ (yL.1 * (frontRightGen Q Λ Λc ρ₃ c).1)) * _ =
    leftEmbed (τ (y * (frontRightGen Q Λ Λc ρ₃ c).1)) * _
  rw [show yL.1 = (endProj Q Λ Λc ν ν₀ y).1 from rfl, endProj_apply, ← blockTensor_one,
    mul_assoc, blockTrace_blockTensor_mul, one_mul, dualWindowGen]

end DualBasis

include hQ hρ₁ hρ₂ hρ₃ in
private theorem exists_blockTrace_mul (G : Tp →ₗ[k] B)
    (hG : ∀ d y, G (leftEmbed d * y) = d * G y) :
    ∃ z : Tp, z * rightEmbed 1 = z ∧ ∀ y, τ (y * z) = G y := by
  obtain ⟨z, ⟨hz, hzG⟩, -⟩ := existsUnique_mul_blockTrace_eq hQ hρ₁ hρ₂ hρ₃ G hG
  exact ⟨z, by rwa [blockTensorSwap_one], hzG⟩

include hQ hρ₁ hρ₂ hρ₃ in
private theorem eq_zero_of_blockTrace_mul (z : Tp) (hz : z * rightEmbed 1 = z)
    (hzero : ∀ y, τ (y * z) = 0) : z = 0 := by
  have h := existsUnique_mul_blockTrace_eq hQ hρ₁ hρ₂ hρ₃ (0 : Tp →ₗ[k] B)
    (fun d y => by rw [LinearMap.zero_apply, LinearMap.zero_apply, mul_zero])
  rw [blockTensorSwap_one] at hz
  refine h.unique ⟨hz, fun y => hzero y⟩ ⟨zero_mul _, fun y => ?_⟩
  rw [LinearMap.zero_apply, mul_zero, map_zero]

variable (V : Type u) [AddCommGroup V] [Module k V]
  [Module (StendhalAlgebra k Q Λ ν ⊗[k] StendhalAlgebra k Q Λc ν₀) V]
  [IsScalarTower k (StendhalAlgebra k Q Λ ν ⊗[k] StendhalAlgebra k Q Λc ν₀) V]

private def inducedFrontCornerEquiv :
    BalancedTensor k Tp B (CornerLeftIdeal (k := k) (A := Tp) (D := B) rightEmbed) V ≃ₗ[Tp]
      CornerCoindAlong (leftEmbed 1) leftEmbed V := by
  classical
  let _ : Fintype (FrontGen 0 ν ν₀) := Fintype.ofFinite _
  let comparison := inducedCornerEquiv (k := k) (A := Tp) (D := B)
    (ι := rightEmbed) (δ := leftEmbed) (V := V) (J := FrontGen 0 ν ν₀) τ
    (blockTrace_mul_rightEmbed hQ hρ₁ hρ₂ hρ₃)
    (blockTrace_blockTensor_mul hQ hρ₁ hρ₂ hρ₃)
    (dualWindowGen hQ hρ₁ hρ₂ hρ₃) (dualWindowCoord hQ hρ₁ hρ₂ hρ₃)
    (dualWindowCoord_mul hQ hρ₁ hρ₂ hρ₃) (blockTensor_one_mul_eq_sum_dualWindow hQ hρ₁ hρ₂ hρ₃)
    (exists_blockTrace_mul hQ hρ₁ hρ₂ hρ₃) (eq_zero_of_blockTrace_mul hQ hρ₁ hρ₂ hρ₃)
  exact comparison

include ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ in
/-- `A e_R ⊗_D V` is right orthogonal to `L` when `e_L` annihilates `L`. This is the
opposite-corner application of the window trace in the proof of Webster, arXiv:1309.3796v3,
§7.3, Lemma 7.19, trace half. -/
theorem isRightOrthogonal_inducedFrontCorner {L : Type u} [AddCommGroup L] [Module Tp L]
    (hL : ∀ l : L, leftEmbed 1 • l = 0) :
    IsRightOrthogonal Tp L
      (BalancedTensor k Tp B (CornerLeftIdeal (k := k) (A := Tp) (D := B) rightEmbed) V) := by
  have he : IsIdempotentElem (leftEmbed 1) := by rw [IsIdempotentElem, ← map_mul, mul_one]
  have hl (d : B) : leftEmbed 1 * leftEmbed d = leftEmbed d := by rw [← map_mul, one_mul]
  have hr (d : B) : leftEmbed d * leftEmbed 1 = leftEmbed d := by rw [← map_mul, mul_one]
  have hc : IsRightOrthogonal Tp L (CornerCoindAlong (leftEmbed 1) leftEmbed V) :=
    CornerCoindAlong.isRightOrthogonal (W := V) he hl hr hL
  exact hc.of_linearEquiv (inducedFrontCornerEquiv hQ hρ₁ hρ₂ hρ₃ V).symm

end Categorification.Stendhal.CupCap
