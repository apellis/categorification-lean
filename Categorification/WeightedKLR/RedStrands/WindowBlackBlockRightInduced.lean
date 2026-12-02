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

include ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ in
/-- `A e_R ⊗_D V` is right orthogonal to `L` when `e_L` annihilates `L`. This is the
opposite-corner application of the window trace in the proof of Webster, arXiv:1309.3796v3,
§7.3, Lemma 7.19, trace half. -/
theorem isRightOrthogonal_inducedFrontCorner (V : Type u) [AddCommGroup V] [Module k V]
    [Module B V] [IsScalarTower k B V] {L : Type u} [AddCommGroup L] [Module Tp L]
    (hL : ∀ l : L, leftEmbed 1 • l = 0) :
    IsRightOrthogonal Tp L
      (BalancedTensor k Tp B (CornerLeftIdeal (k := k) (A := Tp) (D := B) rightEmbed) V) := by
  classical
  let _ : Fintype (FrontGen 0 ν ν₀) := Fintype.ofFinite _
  let γ (c : FrontGen 0 ν ν₀) : Tp := (dualElt Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ c).1
  let κ (c : FrontGen 0 ν ν₀) : Tp →ₗ[k] B :=
    τ.comp (LinearMap.mulRight k (frontRightGen Q Λ Λc ρ₃ c).1)
  refine isRightOrthogonal_inducedCorner (ι := rightEmbed) (δ := leftEmbed) τ ?_
    (blockTrace_blockTensor_mul hQ hρ₁ hρ₂ hρ₃) γ κ ?_ ?_ ?_ ?_ hL
  · intro x d
    rw [blockTensorSwap_apply, blockTrace_mul_blockTensorR, tensorComm_tensorComm]
  · intro c d y
    change τ ((leftEmbed d * y) * (frontRightGen Q Λ Λc ρ₃ c).1) =
      d * τ (y * (frontRightGen Q Λ Λc ρ₃ c).1)
    rw [mul_assoc, blockTrace_blockTensor_mul]
  · intro y
    have h := congrArg Subtype.val
      (sum_smul_dualElt hQ hρ₁ hρ₂ hρ₃ (endProj Q Λ Λc ν ν₀ y))
    simp only [Submodule.coe_sum, smul_endCorner_coe, endProj_apply, ← blockTensor_one,
      mul_assoc, blockTrace_blockTensor_mul, one_mul] at h
    exact h.symm
  · intro G hG
    obtain ⟨z, ⟨hz, hzG⟩, -⟩ := existsUnique_mul_blockTrace_eq hQ hρ₁ hρ₂ hρ₃ G hG
    exact ⟨z, by rwa [blockTensorSwap_one], hzG⟩
  · intro z hz hzero
    have h := existsUnique_mul_blockTrace_eq hQ hρ₁ hρ₂ hρ₃ (0 : Tp →ₗ[k] B)
      (fun d y => by rw [LinearMap.zero_apply, LinearMap.zero_apply, mul_zero])
    rw [blockTensorSwap_one] at hz
    refine h.unique ⟨hz, fun y => hzero y⟩ ⟨zero_mul _, fun y => ?_⟩
    rw [LinearMap.zero_apply, mul_zero, map_zero]

end Categorification.Stendhal.CupCap
