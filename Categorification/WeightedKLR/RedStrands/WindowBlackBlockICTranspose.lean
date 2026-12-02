/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockLeftInduced

/-!
# The transposed trace pairing for a black block beside the window

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. The two dual-basis
identities of the window trace also give its transpose. If `G : A → D` is equivariant
for the left block embedding, the representing element in the right corner has
coordinates `G(z_c)` in the front generators, where `z_c` are the trace-dual end
elements. This is the pairing for induction from the corner with the black block on
the right.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR TypeA Equiv MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type*} [CommRing k]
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
local notation "A" => StendhalAlgebra k Q (plusLabels Λ Λc 0 le_rfl) (ν + ν₀)
local notation "D" => T ⊗[k] Tc
local notation "ι" => blockTensor Q Λ Λc ν ν₀
local notation "δ" => blockTensorR Q Λ Λc ν ν₀
local notation "τ" => blockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃
local notation "γ" => frontRightGen Q Λ Λc ρ₃
local notation "ζ" => dualElt Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃

/-- The transpose of the window trace pairing. Every left-equivariant `G : A → D` is
`y ↦ τ(y z)` for exactly one `z ∈ A δ(1)` (Webster, arXiv:1309.3796v3, proof of
Lemma 7.19, trace half). -/
theorem existsUnique_mul_blockTrace_eq (G : A →ₗ[k] D)
    (hG : ∀ (d : D) (y : A), G (ι d * y) = d * G y) :
    ∃! z : A, z * δ 1 = z ∧ ∀ y : A, τ (y * z) = G y := by
  classical
  let _ : Fintype (FrontGen 0 ν ν₀) := Fintype.ofFinite _
  let z : frontRightCorner Q Λ Λc ν ν₀ :=
    ∑ c, op (TensorProduct.comm k T Tc (G (ζ c).1)) • γ c
  refine ⟨z.1, ⟨?_, ?_⟩, ?_⟩
  · rw [blockTensorR_one]
    exact mem_frontRightCorner.1 z.2
  · intro y
    let yL := endProj Q Λ Λc ν ν₀ y
    have hcut (w : A) : τ (yL.1 * w) = τ (y * w) := by
      change τ ((endProj Q Λ Λc ν ν₀ y : A) * w) = τ (y * w)
      rw [endProj_apply, ← blockTensor_one, mul_assoc, blockTrace_blockTensor_mul, one_mul]
    have hGcut : G yL.1 = G y := by
      change G (endProj Q Λ Λc ν ν₀ y : A) = G y
      rw [endProj_apply, ← blockTensor_one, hG, one_mul]
    have hsum := congrArg Subtype.val (sum_smul_dualElt hQ hρ₁ hρ₂ hρ₃ yL)
    rw [Submodule.coe_sum] at hsum
    have hsumG := congrArg G hsum
    rw [map_sum, hGcut] at hsumG
    have hy : G y = ∑ c, (τ (y * (γ c).1) * G (ζ c).1) := by
      refine hsumG.symm.trans (Finset.sum_congr rfl fun c _ => ?_)
      rw [smul_endCorner_coe, hG, hcut]
    change τ (y * ((∑ c, op (TensorProduct.comm k T Tc (G (ζ c).1)) • γ c :
      frontRightCorner Q Λ Λc ν ν₀) : A)) = G y
    rw [Submodule.coe_sum, Finset.mul_sum, map_sum, hy]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [op_smul_frontRightCorner, ← mul_assoc, blockTrace_mul_blockTensorR,
      tensorComm_tensorComm]
  · intro z' hz'
    let zR : frontRightCorner Q Λ Λc ν ν₀ :=
      ⟨z', mem_frontRightCorner.2 (by simpa only [blockTensorR_one] using hz'.1)⟩
    have hproj : frontRightProj Q Λ Λc ν ν₀ z' = zR := frontRightProj_coe zR
    have hcoord (c : FrontGen 0 ν ν₀) :
        (frontRightCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ zR c : Tc ⊗[k] T) =
          TensorProduct.comm k T Tc (G (ζ c).1) := by
      have h := blockTrace_dualElt_mul hQ hρ₁ hρ₂ hρ₃ c z'
      rw [hz'.2, frontCoordFun_apply, hproj] at h
      have h' := congrArg (TensorProduct.comm k T Tc) h
      rw [tensorComm_tensorComm] at h'
      exact h'.symm
    change zR.1 = z.1
    refine congrArg (fun x : frontRightCorner Q Λ Λc ν ν₀ => x.1) ?_
    rw [← sum_op_smul_frontRightGen hQ hρ₁ hρ₂ hρ₃ zR]
    exact Finset.sum_congr rfl fun c _ => by rw [hcoord]

end Categorification.Stendhal.CupCap
