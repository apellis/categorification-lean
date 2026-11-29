/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.IndFirstSlide
import Categorification.KLR.MackeyIso
import Categorification.KLR.MackeyInj
import Categorification.KLR.MackeyGraded
import Categorification.KLR.GradingFlip

/-!
# The degree of the slide element

For `ν = ν₀ + i`, the element `G = 1_{ν,ν'} ψ_d^* 1_{ν₀ + ν', i}` of `R(ν₀ + ν' + i)` (`firstG`)
moves the strand `i` across the strands of `ν'`. For a grading datum with symmetric crossing
degrees it is homogeneous of degree `∑_{x ∈ ν'} deg ψ(i, x)`, the Mackey shift of the datum
`(ν₀, ν', i, 0)` (Khovanov–Lauda I, arXiv:0803.4121v2, Proposition 2.18). This is the degree of
the left map of the sequence (7.25) in B. Webster, *Knot invariants and higher representation
theory*, arXiv:1309.3796v3, proof of Proposition 5.5.

## Main results

* `oneConcat_mul_firstψ_mul_botOne_mem_grade` : `1_{ν₀ + ν', i} ψ_d 1_{ν,ν'}` is homogeneous.
* `firstG_mem_grade` : `G` is homogeneous of degree `∑_{x ∈ ν'} deg ψ(i, x)`.
-/

namespace Categorification.KLR

open Equiv TypeA Categorification.Graded

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}

local notation "Si" i:max => (Singleton.singleton i : Multiset I)

namespace KLRAlgebra

variable (G : GradingDatum Q) (ν₀ ν' : Multiset I) (i : I)

omit [DecidableEq I] in
theorem mackeyShift_firstQuad :
    mackeyShift G (firstQuad ν₀ ν' i) = (ν'.map fun x => G.degΨ i x).sum := by
  simp [mackeyShift]

/-- `1_{ν₀ + ν', i} ψ_d 1_{ν,ν'}` is homogeneous of the Mackey shift: every nonzero term
`1_t ψ_d 1_s` has a bottom sequence `s` of the form `(i_α i)(i_β)`. -/
theorem oneConcat_mul_firstψ_mul_botOne_mem_grade :
    oneConcat Q (ν₀ + ν') (Si i) * firstψ Q ν₀ ν' i * botOne Q (firstQuad_h ν₀ ν' i) ∈
      G.grade (ν₀ + ν' + Si i) (mackeyShift G (firstQuad ν₀ ν' i)) := by
  rw [botOne, eSum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨s₃, s₄, rfl⟩ := (mem_botSet_iff _).1 ht
  unfold firstψ
  rw [mul_assoc, ψD_mul_e, ← mul_assoc, oneConcat, eSum_mul_e]
  split_ifs with hin
  swap
  · rw [zero_mul]; exact zero_mem _
  obtain ⟨i', j', hij⟩ := mem_concatSet.1 hin
  obtain ⟨⟨α, β, γ, δ, h₁, h₂, h₃, h₄⟩, i₁, i₂, i₃, i₄, hc, rfl, rfl⟩ :=
    exists_quad_of_smul (firstQuad_h ν₀ ν' i)
      (quadPerm_spec (firstQuad_h ν₀ ν' i) (firstQuad ν₀ ν' i)).1 s₃ s₄ i' j' hij.symm
  rw [(quadPerm_spec (firstQuad_h ν₀ ν' i) (firstQuad ν₀ ν' i)).2] at hc
  have hδ : δ = 0 := by
    have := congrArg Multiset.card h₄
    rw [Multiset.card_add] at this
    exact Multiset.card_eq_zero.1 (by simp only at hc; omega)
  subst hδ
  rw [add_zero] at h₄ h₂
  subst h₄ h₂
  have hα : α = ν₀ := add_right_cancel h₁
  subst hα
  rw [← ψD_mul_e]
  exact ψD_mul_e_mem_grade _ G _ i₁ i₂ i₃ i₄

/-- **The slide element `G` is homogeneous** of degree `∑_{x ∈ ν'} deg ψ(i, x)`, for symmetric
crossing degrees. -/
theorem firstG_mem_grade (hsymm : ∀ a b, G.degΨ a b = G.degΨ b a) :
    firstG Q ν₀ ν' i ∈ G.grade (ν₀ + ν' + Si i) (ν'.map fun x => G.degΨ i x).sum := by
  rw [← mackeyShift_firstQuad]
  have h := G.hflip_mem_grade hsymm (oneConcat_mul_firstψ_mul_botOne_mem_grade G ν₀ ν' i)
  rwa [hflip_mul, hflip_mul, hflip_oneConcat, hflip_botOne, ← mul_assoc] at h

end KLRAlgebra

end Categorification.KLR
