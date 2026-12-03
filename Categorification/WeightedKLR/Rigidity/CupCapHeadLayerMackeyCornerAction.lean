/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyOrderedSuffix

/-!
# Window diagrams between the two fixed loadings

For Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the two successive
top parabolic actions can use the loading idempotents on the outer strands.
Only the window diagram can change a loading.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open TypeA
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν ν' a b : Multiset I} (q : MackeyQuad ν ν' a b)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR Q a b) N]

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

/-- On the suffix-fixed induction the first-block diagram may be accompanied by
the suffix loading idempotent. -/
theorem mackeySpectatorFixedInclusion_smul_suffix (t : Seq (q.γ + q.δ))
    (z : KLRAlgebra k Q (q.α + q.β)) (v : Ind Q q.α q.β (MackeySpectatorFixedCoef (Q := Q) q N t)) :
    let i := mackeySpectatorFixedInclusion (Q := Q) q N t
    i (z • v) = (castAlg Q q.h₁ z ⊗ₜ castAlg Q q.h₂ (e t) : TensorKLR Q ν ν') • i v := by
  intro i
  have he := (mem_range_mackeySpectatorFixedInclusion (Q := Q) q N t (i v)).1 ⟨v, rfl⟩
  have hz := mackeySpectatorFixedInclusion_smul (Q := Q) q N t z v
  change i (z • v) = (_ ⊗ₜ (1 : KLRAlgebra k Q ν') : TensorKLR Q ν ν') • i v at hz
  rw [← he, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hz
  exact hz

/-- After the fixed-prefix window induction is placed in its inner Mackey layer,
window multiplication is the top action of the prefix idempotent tensored with the diagram. -/
theorem indMackeyLeftMap_mackeyWindowFixed_smul_prefix (h : a + b = ν + ν') (hsym : KLRSymm Q)
    {c : ℕ} (hc : q.β.card = c) (s : Seq (q.α + q.β)) (u : Shuffle (Seq.card_add' q.α q.β))
    (d : KLRAlgebra k Q (q.γ + q.δ)) (v : Ind Q q.γ q.δ (MackeyWindowFixedCoef (Q := Q) q N s u)) :
    let m := BalancedTensor.mapRight (k := k) (M := IndBimod Q q.γ q.δ)
      (B := KLRAlgebra k Q (q.γ + q.δ)) (MackeyWindowFixedCoef (Q := Q) q N s u).subtype
    let g := mackeyWindowShuffleMap (Q := Q) q N u
    let i := indMackeyLeftMap (Q := Q) h N q hc
    i (g (m (d • v))) =
      indTopAct h N c (castAlg Q q.h₁ (e s) ⊗ₜ castAlg Q q.h₂ d : TensorKLR Q ν ν') (i (g (m v))) := by
  intro m g i
  have he := (mackeyWindowShuffleMap_fixed_iff q N hsym s u (m v)).2 ⟨v, rfl⟩
  change _ • g (m v) = g (m v) at he
  have hd := mackeyWindowShuffleMap_smul q N u d (m v)
  change g (d • m v) = _ • g (m v) at hd
  rw [← he, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hd
  rw [map_smul]
  exact (congrArg i hd).trans (indMackeyLeftMap_smul h N q hc _ _)

end Categorification.KLR.KLRAlgebra
