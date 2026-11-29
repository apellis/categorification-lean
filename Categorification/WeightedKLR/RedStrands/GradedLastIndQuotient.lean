/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.GradedBlackInductionLayer

/-!
# The right map of (7.25) is homogeneous of degree zero

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 5.5, `F`-part, and (7.25). For a graded factor module `N`, the map
`S N → S(₂Fᵢ N)`, `r ⊗ n ↦ ι(r ⊗ 1_i) ⊗ (1 ⊗ n)` (`lastIndStandard`), and the quotient map
`Fᵢ S(N) → S(₂Fᵢ N)`, `z ⊗ m ↦ z · (1 ⊗ m)` (`lastIndQuotientMap`), preserve degrees.

## Main results

* `lastIndShuffle_mem_grade`, `lastIndStandard_mem_grade`.
* `lastIndQuotientMap_mem_grade` : the right map of (7.25) preserves degrees.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (i : I) (θ β : Multiset I) (hQ : KLRSymm Q)

local notation "last" => (fun _ : Fin 1 => Fin.last ℓ)
local notation "lastColour" => Sum.map (id : I → I) last
local notation "Si" j => (Singleton.singleton j : Multiset I)
local notation "Aₚ" => Multiset.map (addRedColor ℓ) (stendhalWeight ℓ θ)
local notation "Aₗ" => Multiset.map lastColour (stendhalWeight 1 β)
local notation "Aₗ'" => Multiset.map lastColour (stendhalWeight 1 ((Si i) + β))
local notation "Fgr" => parabolicFactorGrade Λ G

variable [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))]

/-- The map of parabolic shuffle modules `r ⊗ n ↦ ι(r ⊗ 1_i) ⊗ (1 ⊗ n)` preserves degrees. -/
theorem lastIndShuffle_mem_grade (N : GFin (Fgr θ β)) {d : ℤ}
    {x : ParabolicShuffle Q Λ θ β N.carrier} (hx : x ∈ G.indGrading Aₚ Aₗ (parabolicInputGFin Λ G θ β N).grading d) :
    lastIndShuffle Q Λ i θ β N.carrier x ∈
      G.indGrading Aₚ Aₗ'
        (parabolicInputGFin Λ G θ ((Si i) + β) (lastIndRightGFin Λ G i θ β N)).grading d := by
  refine balancedGrading_map_mem (B := KLRAlgebra k (stendhalQ Q Λ) (Aₚ + Aₗ))
    (ℳ := G.bimodGrading Aₚ Aₗ) (𝒩 := (parabolicInputGFin Λ G θ β N).grading) _ (lastIndShuffle Q Λ i θ β N.carrier)
    (fun a b m n hm hn => ?_) hx
  change BalancedTensor.tmul (castBimod (stendhalQ Q Λ) rfl (lastWeight_addBlack (ℓ := ℓ) i β)
    (indAppendBimod m)) (show ParabolicInput Q Λ θ ((Si i) + β) (LastIndRight Q Λ i θ β N.carrier) from
      IndK.tmul (k := k) (unitGen (parabolicRightHom Q Λ i θ β)) (show N.carrier from n)) ∈ _
  have hm' : (castBimod (stendhalQ Q Λ) rfl (lastWeight_addBlack (ℓ := ℓ) i β)
      (indAppendBimod m)) ∈ G.bimodGrading Aₚ Aₗ' a := by
    change (castBimod (stendhalQ Q Λ) rfl (lastWeight_addBlack (ℓ := ℓ) i β)
      (indAppendBimod m)).val ∈ G.grade _ a
    rw [coe_castBimod, coe_indAppendBimod]
    refine G.castKLR_mem_grade _ (G.castKLR_mem_grade _ ?_)
    have := G.concat_tmul_mem_grade (ν' := {(Sum.inl i : I ⊕ Fin (ℓ + 1))}) hm
      (SetLike.GradedOne.one_mem (A := G.grade _))
    rwa [add_zero] at this
  have hn' := GFin.tmul_mem_indAlong (𝒜 := Fgr θ β) (ℬ := Fgr θ ((Si i) + β))
    (φ := parabolicRightHom Q Λ i θ β)
    (hk := fun c t => map_smul (parabolicAppendRight Q Λ i β θ) c t)
    (hφ := fun hx => parabolicAppendRight_mem_grade Λ G i θ β hx) N
    (z := unitGen (parabolicRightHom Q Λ i θ β)) (i := 0) (unit_mem_zero _ _ _
      (fun hx => parabolicAppendRight_mem_grade Λ G i θ β hx)) hn
  rw [zero_add] at hn'
  exact tmul_mem_balancedGrading hm' hn'

/-- The map of standardizations `S N → S(₂Fᵢ N)` preserves degrees. -/
theorem lastIndStandard_mem_grade (N : GFin (Fgr θ β)) {d : ℤ}
    {x : ParabolicStandardT Q Λ θ β N.carrier hQ}
    (hx : x ∈ (standardTGFin Λ G θ β hQ N).grading d) :
    lastIndStandardT Q Λ i θ β N.carrier hQ x ∈
      (lastIndStandardTGFin Λ G i θ β hQ N).grading d := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨_, ⟨_, lastIndShuffle_mem_grade Λ G i θ β N hz, rfl⟩, rfl⟩

variable [Module.Finite k (TensorProductAlgebra k Q Λ ({i} + (θ + β)))]

/-- **The right map of (7.25) preserves degrees** (Webster, arXiv:1309.3796v3, proof of
Proposition 5.5): `Fᵢ S(N) → S(₂Fᵢ N)`, `z ⊗ m ↦ z · (1 ⊗ m)`. -/
theorem lastIndQuotientMap_mem_grade (N : GFin (Fgr θ β)) {d : ℤ}
    {x : FirstIndF Q Λ i θ β N.carrier hQ} (hx : x ∈ (lastIndFGFin Λ G i θ β hQ N).grading d) :
    lastIndQuotientMap Q Λ i θ β N.carrier hQ x ∈
      (lastIndStandardTGFin Λ G i θ β hQ N).grading d := by
  let f : FirstIndF Q Λ i θ β N.carrier hQ →ₗ[k] LastIndStandardT Q Λ i θ β N.carrier hQ :=
    { toFun := fun y => lastIndQuotientMap Q Λ i θ β N.carrier hQ y
      map_add' := fun y y' => map_add (lastIndQuotientMap Q Λ i θ β N.carrier hQ) y y'
      map_smul' := fun c y => by
        change lastIndQuotientMap Q Λ i θ β N.carrier hQ
          (algebraMap k (TensorProductAlgebra k Q Λ ((Si i) + (θ + β))) c •
            (show LastIndF Q Λ i θ β N.carrier hQ from y)) = _
        rw [LinearMap.map_smul, algebraMap_smul]
        rfl }
  have := GFin.indAlong_map_mem (hφ := fun hx => appendBlack_mem_grade Q Λ i (θ + β) G hx)
    (standardTGFin Λ G θ β hQ N)
    (lastIndStandardTGFin Λ G i θ β hQ N).grading 0 f
    (fun a b z m hz hm => by
      rw [add_zero]
      exact (lastIndStandardTGFin Λ G i θ β hQ N).gradedSMul.smul_mem hz
        (lastIndStandard_mem_grade Λ G i θ β hQ N hm)) hx
  rw [add_zero] at this
  exact this

end Categorification.Stendhal
