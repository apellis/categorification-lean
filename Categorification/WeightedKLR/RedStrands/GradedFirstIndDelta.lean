/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.GradedLastIndQuotient
import Categorification.WeightedKLR.RedStrands.LastRedLayerGrading
import Categorification.WeightedKLR.RedStrands.StendhalTensorGrading
import Categorification.KLR.IndFirstSlideGraded

/-!
# The left map of (7.25) is homogeneous

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 5.5, `F`-part, and (7.25). For a graded factor module `N`, the map
`δ₁ : S(₁Fᵢ N) → Fᵢ S(N)`, `r ⊗ (z ⊗ n) ↦ r · ψ(z) · G [1 ⊗ (1 ⊗ n)]` (`firstIndDelta`), raises
degrees by the degree of the crossing `G` of the new black strand `i` with the strands of the
last block (`firstG`).

## Main results

* `firstIndGen_mem_grade` : the generators `G [1 ⊗ (1 ⊗ n)]` have degree `deg G + deg n`.
* `firstIndDelta_mem_grade` : `δ₁` is homogeneous of degree `deg G`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (i : I) (θ β : Multiset I) (hQ : KLRSymm Q)

local notation "Si" j => (Singleton.singleton j : Multiset I)
local notation "S" => stendhalQ Q Λ
local notation "Aₚ" => Multiset.map (addRedColor ℓ) (stendhalWeight ℓ θ)
local notation "Aₚ₁" => Multiset.map (addRedColor ℓ) (stendhalWeight ℓ ((Si i) + θ))
local notation "Aₗ" => Multiset.map (Sum.map (id : I → I) (fun _ : Fin 1 => Fin.last ℓ))
  (stendhalWeight 1 β)
local notation "Fgr" => parabolicFactorGrade Λ G
local notation "cst₁" => castTensorProductAlgebra Q Λ (firstInd_blackWeight i θ β)

/-- The affine projection of the parabolic weight of `(θ, β)` preserves degrees. -/
theorem parabolicAffine_mem_grade {d : ℤ} {a : KLRAlgebra k S (Aₚ + Aₗ)}
    (ha : a ∈ G.grade (Aₚ + Aₗ) d) :
    parabolicAffine Q Λ θ β a ∈ tensorProductGrade G (θ + β) d :=
  stendhalTensorProjection_mem_grade Λ G (θ + β) (G.castKLR_mem_grade _ ha)

/-- Diagrams on the parabolic weight with a black strand `i` on the right, read in
`T(i + (θ + β))`, preserve degrees. -/
theorem firstIndAffine_mem_grade {d : ℤ}
    {a : KLRAlgebra k S (Aₚ + Aₗ + {(Sum.inl i : I ⊕ Fin (ℓ + 1))})}
    (ha : a ∈ G.grade _ d) :
    firstIndAffine Q Λ i θ β a ∈ tensorProductGrade G ((Si i) + (θ + β)) d :=
  stendhalTensorProjection_mem_grade Λ G ((Si i) + (θ + β)) (G.castKLR_mem_grade _ ha)

variable [Module.Finite k (TensorProductAlgebra k Q Λ ({i} + (θ + β)))]

/-- `T((i + θ) + β)` acts on `Fᵢ S(N)` by homogeneous operators. -/
theorem firstIndAction_mem_grade (N : GFin (Fgr θ β)) {c d : ℤ}
    {t : TensorProductAlgebra k Q Λ (((Si i) + θ) + β)}
    (ht : t ∈ tensorProductGrade G (((Si i) + θ) + β) c) {x : FirstIndF Q Λ i θ β N.carrier hQ}
    (hx : x ∈ (lastIndFGFin Λ G i θ β hQ N).grading d) :
    firstIndAction Q Λ i θ β N.carrier hQ t x ∈ (lastIndFGFin Λ G i θ β hQ N).grading (c + d) := by
  change (cst₁).symm t • x ∈ _
  rw [castTensorProductAlgebra_symm']
  exact (lastIndFGFin Λ G i θ β hQ N).gradedSMul.smul_mem
    (castTensorProductAlgebra_mem_grade G _ ht) hx

/-- `m ↦ [1 ⊗ m]` from `S(N)` to `Fᵢ S(N)` preserves degrees. -/
theorem unitGen_tmul_mem_lastIndF (N : GFin (Fgr θ β)) {e : ℤ}
    {m : ParabolicStandardT Q Λ θ β N.carrier hQ} (hm : m ∈ (standardTGFin Λ G θ β hQ N).grading e) :
    (Ind.tmul (unitGen (appendBlackHom Q Λ i θ β)) m : FirstIndF Q Λ i θ β N.carrier hQ) ∈
      (lastIndFGFin Λ G i θ β hQ N).grading e := by
  have := GFin.tmul_mem_indAlong (𝒜 := tensorProductGrade G (θ + β))
    (ℬ := tensorProductGrade G ((Si i) + (θ + β)))
    (φ := appendBlackHom Q Λ i θ β)
    (hk := fun c t => map_smul (appendBlack Q Λ i (θ + β)) c t)
    (hφ := fun hx => appendBlack_mem_grade Q Λ i (θ + β) G hx) (standardTGFin Λ G θ β hQ N)
    (z := unitGen (appendBlackHom Q Λ i θ β)) (i := 0) (unit_mem_zero _ _ _
      (fun hx => appendBlack_mem_grade Q Λ i (θ + β) G hx)) hm
  rw [zero_add] at this
  exact this

/-- The unit generators `[1 ⊗ (1 ⊗ n)]` of `Fᵢ S(N)` have the degree of `n`. -/
theorem firstIndUnitGen_mem_grade (N : GFin (Fgr θ β)) {e : ℤ} {n : N.carrier}
    (hn : n ∈ N.grading e) :
    firstIndUnitGen Q Λ i θ β N.carrier hQ n ∈ (lastIndFGFin Λ G i θ β hQ N).grading e := by
  have hs : (show ParabolicStandardT Q Λ θ β N.carrier hQ from Submodule.mkQ _
      (show ParabolicShuffle Q Λ θ β N.carrier from BalancedTensor.tmul (oneBimod S Aₚ Aₗ)
        (show ParabolicInput Q Λ θ β N.carrier from n))) ∈
      (standardTGFin Λ G θ β hQ N).grading e := by
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    have := tmul_mem_balancedGrading (B := KLRAlgebra k S (Aₚ + Aₗ)) (A := TensorKLR S Aₚ Aₗ)
      (ℳ := G.bimodGrading Aₚ Aₗ) (𝒩 := (parabolicInputGFin Λ G θ β N).grading)
      (n := show ParabolicInput Q Λ θ β N.carrier from n) (G.oneBimod_mem Aₚ Aₗ) hn
    rwa [zero_add] at this
  exact unitGen_tmul_mem_lastIndF Λ G i θ β hQ N hs

/-- **The generators `G [1 ⊗ (1 ⊗ n)]` of the image of `₁Fᵢ N` in `Fᵢ S(N)` have degree
`deg G + deg n`**, where `G` is the crossing of the new black strand `i` with the last block. -/
theorem firstIndGen_mem_grade (N : GFin (Fgr θ β)) {a e : ℤ}
    (hG : firstG S Aₚ Aₗ (Sum.inl i : I ⊕ Fin (ℓ + 1)) ∈ G.grade _ a) {n : N.carrier}
    (hn : n ∈ N.grading e) :
    firstIndGen Q Λ i θ β N.carrier hQ n ∈ (lastIndFGFin Λ G i θ β hQ N).grading (a + e) :=
  (lastIndFGFin Λ G i θ β hQ N).gradedSMul.smul_mem (firstIndAffine_mem_grade Λ G i θ β hG)
    (firstIndUnitGen_mem_grade Λ G i θ β hQ N hn)

local notation "p₁" => LastRedWeightSplit.position (((Si i) + θ) + β) (firstIndSplit i θ β) ℓ
local notation "ψL₁" => lastRedLayerAction Q Λ p₁
  (LastRedWeightSplit.content (((Si i) + θ) + β) (firstIndSplit i θ β) ℓ)
  (LastRedWeightSplit.length (((Si i) + θ) + β) (firstIndSplit i θ β) ℓ)

variable [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)]

omit [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)] in
/-- The last-red layer quotient acts on `Fᵢ S(N)` by homogeneous operators. -/
theorem firstIndLayerAction_mk_mem_grade (N : GFin (Fgr θ β)) {c d : ℤ}
    {w : TensorProductAlgebra k Q Λ (((Si i) + θ) + β)}
    (hw : w ∈ tensorProductGrade G (((Si i) + θ) + β) c) {x : FirstIndF Q Λ i θ β N.carrier hQ}
    (hx : x ∈ (lastIndFGFin Λ G i θ β hQ N).grading d) :
    firstIndLayerAction Q Λ i θ β N.carrier hQ ((smallerSuffixIdeal Q Λ p₁).ringCon.mk' w) x ∈
      (lastIndFGFin Λ G i θ β hQ N).grading (c + d) := by
  rw [firstIndLayerAction_mk]
  exact firstIndAction_mem_grade Λ G i θ β hQ N hw hx

omit [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)] in
/-- The last-red layer quotient acts on `Fᵢ S(N)` by homogeneous operators. -/
theorem firstIndLayerAction_mem_grade (N : GFin (Fgr θ β)) {c d : ℤ}
    {u : (smallerSuffixIdeal Q Λ p₁).ringCon.Quotient} (hu : u ∈ lastRedLayerGrade Q Λ G p₁ c)
    {x : FirstIndF Q Λ i θ β N.carrier hQ} (hx : x ∈ (lastIndFGFin Λ G i θ β hQ N).grading d) :
    firstIndLayerAction Q Λ i θ β N.carrier hQ u x ∈
      (lastIndFGFin Λ G i θ β hQ N).grading (c + d) := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
  exact firstIndLayerAction_mk_mem_grade Λ G i θ β hQ N hw hx

omit [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)] in
/-- `ψ(z) G [1 ⊗ (1 ⊗ n)]` has degree `deg z + deg n + deg G`. -/
theorem firstIndLayerAction_gen_mem_grade (N : GFin (Fgr θ β)) {a : ℤ}
    (hG : firstG S Aₚ Aₗ (Sum.inl i : I ⊕ Fin (ℓ + 1)) ∈ G.grade _ a) {c e : ℤ}
    {z : parabolicFactorAlgebra Q Λ ((Si i) + θ) β} (hz : z ∈ Fgr ((Si i) + θ) β c)
    {n : N.carrier} (hn : n ∈ N.grading e) :
    firstIndLayerAction Q Λ i θ β N.carrier hQ (ψL₁ z) (firstIndGen Q Λ i θ β N.carrier hQ n) ∈
      (lastIndFGFin Λ G i θ β hQ N).grading (c + e + a) := by
  have h := firstIndLayerAction_mem_grade Λ G i θ β hQ N (u := ψL₁ z)
    (lastRedLayerTensor_mem_grade Q Λ G p₁
      (LastRedWeightSplit.content (((Si i) + θ) + β) (firstIndSplit i θ β) ℓ)
      (LastRedWeightSplit.length (((Si i) + θ) + β) (firstIndSplit i θ β) ℓ) hz)
    (firstIndGen_mem_grade Λ G i θ β hQ N hG hn)
  rw [show c + e + a = c + (a + e) by omega]
  exact h

/-- The map `₁Fᵢ N → Fᵢ S(N)`, `z ⊗ n ↦ ψ(z) G [1 ⊗ (1 ⊗ n)]`, raises degrees by `deg G`. -/
theorem firstIndLeftMap_mem_grade (N : GFin (Fgr θ β)) {a : ℤ}
    (hG : firstG S Aₚ Aₗ (Sum.inl i : I ⊕ Fin (ℓ + 1)) ∈ G.grade _ a) {b : ℤ}
    {y : FirstIndLeft Q Λ i θ β N.carrier} (hy : y ∈ (firstIndLeftGFin Λ G i θ β N).grading b) :
    firstIndLeftMap Q Λ i θ β N.carrier hQ y ∈ (lastIndFGFin Λ G i θ β hQ N).grading (b + a) := by
  let f : FirstIndLeft Q Λ i θ β N.carrier →ₗ[k] FirstIndF Q Λ i θ β N.carrier hQ :=
    { toFun := fun y => firstIndLeftMap Q Λ i θ β N.carrier hQ y
      map_add' := fun y y' => map_add _ y y'
      map_smul' := fun c y => firstIndLeftMap_algebraMap_smul Q Λ i θ β N.carrier hQ c y }
  exact GFin.indAlong_map_mem (hφ := fun hx => parabolicAppendLeft_mem_grade Λ G i θ β hx) N
    (lastIndFGFin Λ G i θ β hQ N).grading a f
    (fun _ _ _ _ hz hn => firstIndLayerAction_gen_mem_grade Λ G i θ β hQ N hG hz hn) hy

/-- `r ⊗ y ↦ r · Ψ(y)` raises degrees by `deg G` on homogeneous tensors. -/
theorem firstIndShuffle_tmul_mem_grade (N : GFin (Fgr θ β)) {a : ℤ}
    (hG : firstG S Aₚ Aₗ (Sum.inl i : I ⊕ Fin (ℓ + 1)) ∈ G.grade _ a) {c b : ℤ}
    {r : IndBimod S Aₚ₁ Aₗ} (hr : r ∈ G.bimodGrading Aₚ₁ Aₗ c)
    {y : FirstIndLeft Q Λ i θ β N.carrier} (hy : y ∈ (firstIndLeftGFin Λ G i θ β N).grading b) :
    firstIndAction Q Λ i θ β N.carrier hQ (parabolicAffine Q Λ ((Si i) + θ) β r.1)
        (firstIndLeftMap Q Λ i θ β N.carrier hQ y) ∈
      (lastIndFGFin Λ G i θ β hQ N).grading (c + (b + a)) :=
  firstIndAction_mem_grade Λ G i θ β hQ N
    (parabolicAffine_mem_grade Λ G ((Si i) + θ) β (show r.val ∈ G.grade _ c from hr))
    (firstIndLeftMap_mem_grade Λ G i θ β hQ N hG hy)

/-- `δ₁ : S(₁Fᵢ N) → Fᵢ S(N)` raises degrees by the degree of the crossing `G`. -/
theorem firstIndDelta_mem_grade_of_mem [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))]
    (N : GFin (Fgr θ β)) {a : ℤ}
    (hG : firstG S Aₚ Aₗ (Sum.inl i : I ⊕ Fin (ℓ + 1)) ∈ G.grade _ a) {d : ℤ}
    {x : FirstIndStandardT Q Λ i θ β N.carrier hQ}
    (hx : x ∈ (firstIndStandardTGFin Λ G i θ β hQ N).grading d) :
    firstIndDelta Q Λ i θ β N.carrier hQ x ∈ (lastIndFGFin Λ G i θ β hQ N).grading (d + a) := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := hy
  have := balancedGrading_map_mem (B := KLRAlgebra k S (Aₚ₁ + Aₗ)) (A := TensorKLR S Aₚ₁ Aₗ)
    (ℳ := G.bimodGrading Aₚ₁ Aₗ)
    (𝒩 := (parabolicInputGFin Λ G ((Si i) + θ) β (firstIndLeftGFin Λ G i θ β N)).grading)
    (Graded.shift (lastIndFGFin Λ G i θ β hQ N).grading (-a))
    (firstIndShuffle Q Λ i θ β N.carrier hQ) (fun c b r y hr hy => by
      rw [Graded.mem_shift, sub_neg_eq_add, add_assoc]
      exact firstIndShuffle_tmul_mem_grade Λ G i θ β hQ N hG hr hy) hz
  rw [Graded.mem_shift, sub_neg_eq_add] at this
  exact this

/-- **`δ₁ : S(₁Fᵢ N) → Fᵢ S(N)` is homogeneous** (Webster, arXiv:1309.3796v3, proof of
Proposition 5.5 and (7.25)): for symmetric crossing degrees it raises degrees by
`∑_{x} deg ψ(i, x)`, the sum over the labels `x` of the last block (its red strand and the black
strands `β`). -/
theorem firstIndDelta_mem_grade [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))]
    (hsymm : ∀ a b, G.degΨ a b = G.degΨ b a) (N : GFin (Fgr θ β)) {d : ℤ}
    {x : FirstIndStandardT Q Λ i θ β N.carrier hQ}
    (hx : x ∈ (firstIndStandardTGFin Λ G i θ β hQ N).grading d) :
    firstIndDelta Q Λ i θ β N.carrier hQ x ∈ (lastIndFGFin Λ G i θ β hQ N).grading
      (d + (Multiset.map (fun x => G.degΨ (Sum.inl i) x) Aₗ).sum) :=
  firstIndDelta_mem_grade_of_mem Λ G i θ β hQ N (firstG_mem_grade G Aₚ Aₗ _ hsymm) hx

end Categorification.Stendhal
