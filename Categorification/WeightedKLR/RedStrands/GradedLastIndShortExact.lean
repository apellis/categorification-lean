/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.GradedFirstIndDelta
import Categorification.WeightedKLR.RedStrands.ParabolicStandardLastIndShortExact

/-!
# The graded short exact sequence (7.25)

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 5.5, `F`-part, and the sequence (7.25) in the proof of Proposition 7.6. For a graded
factor module `N` of a standard layer, and symmetric crossing degrees,
`0 → S(₁Fᵢ N){a} → Fᵢ S(N) → S(₂Fᵢ N) → 0` is a short exact sequence of finite graded modules,
where `a = ∑_x deg ψ(i, x)` over the labels `x` of the last block (its red strand and the black
strands `β`). Injectivity of the left map is the hypothesis `FirstIndDeltaInjective` of the
ungraded statement.

## Main definitions

* `lastIndShift` : the shift `a`.
* `lastIndShortExact` : the graded short exact sequence.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (i : I) (θ β : Multiset I) (hQ : KLRSymm Q)

local notation "Fgr" => parabolicFactorGrade Λ G

/-- The shift of `S(₁Fᵢ N)` in (7.25): the sum of the crossing degrees `deg ψ(i, x)` over the
labels `x` of the last block. -/
def lastIndShift : ℤ :=
  (Multiset.map (fun x => G.degΨ (Sum.inl i) x)
    (Multiset.map (Sum.map (id : I → I) (fun _ : Fin 1 => Fin.last ℓ))
      (stendhalWeight 1 β))).sum

variable [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)]
  [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))]
  [Module.Finite k (TensorProductAlgebra k Q Λ ({i} + (θ + β)))]

/-- **The graded sequence (7.25)** (Webster, arXiv:1309.3796v3, proof of Proposition 5.5):
`0 → S(₁Fᵢ N){a} → Fᵢ S(N) → S(₂Fᵢ N) → 0` with `a = lastIndShift`, for symmetric crossing
degrees, given injectivity of `δ₁`. -/
def lastIndShortExact (hsymm : ∀ a b, G.degΨ a b = G.degΨ b a) (N : GFin (Fgr θ β))
    (hinj : FirstIndDeltaInjective Q Λ i θ β N.carrier hQ) :
    GFin.ShortExact ((firstIndStandardTGFin Λ G i θ β hQ N).shift (lastIndShift Λ G i β))
      (lastIndFGFin Λ G i θ β hQ N) (lastIndStandardTGFin Λ G i θ β hQ N) where
  f := firstIndDeltaT Q Λ i θ β N.carrier hQ
  g := lastIndQuotientMap Q Λ i θ β N.carrier hQ
  preservesGrading_f d x hx := by
    have h := firstIndDelta_mem_grade Λ G i θ β hQ hsymm N
      (show x ∈ (firstIndStandardTGFin Λ G i θ β hQ N).grading (d - lastIndShift Λ G i β) from hx)
    change _ ∈ (lastIndFGFin Λ G i θ β hQ N).grading
      (d - lastIndShift Λ G i β + lastIndShift Λ G i β) at h
    rwa [sub_add_cancel] at h
  preservesGrading_g _ _ hx := lastIndQuotientMap_mem_grade Λ G i θ β hQ N hx
  injective := (firstIndDeltaT_shortExact Q Λ i θ β N.carrier hQ hinj).1
  surjective := (firstIndDeltaT_shortExact Q Λ i θ β N.carrier hQ hinj).2.2
  exact := (firstIndDeltaT_shortExact Q Λ i θ β N.carrier hQ hinj).2.1

end Categorification.Stendhal
