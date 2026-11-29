/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721FMixedCrossTrace
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossMatePlus
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossMateDirect
import Categorification.WeightedKLR.Rigidity.CupCapProp721MixedCrossMateDirect
import Categorification.WeightedKLR.Rigidity.CupCapProp721MixedRightAdjoint

/-!
# The conjugate crossings of different colours on `𝔉_b 𝔉_a`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21 (the crossings of the categorical action on derived categories, §4.6), for two
strands of different colours `a ≠ b`. On derived categories of dg modules over `T^λ`, the
crossing of different colours on `𝔉_b 𝔉_a` used by the quantum trace statements is the conjugate
along the composite adjunctions `𝔈 ⊣ 𝔉` of Theorem 4.31 of the crossing on `𝔈_a 𝔈_b`
(`CupCap.dgBlackFMixedCrossMate`). It is `ext(a,b) ext(b,a)⁻¹` times the derived crossing
`indCrossOfEq` on inductions, conjugated along the pasted comparison isomorphisms
(`CupCap.dgBlackFMixedCrossMate_eq_comparisonConj_smul`), where `ext(a,b)` is the coefficient of
`u^{d_ab}` in `Q_ab(u,v)`; likewise on the `λ⁺` side
(`CupCap.dgPlusFMixedCrossMate_eq_comparisonConj_smul`). The scalar is placed inside
`NatTrans.mapDerivedCategory`: the dg derived categories `DG.DerivedCategory` carry no `Linear`
instance, so the scalar multiple cannot be taken after deriving.

On modules this is the twisted two-step trace identity of Theorem 4.31 for the mixed crossing
(`CupCap.clBlackResIndAdjunctionOfEqQ_conjugate_mixedCross`), read for the adjunctions
`CupCap.blackEFAdjunctionOfEq` along arbitrary content equalities
(`CupCap.blackEFAdjunctionOfEq_conjugate_mixedCross`).

## Main results

* `CupCap.blackEFAdjunctionOfEq_conjugate_mixedCross`.
* `CupCap.derivedBlackEFAdjunctionOfEq_counit_comparison`,
  `CupCap.derivedPlusEFAdjunctionOfEq_counit_comparison`.
* `CupCap.dgBlackFMixedCrossMate_eq_comparisonConj_smul`,
  `CupCap.dgPlusFMixedCrossMate_eq_comparisonConj_smul`.

Route hypotheses: none beyond `C`, `hRq : IsRouquierQ C Q` (Webster's setting for
Theorem 4.31), `hsym : KLRSymm Q` for the crossings, and `a ≠ b`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory Limits QuantumGroup QuantumGroup.UDot StringDiagrams KLR KLRAlgebra TwoRep
  CyclotomicAction DoubleDiagram KL3.Diagram MulOpposite InductionAlong DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-! ### Modules -/

section Module

variable {I : Type} [inst : DecidableEq I] {k : Type} [Field k] {n : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ' : Fin n → I →₀ ℕ)
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

/-- **The conjugate of the crossing of different colours along `𝔈_a 𝔈_b ⊣ 𝔉_b 𝔉_a` is
`ext(a,b) ext(b,a)⁻¹` times the crossing on `𝔉_b 𝔉_a`** (Webster, arXiv:1309.3796v3,
Theorem 4.31 and §5.1): on right `T^λ`-modules, for `a ≠ b` and content equalities `h₁`–`h₄`,
the conjugate along the composites of `CupCap.blackEFAdjunctionOfEq` of `resCrossOfEq a b` is
`ext(a,b) ext(b,a)⁻¹ • indCrossOfEq a b`, where `ext(a,b)` is the coefficient of `u^{d_ab}` in
`Q_ab(u,v)` (`extremalCoeff`). -/
theorem blackEFAdjunctionOfEq_conjugate_mixedCross (hsym : KLRSymm Q) {a b : I} (hab : a ≠ b)
    {μ β₁ β₂ δ : Multiset I}
    (h₁ : ({b} : Multiset I) + μ = β₁) (h₂ : ({a} : Multiset I) + β₁ = δ)
    (h₃ : ({a} : Multiset I) + μ = β₂) (h₄ : ({b} : Multiset I) + β₂ = δ) :
    conjugateEquiv ((blackEFAdjunctionOfEq Q Λ' a C hRq h₂).comp
          (blackEFAdjunctionOfEq Q Λ' b C hRq h₁))
        ((blackEFAdjunctionOfEq Q Λ' b C hRq h₄).comp (blackEFAdjunctionOfEq Q Λ' a C hRq h₃))
        (resCrossOfEq Λ' hsym a b h₁ h₂ h₃ h₄) =
      (extremalCoeff C Q a b * (extremalCoeff C Q b a)⁻¹) •
        indCrossOfEq Λ' hsym a b h₁ h₂ h₃ h₄ := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  let : DecidableEq I := fun a b => Classical.propDecidable (a = b)
  subst h₁ h₃
  have e : ∀ (i : I) {ν β : Multiset I} (h : ({i} : Multiset I) + ν = β),
      blackEFAdjunctionOfEq Q Λ' i C hRq h =
        clBlackResIndAdjunctionOfEqQ (hQ := hRq)
          (P := ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun r => r.elim⟩)
          (fun r => r.elim) (fun r => r.elim) i h := by
    intro i ν β h
    subst h
    exact (clBlackResIndAdjunctionOfEqQ_rfl (hQ := hRq)
      (P := ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun r => r.elim⟩)
      (fun r => r.elim) (fun r => r.elim) i ν).symm
  have e' : ∀ (i : I) (ν : Multiset I),
      blackEFAdjunctionOfEq Q Λ' i C hRq (rfl : ({i} : Multiset I) + ν = _) =
        clBlackResIndAdjunctionQ.{0, 0} (hQ := hRq)
          (P := ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun r => r.elim⟩)
          (fun r => r.elim) (fun r => r.elim) i ν := fun _ _ => rfl
  rw [e' b μ, e' a μ, e a h₂, e b h₄, ← mixedRatio_blackScalarsQ Λ' C hRq hab]
  exact clBlackResIndAdjunctionOfEqQ_conjugate_mixedCross (hQ := hRq)
    (P := ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun r => r.elim⟩)
    (fun r => r.elim) (fun r => r.elim) a b μ h₂ h₄ hsym hab

end Module

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}

set_option hygiene false in
local notation "TA" μ:max => TensorProductAlgebra k Q Λ μ
set_option hygiene false in
local notation "TPp" μ:max => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (μ + ν₀)
set_option hygiene false in
local notation "pl" => plusLabels Λ Λc j hj
set_option hygiene false in
local notation "aT" μ:max i':max => appendBlackTPAOp k Q Λ Λc j hj μ ν₀ i'

section Exact

variable {n : ℕ} (Λ' : Fin n → I →₀ ℕ) (i : I) {μ β : Multiset I}
  (h : ({i} : Multiset I) + μ = β)

private theorem blackE_additive_fMixedMateDirect (ν : Multiset I) :
    (blackE Q Λ' i ν).Additive :=
  inferInstanceAs (resFunctor.{0, 0} (appendBlackOp Q Λ' i ν)).Additive

private theorem blackF_additive_fMixedMateDirect (ν : Multiset I) :
    (blackF Q Λ' i ν).Additive :=
  inferInstanceAs (InductionAlong.functor.{0, 0} (appendBlackOp Q Λ' i ν)).Additive

private theorem blackEOfEq_limits_fMixedMateDirect :
    PreservesFiniteLimits (blackEOfEq Q Λ' i h) :=
  inferInstanceAs (PreservesFiniteLimits (resFunctor.{0, 0} (appendBlackOpOfEq Q Λ' i h)))

private theorem blackEOfEq_colimits_fMixedMateDirect :
    PreservesFiniteColimits (blackEOfEq Q Λ' i h) :=
  inferInstanceAs (PreservesFiniteColimits (resFunctor.{0, 0} (appendBlackOpOfEq Q Λ' i h)))

end Exact

attribute [local instance] blackE_additive_fMixedMateDirect blackF_additive_fMixedMateDirect
  blackEOfEq_limits_fMixedMateDirect blackEOfEq_colimits_fMixedMateDirect

/-! ### The counits of `𝔈_i ⊣ 𝔉_i` along a content equality under the comparisons -/

section OfEqCounit

variable {ν : Multiset I} {i : I} {β : Multiset I} (h : ({i} : Multiset I) + ν = β)
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

section Black

variable [DG.HasDerivedCategory.{0, 0} (TA ν)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TA β)ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA β)ᵐᵒᵖ)]

/-- **The counit of `𝔈_i ⊣ 𝔉_i` along a content equality under the comparisons** (Webster,
arXiv:1309.3796v3, Theorem 4.31): the comparison carries the counit of
`CupCap.derivedBlackEFAdjunctionOfEq` to the derived counit of `CupCap.blackEFAdjunctionOfEq`,
through `CupCap.derivedBlackEOfEqComparisonIso` and `CupCap.derivedBlackFOfEqComparisonIso`. -/
theorem derivedBlackEFAdjunctionOfEq_counit_comparison
    (d : DG.DerivedCategory.{0, 0} (TA ν)ᵐᵒᵖ) :
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ i h C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ i h C hRq
    (derivedComparison.{0, 0} (TA ν)ᵐᵒᵖ).map
        ((derivedBlackEFAdjunctionOfEq (Λ := Λ) h C hRq).counit.app d) =
      (derivedBlackEOfEqComparisonIso.{0, 0} Q Λ h).hom.app
          ((derivedBlackFOfEq.{0} Q Λ h).obj d) ≫
        (blackEOfEq Q Λ i h).mapDerivedCategory.map
          ((derivedBlackFOfEqComparisonIso.{0, 0} Q Λ h C hRq).hom.app d) ≫
        (blackEFAdjunctionOfEq Q Λ i C hRq h).mapDerivedCategory.counit.app
          ((derivedComparison.{0, 0} (TA ν)ᵐᵒᵖ).obj d) := by
  subst h
  let := blackF_preservesFiniteLimits Q Λ i ν C hRq
  let := blackF_preservesFiniteColimits Q Λ i ν C hRq
  exact adjunctionOfComparison_counit_map
    (derivedComparisonEquivalence.{0, 0} (TA ((Singleton.singleton i : Multiset I) + ν))ᵐᵒᵖ)
    (derivedComparisonEquivalence.{0, 0} (TA ν)ᵐᵒᵖ)
    (derivedBlackResIndAdjunction.{0} Q Λ i ν C hRq (blackEFAdjunction Q Λ i ν C hRq))
    (derivedBlackEComparisonIso.{0, 0} Q Λ i ν) (derivedBlackFComparisonIso.{0, 0} Q Λ i ν C hRq) d

end Black

section Plus

variable [DG.HasDerivedCategory.{0, 0} (TA ν)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TA β)ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA β)ᵐᵒᵖ)]
  [DG.HasDerivedCategory.{0, 0} (TPp ν)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TPp β)ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp β)ᵐᵒᵖ)]

set_option linter.unusedSectionVars false in
/-- **The counit of `𝔈⁺_i ⊣ 𝔉⁺_i` along a content equality under the comparisons** (Webster,
arXiv:1309.3796v3, Theorem 4.31 on the `λ⁺` side): for any `hp : {i} + (ν + ν₀) = β + ν₀`, the
comparison carries the counit of `CupCap.derivedPlusEFAdjunctionOfEq` to the derived counit of
`CupCap.blackEFAdjunctionOfEq` along `hp`, through `CupCap.derivedPlusEOfEqComparisonIso` and
`CupCap.derivedPlusFOfEqComparisonIso`. -/
theorem derivedPlusEFAdjunctionOfEq_counit_comparison
    (hp : ({i} : Multiset I) + (ν + ν₀) = β + ν₀) (d : DG.DerivedCategory.{0, 0} (TPp ν)ᵐᵒᵖ) :
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl i hp C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl i hp C hRq
    (derivedComparison.{0, 0} (TPp ν)ᵐᵒᵖ).map
        ((derivedPlusEFAdjunctionOfEq k Q Λ Λc j hj ν₀ h C hRq).counit.app d) =
      (derivedPlusEOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ h hp).hom.app
          ((derivedPlusFOfEq.{0} k Q Λ Λc j hj ν₀ h).obj d) ≫
        (blackEOfEq Q pl i hp).mapDerivedCategory.map
          ((derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ h C hRq hp).hom.app d) ≫
        (blackEFAdjunctionOfEq Q pl i C hRq hp).mapDerivedCategory.counit.app
          ((derivedComparison.{0, 0} (TPp ν)ᵐᵒᵖ).obj d) := by
  subst h
  exact derivedPlusEFAdjunction_counit_comparisonOfEq (Λ := Λ) ν i C hRq d

end Plus

end OfEqCounit

/-! ### The crossings of different colours -/

section MixedCross

variable (ν : Multiset I) (a b : I)

set_option hygiene false in
local notation "νa" => ((Singleton.singleton a : Multiset I) + ν)
set_option hygiene false in
local notation "νb" => ((Singleton.singleton b : Multiset I) + ν)
set_option hygiene false in
local notation "νab" =>
  ((Singleton.singleton a : Multiset I) + ((Singleton.singleton b : Multiset I) + ν))

variable [DG.HasDerivedCategory.{0, 0} (TA ν)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TA νa)ᵐᵒᵖ]
  [DG.HasDerivedCategory.{0, 0} (TA νb)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TA νab)ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA νa)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA νb)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA νab)ᵐᵒᵖ)]
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

/-- **The conjugate crossing of different colours on `𝔉_b 𝔉_a` is `ext(a,b) ext(b,a)⁻¹` times
the crossing** (Webster, arXiv:1309.3796v3, Theorem 4.31, §4.6 and §7.3, proof of
Proposition 7.21), for `a ≠ b`: on derived categories of dg modules over `T^λ`, the conjugate
`CupCap.dgBlackFMixedCrossMate` along `𝔈_a 𝔈_b ⊣ 𝔉_b 𝔉_a` of the crossing on `𝔈_a 𝔈_b` is
the conjugate along the pasted comparison isomorphisms of the derived
`ext(a,b) ext(b,a)⁻¹ • indCrossOfEq a b`, that is, `CupCap.dgBlackFMixedCross` with the crossing
scaled before deriving. The dg derived categories `DG.DerivedCategory` carry no `Linear`
instance, so the scalar stays inside `NatTrans.mapDerivedCategory`. -/
theorem dgBlackFMixedCrossMate_eq_comparisonConj_smul (hQ : KLRSymm Q) (hab : a ≠ b) :
    letI := blackF_preservesFiniteLimits Q Λ a ν C hRq
    letI := blackF_preservesFiniteColimits Q Λ a ν C hRq
    letI := blackF_preservesFiniteLimits Q Λ b ν C hRq
    letI := blackF_preservesFiniteColimits Q Λ b ν C hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ a
      (rfl : ({a} : Multiset I) + νb = νab) C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ a
      (rfl : ({a} : Multiset I) + νb = νab) C hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ b (mixedSwap ν a b) C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ b (mixedSwap ν a b) C hRq
    dgBlackFMixedCrossMate (Λ := Λ) ν a b C hRq hQ =
      comparisonConj
        (Functor.FullyFaithful.ofFullyFaithful (derivedComparison.{0, 0} (TA νab)ᵐᵒᵖ))
        (squarePaste
          (derivedBlackFOfEqComparisonIso.{0, 0} Q Λ (rfl : ({a} : Multiset I) + νb = νab) C hRq)
          (derivedBlackFComparisonIso.{0, 0} Q Λ b ν C hRq))
        (squarePaste (derivedBlackFOfEqComparisonIso.{0, 0} Q Λ (mixedSwap ν a b) C hRq)
          (derivedBlackFComparisonIso.{0, 0} Q Λ a ν C hRq))
        ((Functor.mapDerivedCategoryCompIso (blackF Q Λ b ν)
            (blackFOfEq Q Λ a (rfl : ({a} : Multiset I) + νb = νab))).hom ≫
          NatTrans.mapDerivedCategory
            (F := blackF Q Λ b ν ⋙ blackFOfEq Q Λ a (rfl : ({a} : Multiset I) + νb = νab))
            (G := blackF Q Λ a ν ⋙ blackFOfEq Q Λ b (mixedSwap ν a b))
            ((extremalCoeff C Q a b * (extremalCoeff C Q b a)⁻¹) •
              indCrossOfEq Λ hQ a b rfl rfl rfl (mixedSwap ν a b)) ≫
          (Functor.mapDerivedCategoryCompIso (blackF Q Λ a ν)
            (blackFOfEq Q Λ b (mixedSwap ν a b))).inv) := by
  let := blackF_preservesFiniteLimits Q Λ a ν C hRq
  let := blackF_preservesFiniteColimits Q Λ a ν C hRq
  let := blackF_preservesFiniteLimits Q Λ b ν C hRq
  let := blackF_preservesFiniteColimits Q Λ b ν C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ a
    (rfl : ({a} : Multiset I) + νb = νab) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ a
    (rfl : ({a} : Multiset I) + νb = νab) C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ b (mixedSwap ν a b) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ b (mixedSwap ν a b) C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ b
    (rfl : ({b} : Multiset I) + ν = νb) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ b
    (rfl : ({b} : Multiset I) + ν = νb) C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ a
    (rfl : ({a} : Multiset I) + ν = νa) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ a
    (rfl : ({a} : Multiset I) + ν = νa) C hRq
  have hder := conjugateEquiv_comp_mapDerivedCategory_between
    (blackEFAdjunctionOfEq Q Λ a C hRq (rfl : ({a} : Multiset I) + νb = νab))
    (blackEFAdjunctionOfEq Q Λ b C hRq (rfl : ({b} : Multiset I) + ν = νb))
    (blackEFAdjunctionOfEq Q Λ b C hRq (mixedSwap ν a b))
    (blackEFAdjunctionOfEq Q Λ a C hRq (rfl : ({a} : Multiset I) + ν = νa))
    (resCrossOfEq Λ hQ a b rfl rfl rfl (mixedSwap ν a b))
  rw [blackEFAdjunctionOfEq_conjugate_mixedCross Q Λ C hRq hQ hab] at hder
  exact conjugateEquiv_eq_of_comparison_between
    (squarePaste (derivedBlackEComparisonIso.{0, 0} Q Λ b ν)
      (derivedBlackEOfEqComparisonIso.{0, 0} Q Λ (rfl : ({a} : Multiset I) + νb = νab)))
    (squarePaste
      (derivedBlackFOfEqComparisonIso.{0, 0} Q Λ (rfl : ({a} : Multiset I) + νb = νab) C hRq)
      (derivedBlackFComparisonIso.{0, 0} Q Λ b ν C hRq))
    (squarePaste (derivedBlackEComparisonIso.{0, 0} Q Λ a ν)
      (derivedBlackEOfEqComparisonIso.{0, 0} Q Λ (mixedSwap ν a b)))
    (squarePaste (derivedBlackFOfEqComparisonIso.{0, 0} Q Λ (mixedSwap ν a b) C hRq)
      (derivedBlackFComparisonIso.{0, 0} Q Λ a ν C hRq))
    (adj₁' := (blackEFAdjunctionOfEq Q Λ a C hRq
        (rfl : ({a} : Multiset I) + νb = νab)).mapDerivedCategory.comp
      (blackEFAdjunctionOfEq Q Λ b C hRq (rfl : ({b} : Multiset I) + ν = νb)).mapDerivedCategory)
    (adj₂' := (blackEFAdjunctionOfEq Q Λ b C hRq (mixedSwap ν a b)).mapDerivedCategory.comp
      (blackEFAdjunctionOfEq Q Λ a C hRq (rfl : ({a} : Multiset I) + ν = νa)).mapDerivedCategory)
    (comp_counit_map_of_comparison
      (derivedBlackEFAdjunctionOfEq_counit_comparison (rfl : ({a} : Multiset I) + νb = νab) C
        hRq)
      (derivedBlackEFAdjunctionOfEq_counit_comparison (rfl : ({b} : Multiset I) + ν = νb) C hRq))
    (comp_counit_map_of_comparison
      (derivedBlackEFAdjunctionOfEq_counit_comparison (mixedSwap ν a b) C hRq)
      (derivedBlackEFAdjunctionOfEq_counit_comparison (rfl : ({a} : Multiset I) + ν = νa) C hRq))
    _ _ hder _ _
    (isComparisonConj_comparisonConj _ _ _ _)
    (isComparisonConj_comparisonConj _ _ _ _)

section Plus

set_option hygiene false in
local notation "pa" μ:max i':max => plusWeight_assoc μ ν₀ i'
set_option hygiene false in
local notation "pms" => plusWeight_assoc_mixed_swap (ν₀ := ν₀) ν a b

variable [DG.HasDerivedCategory.{0, 0} (TPp ν)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TPp νa)ᵐᵒᵖ]
  [DG.HasDerivedCategory.{0, 0} (TPp νb)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TPp νab)ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp νa)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp νb)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp νab)ᵐᵒᵖ)]

set_option linter.unusedSectionVars false in
/-- **The conjugate crossing of different colours on `𝔉⁺_b 𝔉⁺_a` is `ext(a,b) ext(b,a)⁻¹`
times the crossing** (Webster, arXiv:1309.3796v3, Theorem 4.31, §4.6 and §7.3, proof of
Proposition 7.21), for `a ≠ b`: on derived categories of dg modules over `T^{λ⁺}`, the conjugate
`CupCap.dgPlusFMixedCrossMate` along `𝔈⁺_a 𝔈⁺_b ⊣ 𝔉⁺_b 𝔉⁺_a` of the crossing on `𝔈⁺_a 𝔈⁺_b`
is the conjugate along the pasted comparison isomorphisms of the derived
`ext(a,b) ext(b,a)⁻¹ • indCrossOfEq a b` of `T^{λ⁺}`, that is, `CupCap.dgPlusFMixedCross` with
the crossing scaled before deriving. The dg derived categories `DG.DerivedCategory` carry no
`Linear` instance, so the scalar stays inside `NatTrans.mapDerivedCategory`. -/
theorem dgPlusFMixedCrossMate_eq_comparisonConj_smul (hQ : KLRSymm Q) (hab : a ≠ b) :
    letI := blackF_preservesFiniteLimits Q Λ a ν C hRq
    letI := blackF_preservesFiniteColimits Q Λ a ν C hRq
    letI := blackF_preservesFiniteLimits Q Λ b ν C hRq
    letI := blackF_preservesFiniteColimits Q Λ b ν C hRq
    letI := projective_plusCorner k Q Λ Λc j hj ν₀ ν a C hRq
    letI := functor_preservesFiniteLimits (aT ν a)
    letI := functor_preservesFiniteColimits (aT ν a)
    letI := projective_plusCorner k Q Λ Λc j hj ν₀ ν b C hRq
    letI := functor_preservesFiniteLimits (aT ν b)
    letI := functor_preservesFiniteColimits (aT ν b)
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl a (pa ν a) C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl a (pa ν a) C hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl b (pa ν b) C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl b (pa ν b) C hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl a (pa νb a) C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl a (pa νb a) C hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl b (pms) C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl b (pms) C hRq
    dgPlusFMixedCrossMate k Q Λ Λc j hj ν₀ ν a b C hRq hQ =
      comparisonConj
        (Functor.FullyFaithful.ofFullyFaithful (derivedComparison.{0, 0} (TPp νab)ᵐᵒᵖ))
        (squarePaste (derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀
            (rfl : ({a} : Multiset I) + νb = νab) C hRq (pa νb a))
          (derivedPlusFComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν b C hRq))
        (squarePaste (derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ (mixedSwap ν a b)
            C hRq (pms))
          (derivedPlusFComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν a C hRq))
        ((Functor.mapDerivedCategoryCompIso (blackFOfEq Q pl b (pa ν b))
            (blackFOfEq Q pl a (pa νb a))).hom ≫
          ((extremalCoeff C Q a b * (extremalCoeff C Q b a)⁻¹) •
            indCrossOfEq pl hQ a b (pa ν b) (pa νb a) (pa ν a) (pms)).mapDerivedCategory ≫
          (Functor.mapDerivedCategoryCompIso (blackFOfEq Q pl a (pa ν a))
            (blackFOfEq Q pl b (pms))).inv) := by
  let := blackF_preservesFiniteLimits Q Λ a ν C hRq
  let := blackF_preservesFiniteColimits Q Λ a ν C hRq
  let := blackF_preservesFiniteLimits Q Λ b ν C hRq
  let := blackF_preservesFiniteColimits Q Λ b ν C hRq
  let := projective_plusCorner k Q Λ Λc j hj ν₀ ν a C hRq
  let := functor_preservesFiniteLimits (aT ν a)
  let := functor_preservesFiniteColimits (aT ν a)
  let := projective_plusCorner k Q Λ Λc j hj ν₀ ν b C hRq
  let := functor_preservesFiniteLimits (aT ν b)
  let := functor_preservesFiniteColimits (aT ν b)
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl a (pa ν a) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl a (pa ν a) C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl b (pa ν b) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl b (pa ν b) C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl a (pa νb a) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl a (pa νb a) C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl b (pms) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl b (pms) C hRq
  have hder := conjugateEquiv_comp_mapDerivedCategory_between
    (blackEFAdjunctionOfEq Q pl a C hRq (pa νb a))
    (blackEFAdjunctionOfEq Q pl b C hRq (pa ν b))
    (blackEFAdjunctionOfEq Q pl b C hRq (pms))
    (blackEFAdjunctionOfEq Q pl a C hRq (pa ν a))
    (resCrossOfEq pl hQ a b (pa ν b) (pa νb a) (pa ν a) (pms))
  rw [blackEFAdjunctionOfEq_conjugate_mixedCross Q pl C hRq hQ hab] at hder
  exact conjugateEquiv_eq_of_comparison_between
    (squarePaste (derivedPlusEComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν b)
      (derivedPlusEOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀
        (rfl : ({a} : Multiset I) + νb = νab) (pa νb a)))
    (squarePaste (derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀
        (rfl : ({a} : Multiset I) + νb = νab) C hRq (pa νb a))
      (derivedPlusFComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν b C hRq))
    (squarePaste (derivedPlusEComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν a)
      (derivedPlusEOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ (mixedSwap ν a b) (pms)))
    (squarePaste (derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ (mixedSwap ν a b) C hRq
        (pms))
      (derivedPlusFComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν a C hRq))
    (adj₁' := (blackEFAdjunctionOfEq Q pl a C hRq (pa νb a)).mapDerivedCategory.comp
      (blackEFAdjunctionOfEq Q pl b C hRq (pa ν b)).mapDerivedCategory)
    (adj₂' := (blackEFAdjunctionOfEq Q pl b C hRq (pms)).mapDerivedCategory.comp
      (blackEFAdjunctionOfEq Q pl a C hRq (pa ν a)).mapDerivedCategory)
    (comp_counit_map_of_comparison
      (derivedPlusEFAdjunctionOfEq_counit_comparison (rfl : ({a} : Multiset I) + νb = νab) C hRq
        (pa νb a))
      (derivedPlusEFAdjunction_counit_comparisonOfEq (Λ := Λ) ν b C hRq))
    (comp_counit_map_of_comparison
      (derivedPlusEFAdjunctionOfEq_counit_comparison (mixedSwap ν a b) C hRq (pms))
      (derivedPlusEFAdjunction_counit_comparisonOfEq (Λ := Λ) ν a C hRq))
    _ _ hder _ _
    (isComparisonConj_comparisonConj _ _ _ _)
    (isComparisonConj_comparisonConj _ _ _ _)

end Plus

end MixedCross

end Categorification.Stendhal.CupCap
