/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossTrace
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossCyclic
import Categorification.WeightedKLR.Rigidity.CupCapProp721CrossMateDirect
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendCapTraceCross
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendCapFDerivedDGTwo

/-!
# The conjugate crossing on `𝔉_i²` is the crossing

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21 (the crossings of the categorical action on derived categories, §4.6). On
derived categories of dg modules over `T^λ`, the crossing on `𝔉_i²` was defined in two ways:
directly, as the conjugate along the pasted comparison isomorphisms of the derived crossing
`indCrossOfEq` on inductions (`CupCap.dgBlackFCross`), and as the conjugate along the composite
adjunction `𝔈_i² ⊣ 𝔉_i²` of the crossing on `𝔈_i²` (`CupCap.dgBlackFCrossMate`), which is the
form used by the quantum trace statements. They agree (`CupCap.dgBlackFCrossMate_eq_dgBlackFCross`).

On modules this is the symmetry of the two-step trace of Theorem 4.31 against the crossing
(`CupCap.blackEFAdjunction_conjugate_cross`): the completed black-action crossing is cyclic for
the composite adjunctions (`DoubleDiagram.blackCompleted_cross_isCyclicQ`), which is the
hypothesis of `CupCap.clBlackResIndAdjunctionQ_conjugate_blackCross`. Conjugates along
composite adjunctions pass to derived categories
(`CupCap.conjugateEquiv_comp_mapDerivedCategory`) and along comparison functors
(`CupCap.conjugateEquiv_eq_of_comparison`, with `CupCap.comp_counit_map_of_comparison`).

## Main results

* `CupCap.clBlackResIndAdjunctionQ_conjugate_blackCross_of_cyclic`: the conjugate of the crossing
  along the composite of `clBlackResIndAdjunctionQ` is `indCrossOfEq`.
* `CupCap.blackEFAdjunction_conjugate_cross`: the same for `CupCap.blackEFAdjunction`.
* `CupCap.dgBlackFCrossMate_eq_dgBlackFCross`.

Route hypotheses: none beyond `C`, `hRq : IsRouquierQ C Q` (Webster's setting for
Theorem 4.31) for the adjunction, and `hsym : KLRSymm Q` for the crossing on inductions.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory Limits QuantumGroup QuantumGroup.UDot StringDiagrams KLR KLRAlgebra TwoRep
  CyclotomicAction DoubleDiagram KL3.Diagram MulOpposite InductionAlong DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section CL

open scoped Classical

-- `OrdSeq` carries a second `Fintype` instance; the matrix rings use `Subtype.fintype`.
attribute [-instance] Categorification.Stendhal.instFintypeOrdSeq

variable {I : Type} {ℓ : ℕ} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {hQ : IsRouquierQ C Q}

variable {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{0, 0, 0} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)
  (i : I) (ν : Multiset I)

local notation "νᵢ" => (Singleton.singleton i : Multiset I) + ν

/-- **The completed black-action crossing is cyclic for the composite adjunctions**, in the
form `BlackCrossCyclicQ` used by `clBlackResIndAdjunctionQ_conjugate_blackCross`. -/
theorem blackCrossCyclicQ_of_isCyclic : BlackCrossCyclicQ (Q := Q) (hQ := hQ) P i ν :=
  blackCompleted_cross_isCyclicQ (clDownwardBlockQ Λ C hQ P)
    (clDownwardBlockQ_reflectedBlack P) i ν

/-- **The conjugate of the crossing along `𝔈_i² ⊣ 𝔉_i²` is the crossing on `𝔉_i²`** (Webster,
arXiv:1309.3796v3, Theorem 4.31 and §5.1), for the composite of the adjunctions
`clBlackResIndAdjunctionQ` with an auxiliary presentation `P` as in Theorem 4.30. -/
theorem clBlackResIndAdjunctionQ_conjugate_blackCross_of_cyclic (hsym : KLRSymm Q) :
    conjugateEquiv ((clBlackResIndAdjunctionQ.{0, 0} hP hwf i (νᵢ)).comp
          (clBlackResIndAdjunctionQ.{0, 0} hP hwf i ν))
        ((clBlackResIndAdjunctionQ.{0, 0} hP hwf i (νᵢ)).comp
          (clBlackResIndAdjunctionQ.{0, 0} hP hwf i ν)) (blackCross Q Λ i ν) =
      indCrossOfEq Λ hsym i i (rfl : ({i} : Multiset I) + ν = _) rfl rfl rfl :=
  clBlackResIndAdjunctionQ_conjugate_blackCross hP hwf i ν hsym
    (blackCrossCyclicQ_of_isCyclic i ν)

end CL

section Black

variable {I : Type} [inst : DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (i : I) (ν : Multiset I)

set_option hygiene false in
local notation "νᵢ" => ((Singleton.singleton i : Multiset I) + ν)

/-- **The conjugate of the crossing along `𝔈_i² ⊣ 𝔉_i²` is the crossing on `𝔉_i²`** (Webster,
arXiv:1309.3796v3, Theorem 4.31 and §5.1): on right `T^λ`-modules, the conjugate along the
composite of `CupCap.blackEFAdjunction` of the crossing `blackCross` on `𝔈_i²` is the crossing
`indCrossOfEq` on `𝔉_i²`, the conjugate of `blackCross` along `𝔉_i² ⊣ 𝔈_i²`. -/
theorem blackEFAdjunction_conjugate_cross (C : QuantumGroup.CartanDatum I)
    (hRq : IsRouquierQ C Q) (hsym : KLRSymm Q) :
    conjugateEquiv ((blackEFAdjunction Q Λ i νᵢ C hRq).comp (blackEFAdjunction Q Λ i ν C hRq))
        ((blackEFAdjunction Q Λ i νᵢ C hRq).comp (blackEFAdjunction Q Λ i ν C hRq))
        (blackCross Q Λ i ν) =
      indCrossOfEq Λ hsym i i (rfl : ({i} : Multiset I) + ν = _) rfl rfl rfl := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact clBlackResIndAdjunctionQ_conjugate_blackCross_of_cyclic (hQ := hRq)
    (P := ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun r => r.elim⟩)
    (fun r => r.elim) (fun r => r.elim) i ν hsym

end Black

section Derived

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  (ν : Multiset I) (i : I)

set_option hygiene false in
local notation "νᵢ" => ((Singleton.singleton i : Multiset I) + ν)
set_option hygiene false in
local notation "νᵢᵢ" =>
  ((Singleton.singleton i : Multiset I) + ((Singleton.singleton i : Multiset I) + ν))
set_option hygiene false in
local notation "TA" μ:max => TensorProductAlgebra k Q Λ μ

private theorem blackE_additive_fCrossMateDirect (μ : Multiset I) : (blackE Q Λ i μ).Additive :=
  inferInstanceAs (resFunctor.{0, 0} (appendBlackOp Q Λ i μ)).Additive

private theorem blackF_additive_fCrossMateDirect (μ : Multiset I) : (blackF Q Λ i μ).Additive :=
  inferInstanceAs (InductionAlong.functor.{0, 0} (appendBlackOp Q Λ i μ)).Additive

attribute [local instance] blackE_additive_fCrossMateDirect blackF_additive_fCrossMateDirect

variable [DG.HasDerivedCategory.{0, 0} (TA ν)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TA νᵢ)ᵐᵒᵖ]
  [DG.HasDerivedCategory.{0, 0} (TA νᵢᵢ)ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA νᵢ)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TA νᵢᵢ)ᵐᵒᵖ)]
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

/-- **The conjugate crossing on `𝔉_i²` is the crossing** (Webster, arXiv:1309.3796v3,
Theorem 4.31, §4.6 and §7.3, proof of Proposition 7.21): on derived categories of dg modules
over `T^λ`, the conjugate along `𝔈_i² ⊣ 𝔉_i²` of the crossing on `𝔈_i²` is the crossing on
`𝔉_i²`. -/
theorem dgBlackFCrossMate_eq_dgBlackFCross (hsym : KLRSymm Q) :
    letI := blackF_preservesFiniteLimits Q Λ i ν C hRq
    letI := blackF_preservesFiniteColimits Q Λ i ν C hRq
    letI := blackF_preservesFiniteLimits Q Λ i νᵢ C hRq
    letI := blackF_preservesFiniteColimits Q Λ i νᵢ C hRq
    dgBlackFCrossMate (Λ := Λ) ν i C hRq =
      dgBlackFCross.{0, 0} (Q := Q) (Λ := Λ) ν i C hRq hsym := by
  let := blackF_preservesFiniteLimits Q Λ i ν C hRq
  let := blackF_preservesFiniteColimits Q Λ i ν C hRq
  let := blackF_preservesFiniteLimits Q Λ i νᵢ C hRq
  let := blackF_preservesFiniteColimits Q Λ i νᵢ C hRq
  have hder := conjugateEquiv_comp_mapDerivedCategory (blackEFAdjunction Q Λ i νᵢ C hRq)
    (blackEFAdjunction Q Λ i ν C hRq) (blackCross Q Λ i ν)
  rw [blackEFAdjunction_conjugate_cross Q Λ i ν C hRq hsym] at hder
  exact conjugateEquiv_eq_of_comparison
    (squarePaste (derivedBlackEComparisonIso.{0, 0} Q Λ i ν)
      (derivedBlackEComparisonIso.{0, 0} Q Λ i νᵢ))
    (squarePaste (derivedBlackFComparisonIso.{0, 0} Q Λ i νᵢ C hRq)
      (derivedBlackFComparisonIso.{0, 0} Q Λ i ν C hRq))
    (adj' := (derivedBlackResIndAdjunction.{0} Q Λ i νᵢ C hRq
        (blackEFAdjunction Q Λ i νᵢ C hRq)).comp
      (derivedBlackResIndAdjunction.{0} Q Λ i ν C hRq (blackEFAdjunction Q Λ i ν C hRq)))
    (comp_counit_map_of_comparison
      (fun d => adjunctionOfComparison_counit_map
        (derivedComparisonEquivalence.{0, 0} (TA νᵢᵢ)ᵐᵒᵖ)
        (derivedComparisonEquivalence.{0, 0} (TA νᵢ)ᵐᵒᵖ)
        (derivedBlackResIndAdjunction.{0} Q Λ i νᵢ C hRq (blackEFAdjunction Q Λ i νᵢ C hRq))
        (derivedBlackEComparisonIso.{0, 0} Q Λ i νᵢ)
        (derivedBlackFComparisonIso.{0, 0} Q Λ i νᵢ C hRq) d)
      (fun d => adjunctionOfComparison_counit_map
        (derivedComparisonEquivalence.{0, 0} (TA νᵢ)ᵐᵒᵖ)
        (derivedComparisonEquivalence.{0, 0} (TA ν)ᵐᵒᵖ)
        (derivedBlackResIndAdjunction.{0} Q Λ i ν C hRq (blackEFAdjunction Q Λ i ν C hRq))
        (derivedBlackEComparisonIso.{0, 0} Q Λ i ν)
        (derivedBlackFComparisonIso.{0, 0} Q Λ i ν C hRq) d))
    _ _ hder _ _
    (isComparisonConj_comparisonConj _ _ _ _)
    (isComparisonConj_comparisonConj _ _ _ _)

end Derived

end Categorification.Stendhal.CupCap
