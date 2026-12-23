/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.CategoryTheory.PiAbelian
import Categorification.TwoRep.BlockSumExact
import Categorification.TensorProductCategorification.CategoricalAction
import Categorification.WeightedKLR.RedStrands.BlackModuleRouqRelations

/-!
# Webster's action on `T^λ`-modules as a categorical action

Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and
Theorem 4.31; Losev–Webster, arXiv:1303.1336v3, §3.1.

The Rouquier family `Stendhal.blackModuleRouqFamily` on the categories of all right
`T^λ`-modules, with its mixed KLR relations (`blackModuleRouqFamily_upKLR`) and Brundan's mixed
inversion (`blackModuleRouqFamily_mixedInversion`), is a categorical action in the sense of
Losev–Webster (`TensorProductCategorification.CategoricalAction`):

* each weight space, a product of module categories, is abelian for its given preadditive
  structure (`blackModWeightSpace_isAbelianCat`);
* induction `Fᵢ` on weight spaces (the block sums of `blackFOfEq`) is exact, since each block
  induction is exact (Theorem 4.31, `blackFOfEq_preservesFiniteLimits`) and finite biproducts
  are limits and colimits (`blackModE_preservesFiniteLimits`, `blackModE_preservesFiniteColimits`);
* restriction `Eᵢ` on weight spaces is exact blockwise (`blackModF_preservesFiniteLimits`,
  `blackModF_preservesFiniteColimits`).

The result is `blackModuleCategoricalAction`.

## Main definitions

* `Stendhal.blackModuleCategoricalAction`: Webster's categorical action on `T^λ`-modules.

The exactness of block sums and block restrictions is in `TwoRep.BlockSumExact`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Categorification.Stendhal

open QuantumGroup QuantumGroup.UDot StringDiagrams KLR TwoRep CyclotomicAction DoubleDiagram
  KL3.Diagram TensorProductCategorification

open scoped Classical

universe u w u₁

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I}
  {k : Type u} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}

/-- **The weight spaces of Webster's action on `T^λ`-modules are abelian**, for their given
preadditive structure: a product of module categories is abelian. -/
theorem blackModWeightSpace_isAbelianCat (x : X) :
    IsAbelianCat (blackModWeightSpace Q Λ RD Λ₀ x) where
  hasFiniteProducts := CategoryTheory.Pi.hasFiniteProducts
  hasKernels := CategoryTheory.Pi.hasKernels
  hasCokernels := CategoryTheory.Pi.hasCokernels
  isIso_coimageImageComparison f := CategoryTheory.Pi.isIso_coimageImageComparison f

/-- Restriction `Eᵢ` on weight spaces is right exact (each block restriction is exact). -/
theorem blackModF_preservesFiniteColimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteColimits (blackModF Q Λ RD Λ₀ i h).obj :=
  TwoRep.blockRes_preservesFiniteColimits _ _ fun _ =>
    inferInstanceAs (PreservesFiniteColimits (InductionAlong.resFunctor.{u, u} _))

/-- Restriction `Eᵢ` on weight spaces is left exact (a right adjoint). -/
theorem blackModF_preservesFiniteLimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteLimits (blackModF Q Λ RD Λ₀ i h).obj :=
  have : PreservesLimitsOfSize.{0, 0} (TwoRep.blockRes (blockSucc RD Λ₀ i h)
      (moduleEBlock Q Λ RD Λ₀ i h)) :=
    (blockAdjunction (blockSucc RD Λ₀ i h)
      fun _ _ hβ => blackAdjOfEq Q Λ i (blockSucc_eq RD Λ₀ i hβ)).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits
    (TwoRep.blockRes (blockSucc RD Λ₀ i h) (moduleEBlock Q Λ RD Λ₀ i h))

/-- Induction `Fᵢ` on weight spaces is right exact (a left adjoint). -/
theorem blackModE_preservesFiniteColimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteColimits (blackModE Q Λ RD Λ₀ i h).obj :=
  have : PreservesColimitsOfSize.{0, 0} (TwoRep.blockSum (blockSucc RD Λ₀ i h)
      (moduleFBlock Q Λ RD Λ₀ i h)) :=
    (blockAdjunction (blockSucc RD Λ₀ i h)
      fun _ _ hβ => blackAdjOfEq Q Λ i (blockSucc_eq RD Λ₀ i hβ)).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits
    (TwoRep.blockSum (blockSucc RD Λ₀ i h) (moduleFBlock Q Λ RD Λ₀ i h))

/-- **Induction `Fᵢ` on weight spaces is left exact** (Webster, arXiv:1309.3796v3, §4.6,
Theorem 4.31: each block induction is exact). -/
theorem blackModE_preservesFiniteLimits (hQ : IsRouquierQ C Q) (i : I) {x y : X}
    (h : x + RD.iX i = y) : PreservesFiniteLimits (blackModE Q Λ RD Λ₀ i h).obj :=
  TwoRep.blockSum_preservesFiniteLimits _ _ fun _ _ hβ =>
    blackFOfEq_preservesFiniteLimits Λ hQ i (blockSucc_eq RD Λ₀ i hβ)

section Family

variable {hQ : IsRouquierQ C Q} {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom) (hsym : KLRSymm Q)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))

/-- **Webster's action on `T^λ`-modules is a categorical action** (Webster, arXiv:1309.3796v3,
§4.6, Theorem 4.31; Losev–Webster, arXiv:1303.1336v3, §3.1): the Rouquier family
`blackModuleRouqFamily` on the weight spaces of all right `T^λ`-modules, with abelian weight
spaces, exact induction and restriction, the mixed KLR relations for the polynomials `Q` and
Brundan's mixed inversion. The hypotheses are those of `blackModuleRouqFamily`. -/
def blackModuleCategoricalAction : CategoricalAction k RD Q where
  fam := blackModuleRouqFamily hP hwf hsym hΛ₀
  isAbelian x := blackModWeightSpace_isAbelianCat x
  upKLR := blackModuleRouqFamily_upKLR hP hwf hsym hΛ₀
  mixedInversion := blackModuleRouqFamily_mixedInversion hP hwf hsym hΛ₀
  preservesFiniteLimits_E i _ _ h := blackModE_preservesFiniteLimits hQ i h
  preservesFiniteColimits_E i _ _ h := blackModE_preservesFiniteColimits i h
  preservesFiniteLimits_F i _ _ h := blackModF_preservesFiniteLimits i h
  preservesFiniteColimits_F i _ _ h := blackModF_preservesFiniteColimits i h

/-- The Rouquier family of `blackModuleCategoricalAction` is `blackModuleRouqFamily`. -/
theorem blackModuleCategoricalAction_fam :
    (blackModuleCategoricalAction hP hwf hsym hΛ₀).fam = blackModuleRouqFamily hP hwf hsym hΛ₀ :=
  rfl

end Family

end Categorification.Stendhal
