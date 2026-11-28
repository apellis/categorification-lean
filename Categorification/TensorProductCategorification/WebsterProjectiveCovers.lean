/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratification
import Categorification.TensorProductCategorification.FiniteDimensionalProjectiveCover
import Categorification.TensorProductCategorification.StratumQuotientSimple
import Categorification.WeightedKLR.RedStrands.TensorFinite

/-!
# Projective covers for the standard stratification of `T^λ_ν`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Corollary 5.22, in the form of Losev–Webster, arXiv:1303.1336v3, Definition 2.1. For Rouquier
parameters `T^λ_ν` is finite-dimensional (`tensorProductAlgebra_finite`), so:

* `finiteDimensional_stratumRing`, `finiteDimensional_stratumCorner`: the quotients `A ⧸ I_ξ`
  and the corners `ē_ξ (A ⧸ I_ξ) ē_ξ` of a finite-dimensional algebra are finite-dimensional.
* `finite_simpleLabel_tensorProduct`: there are finitely many simple `T^λ_ν`-modules.
* `websterProj`, `isProjectiveCover_websterProjCover`: the projective covers `P(λ) ⟶ L(λ)`.
* `websterSubProj`, `isProjectiveCover_websterSubProjCover`: the projective covers
  `P_ξ(λ) ⟶ π_ξ L(λ)` in `C_ξ`, `ξ = ρ(λ)`, of the simple modules `π_ξ L(λ)`
  (`simple_labelStratumQuotient`).
* `websterStandardStratificationOfRouquier`: the `StandardStratification` of `T^λ_ν`-modules,
  with the condition on projectives (`exists_epi`) as its only input.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR CategoryTheory Limits

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u

section Generic

variable (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
  {T : Type*} [Fintype T] (e : T → A) {Ξ : Type*} [PartialOrder Ξ] (β : T → Ξ) (ξ : Ξ)

omit [Fintype T] in
/-- The quotient `A ⧸ I_ξ` of a finite-dimensional algebra is finite-dimensional. -/
theorem finiteDimensional_stratumRing : FiniteDimensional k (StratumRing e β ξ) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (stratumIdeal e β ξ)).toLinearMap
    Ideal.Quotient.mk_surjective

/-- The corner `ē_ξ (A ⧸ I_ξ) ē_ξ` of a finite-dimensional algebra is finite-dimensional. -/
theorem finiteDimensional_stratumCorner (he : OrthogonalIdempotents e) :
    FiniteDimensional k (StratumCorner β ξ he) :=
  have := finiteDimensional_stratumRing k e β ξ
  Module.Finite.of_injective
    ({ toFun := Subtype.val
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : StratumCorner β ξ he →ₗ[k] StratumRing e β ξ)
    Subtype.val_injective

end Generic

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {ν : Multiset I}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  {C : QuantumGroup.CartanDatum I} (hR : IsRouquierQ C Q)

local notation "A" => TensorProductAlgebra k Q Λ ν

include hR in
/-- **Finitely many simple `T^λ_ν`-modules**, for Rouquier parameters. -/
theorem finite_simpleLabel_tensorProduct : Finite (SimpleLabel A) :=
  have := tensorProductAlgebra_finite Λ ν hR
  finite_simpleLabel k

include hR in
/-- Every simple `T^λ_ν`-module has a projective cover, for Rouquier parameters. -/
theorem exists_isProjectiveCover_tensorProduct (l : SimpleLabel A) :
    ∃ (P : ModuleCat.{0} A) (p : P ⟶ l.simple), IsProjectiveCover p :=
  have := tensorProductAlgebra_finite Λ ν hR
  exists_isProjectiveCover k l.simple inferInstance

/-- The projective cover `P(λ)` of the simple `T^λ_ν`-module `L(λ)`. -/
def websterProj (l : SimpleLabel A) : ModuleCat.{0} A :=
  (exists_isProjectiveCover_tensorProduct Q Λ hR l).choose

/-- The projective cover `P(λ) ⟶ L(λ)`. -/
def websterProjCover (l : SimpleLabel A) : websterProj Q Λ hR l ⟶ l.simple :=
  (exists_isProjectiveCover_tensorProduct Q Λ hR l).choose_spec.choose

/-- `P(λ) ⟶ L(λ)` is a projective cover. -/
theorem isProjectiveCover_websterProjCover (l : SimpleLabel A) :
    IsProjectiveCover (websterProjCover Q Λ hR l) :=
  (exists_isProjectiveCover_tensorProduct Q Λ hR l).choose_spec.choose_spec

include hR in
/-- `π_ξ L(λ)` has a projective cover in `C_ξ`, `ξ = ρ(λ)`, for Rouquier parameters. -/
theorem exists_isProjectiveCover_websterStratumQuotient (l : SimpleLabel A) :
    ∃ (P : ModuleCat.{0} (StratumCorner (loadingCount (ν := ν))
      (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l).1
      (orthogonalIdempotents_loadingIdem Q Λ)))
      (p : P ⟶ (labelStratumQuotient (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
        (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ)
        _).obj ⟨l.simple, (websterSimpleLabelling Q Λ
          (finite_simpleLabel_tensorProduct Q Λ hR)).le_simple l⟩),
      IsProjectiveCover p :=
  have := tensorProductAlgebra_finite Λ ν hR
  have := finiteDimensional_stratumCorner k (loadingIdem Q Λ (ν := ν)) loadingCount
    (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l).1
    (orthogonalIdempotents_loadingIdem Q Λ)
  exists_isProjectiveCover k _ (simple_labelStratumQuotient (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ) l)

/-- The projective cover `P_ξ(λ)` of `π_ξ L(λ)` in `C_ξ`, `ξ = ρ(λ)`. -/
def websterSubProj (l : SimpleLabel A) :
    ModuleCat.{0} (StratumCorner (loadingCount (ν := ν))
      (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l).1
      (orthogonalIdempotents_loadingIdem Q Λ)) :=
  (exists_isProjectiveCover_websterStratumQuotient Q Λ hR l).choose

/-- The projective cover `P_ξ(λ) ⟶ π_ξ L(λ)`. -/
def websterSubProjCover (l : SimpleLabel A) :
    websterSubProj Q Λ hR l ⟶ (labelStratumQuotient (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) _).obj ⟨l.simple, (websterSimpleLabelling Q Λ
        (finite_simpleLabel_tensorProduct Q Λ hR)).le_simple l⟩ :=
  (exists_isProjectiveCover_websterStratumQuotient Q Λ hR l).choose_spec.choose

/-- `P_ξ(λ) ⟶ π_ξ L(λ)` is a projective cover. -/
theorem isProjectiveCover_websterSubProjCover (l : SimpleLabel A) :
    IsProjectiveCover (websterSubProjCover Q Λ hR l) :=
  (exists_isProjectiveCover_websterStratumQuotient Q Λ hR l).choose_spec.choose_spec

/-- The standard object `Δ(λ) = Δ_{ρ(λ)} P_{ρ(λ)}(λ)` of `T^λ_ν`-mod. -/
abbrev websterStandard (l : SimpleLabel A) : ModuleCat.{0} A :=
  ((labelStandardization (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ)
    (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l)).obj
      (websterSubProj Q Λ hR l)).obj

/-- The condition on projectives of Losev–Webster, Definition 2.1, for `T^λ_ν`: an epimorphism
`P(λ) ⟶ Δ(λ)` whose kernel is filtered by standard objects `Δ(μ)` with `ρ(λ) < ρ(μ)`. -/
def WebsterProjectiveCondition : Prop :=
  ∀ l : SimpleLabel A, ∃ f : websterProj Q Λ hR l ⟶ websterStandard Q Λ hR l,
    Epi f ∧ HasFiltration (fun X => ∃ l',
      greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l <
        greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l' ∧
      Nonempty (X ≅ websterStandard Q Λ hR l')) (kernel f)

/-- **The standard stratification of `T^λ_ν`-modules for Rouquier parameters** (Webster,
arXiv:1309.3796v3, Corollary 5.22; Losev–Webster, arXiv:1303.1336v3, Definition 2.1): the
labelling, `π_ξ`, `Δ_ξ ⊣ π_ξ`, the exactness of `Δ_ξ` and the projective covers are proved; the
condition on projectives `WebsterProjectiveCondition` is the input. -/
def websterStandardStratificationOfRouquier (hQ : KLRSymm Q)
    (hproj : WebsterProjectiveCondition (ν := ν) Q Λ hR) :
    haveI := isSerreClass_simpleLabelling_le (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ).idem
    haveI := fun ξ => isSerreClass_simpleLabelling_ltIn (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ).idem ξ
    StandardStratification
      (websterSimpleLabelling Q Λ (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)) :=
  websterStandardStratification Q Λ hQ (finite_simpleLabel_tensorProduct Q Λ hR)
    (websterProj Q Λ hR) (websterProjCover Q Λ hR) (isProjectiveCover_websterProjCover Q Λ hR)
    (websterSubProj Q Λ hR) (websterSubProjCover Q Λ hR)
    (isProjectiveCover_websterSubProjCover Q Λ hR) hproj

end Categorification.TensorProductCategorification
