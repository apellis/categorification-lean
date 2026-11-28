/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterProjectiveCovers
import Categorification.TensorProductCategorification.StandardizationProjectiveCover

/-!
# The epimorphisms `P(λ) ⟶ Δ(λ)` for `T^λ_ν`

Part of the condition on projectives of Losev–Webster, arXiv:1303.1336v3, Definition 2.1, for
the stratification of Webster, arXiv:1309.3796v3, Corollary 5.27, with Rouquier parameters:

* `exists_epi_websterProj`: the projective cover `P(λ)` maps epimorphically onto the standard
  module `Δ(λ)`.
* `WebsterKernelFiltrationCondition`: the kernel of every epimorphism `P(λ) ⟶ Δ(λ)` is
  filtered by standard modules `Δ(μ)` with `ρ(λ) < ρ(μ)`; this is what remains of the condition
  on projectives.
* `websterProjectiveCondition_of_kernelFiltration`: it implies `WebsterProjectiveCondition`.
* `websterStandardStratificationOfKernelFiltration`: the standard stratification of `T^λ_ν`-modules
  with the kernel filtration as its only input.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR CategoryTheory Limits

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {ν : Multiset I}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  {C : QuantumGroup.CartanDatum I} (hR : IsRouquierQ C Q)

local notation "A" => TensorProductAlgebra k Q Λ ν

/-- **`P(λ)` maps onto `Δ(λ)`**: for Rouquier parameters, the projective cover of the simple
`T^λ_ν`-module `L(λ)` has an epimorphism onto the standard module `Δ(λ)`. -/
theorem exists_epi_websterProj (l : SimpleLabel A) :
    ∃ f : websterProj Q Λ hR l ⟶ websterStandard Q Λ hR l, Epi f :=
  have := isSerreClass_simpleLabelling_le (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ).idem
    (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l)
  have := (isProjectiveCover_websterProjCover Q Λ hR l).projective
  have := (isProjectiveCover_websterProjCover Q Λ hR l).epi
  exists_epi_labelStandardization (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ) l
    (isProjectiveCover_websterSubProjCover Q Λ hR l) (websterProjCover Q Λ hR l)

/-- The kernel part of the condition on projectives of Losev–Webster, arXiv:1303.1336v3,
Definition 2.1, for `T^λ_ν`: the kernel of every epimorphism `P(λ) ⟶ Δ(λ)` is filtered by
standard modules `Δ(μ)` with `ρ(λ) < ρ(μ)`. -/
def WebsterKernelFiltrationCondition : Prop :=
  ∀ l : SimpleLabel A, ∀ f : websterProj Q Λ hR l ⟶ websterStandard Q Λ hR l, Epi f →
    HasFiltration (fun X => ∃ l',
      greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l <
        greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l' ∧
      Nonempty (X ≅ websterStandard Q Λ hR l')) (kernel f)

/-- The kernel filtration gives the condition on projectives, the epimorphisms
`P(λ) ⟶ Δ(λ)` coming from `exists_epi_websterProj`. -/
theorem websterProjectiveCondition_of_kernelFiltration
    (hker : WebsterKernelFiltrationCondition (ν := ν) Q Λ hR) :
    WebsterProjectiveCondition (ν := ν) Q Λ hR := fun l =>
  have ⟨f, hf⟩ := exists_epi_websterProj Q Λ hR l
  ⟨f, hf, hker l f hf⟩

/-- **The standard stratification of `T^λ_ν`-modules for Rouquier parameters** (Webster,
arXiv:1309.3796v3, Corollary 5.27; Losev–Webster, arXiv:1303.1336v3, Definition 2.1), with the
filtration of the kernels of `P(λ) ⟶ Δ(λ)` (`WebsterKernelFiltrationCondition`) as its only
input. -/
def websterStandardStratificationOfKernelFiltration (hQ : KLRSymm Q)
    (hker : WebsterKernelFiltrationCondition (ν := ν) Q Λ hR) :
    haveI := isSerreClass_simpleLabelling_le (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ).idem
    haveI := fun ξ => isSerreClass_simpleLabelling_ltIn (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ).idem ξ
    StandardStratification
      (websterSimpleLabelling Q Λ (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)) :=
  websterStandardStratificationOfRouquier Q Λ hR hQ
    (websterProjectiveCondition_of_kernelFiltration Q Λ hR hker)

end Categorification.TensorProductCategorification
