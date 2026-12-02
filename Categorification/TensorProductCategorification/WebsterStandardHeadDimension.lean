/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StandardHeadProjectiveDimension
import Categorification.TensorProductCategorification.WebsterKernelFiltration

/-!
# Projective dimension from the kernels of Webster's standard heads

Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
§8.1, proof of Proposition 8.3, p. 84. For each simple label of a block, the
stratum projective cover induces an epimorphism from the corresponding standard.
If each kernel has a filtration by simples of strictly lower label, the block has
a uniform homological bound on finite-dimensional modules.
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
local notation "σ" => websterSimpleLabelling Q Λ (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)

/-- The map from a standard to its labelled simple, adjoint to the projective cover
in the stratum of the label. -/
def websterStandardHead (l : SimpleLabel A) : websterStandard Q Λ hR l ⟶ l.simple :=
  (((labelStandardizationAdjunction (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ) ((σ).ρ l)).homEquiv
      (websterSubProj Q Λ hR l) ⟨l.simple, (σ).le_simple l⟩).symm (websterSubProjCover Q Λ hR l)).hom

theorem epi_websterStandardHead (l : SimpleLabel A) : Epi (websterStandardHead Q Λ hR l) := by
  let Lσ : ((σ).le ((σ).ρ l)).FullSubcategory := ⟨l.simple, (σ).le_simple l⟩
  have : Simple Lσ.obj := SimpleLabel.simple_simple l
  have := isSerreClass_simpleLabelling_le (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ).idem ((σ).ρ l)
  exact epi_labelStandardCover (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ) ((σ).ρ l) Lσ
    (simple_labelStratumQuotient (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
      (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ) l)
    (isProjectiveCover_websterSubProjCover Q Λ hR l)

/-- Finite homological dimension in Webster, arXiv:1309.3796v3, proof of Proposition 8.3.
For Rouquier parameters, the remaining route hypothesis is a lower simple filtration
of each standard head kernel. Minuscule labels should give this filtration. -/
theorem webster_hasProjectiveDimensionLE_of_lowerHeadFiltrations (hQ : KLRSymm Q)
    (hhead : ∀ l : SimpleLabel A, HasFiltration
      (fun X => ∃ j : SimpleLabel A, (σ).ρ j < (σ).ρ l ∧ Nonempty (X ≅ j.simple))
      (kernel (websterStandardHead Q Λ hR l)))
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    HasProjectiveDimensionLE (ModuleCat.of A M) (2 * Nat.card (SimpleLabel A)) := by
  have := tensorProductAlgebra_finite Λ ν hR
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k _
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have := isSerreClass_simpleLabelling_le (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ).idem
  have := fun ξ => isSerreClass_simpleLabelling_ltIn (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ).idem ξ
  have : Finite (σ).Λ := finite_simpleLabel_tensorProduct Q Λ hR
  let S := websterStandardStratificationOfKLRSymm (ν := ν) Q Λ hR hQ
  have hS : S.HasLowerHeadFiltrations := fun l =>
    ⟨websterStandardHead Q Λ hR l, epi_websterStandardHead Q Λ hR l, hhead l⟩
  exact S.hasProjectiveDimensionLE_of_lowerHeadFiltrations hS
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

end Categorification.TensorProductCategorification
