/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.FinitelyGeneratedStratification
import Categorification.TensorProductCategorification.WebsterKernelFiltration

/-!
# The standard stratification of finitely generated `T^λ_ν`-modules

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Corollary 5.22, in the form of I. Losev, B. Webster, arXiv:1303.1336v3, Definition 2.1, on the
category of finitely generated (equivalently finite-dimensional) `T^λ_ν`-modules, the setting of
Losev–Webster §2.1: `websterStandardStratificationOfKLRSymm` restricted to `FGModuleCat` by
`fgStandardStratification`.

## Main definitions

* `websterFGLabelling`: the labelling of the simple `T^λ_ν`-modules on `FGModuleCat`.
* `websterFGStandardStratification`: the `StandardStratification` of `FGModuleCat T^λ_ν`, for
  Rouquier parameters `Q` with `KLRSymm Q`.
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

include hR in
/-- `T^λ_ν` is left noetherian (it is finite-dimensional), for Rouquier parameters. -/
theorem isNoetherianRing_tensorProductAlgebra : IsNoetherianRing A := by
  have := tensorProductAlgebra_finite Λ ν hR
  exact IsNoetherianRing.of_finite k _

/-- **The labelling of the simple finitely generated `T^λ_ν`-modules** by the greatest black
count of their support (`websterSimpleLabelling` on `FGModuleCat`). -/
abbrev websterFGLabelling :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    SimpleLabelling (FGModuleCat A) (Set.range (loadingCount (ℓ := ℓ) (ν := ν))) :=
  haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  fgLabelling (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR)

/-- **The standard stratification of finitely generated `T^λ_ν`-modules** (Webster,
arXiv:1309.3796v3, Corollary 5.22; Losev–Webster, arXiv:1303.1336v3, Definition 2.1), for
Rouquier parameters `Q` with `KLRSymm Q`: `C_ξ` is the category of finitely generated modules
over the corner of the stratum `ξ`. -/
def websterFGStandardStratification (hQ : KLRSymm Q) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    haveI := fun ξ => isSerreClass_fgLabelling_le (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) ξ
    haveI := fun ξ => isSerreClass_fgLabelling_ltIn (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) ξ
    StandardStratification (websterFGLabelling (ν := ν) Q Λ hR) :=
  haveI := tensorProductAlgebra_finite Λ ν hR
  haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  haveI := fun ξ => isSerreClass_fgLabelling_le (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ) ξ
  haveI := fun ξ => isSerreClass_fgLabelling_ltIn (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct (ν := ν) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ) ξ
  fgStandardStratification k (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct Q Λ hR) (orthogonalIdempotents_loadingIdem Q Λ)
    (fun ξ => preservesMonomorphisms_standardizationOfStratum Λ hQ ν ξ.1)
    (websterProj Q Λ hR) (websterProjCover Q Λ hR) (isProjectiveCover_websterProjCover Q Λ hR)
    (websterSubProj Q Λ hR) (websterSubProjCover Q Λ hR)
    (isProjectiveCover_websterSubProjCover Q Λ hR)
    (websterProjectiveCondition_of_kernelFiltration Q Λ hR
      (websterKernelFiltrationCondition Q Λ hR hQ))

end Categorification.TensorProductCategorification
