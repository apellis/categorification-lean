/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratumExact
import Categorification.TensorProductCategorification.WebsterTPCData

/-!
# The standardization functors of Webster's stratification at a block

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Corollary 5.27 (with Definition 5.4 and Proposition 5.26). For a block `b` with `b_0 = 0`, the
standardization functor `Δ_ξ` of the stratum `ξ = blockRoot b` of finitely generated
`T^λ`-modules is the standardization `N ↦ N ⊗_B S^L_α` of Definition 5.4, with `N` viewed as a
right module over the block algebra `B` through `E_ξ ≅ Bᵐᵒᵖ`, as `T^λ`-modules:

* `inductionStandardizationEquiv_smul`, `inductionStandardizationLinearEquiv`: the
  identification `inductionStandardizationEquiv` is `T^λ`-linear;
* `websterFGStandardizationIso`: for `websterFGStandardStratification`;
* `nonempty_websterTupleStandardizationIso`: for the stratification `websterTupleStratification`
  labelled by root tuples, at a label of the fibre with the black counts of `b`.

These are inputs for the clause TPC3 of Losev–Webster, arXiv:1303.1336v3, §3.2, for
`websterTPCData`.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Categorification.TensorProductCategorification
open CategoryTheory Stendhal StendhalAlgebra KLR MulOpposite InductionAlong

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} (hQ : KLRSymm Q)
  (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
  (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))))
  (N : Type) [AddCommGroup N]
  [Module (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) N]

/-- The identification `Δ_ξ N ≅ N ⊗_B S^L_α` is `T^λ`-linear. -/
theorem inductionStandardizationEquiv_smul (a : TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1)))
    (t : Ind N (stratumCornerIncl (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he)) :
    inductionStandardizationEquiv hQ b hb0 he N
        (Ideal.Quotient.mk (stratumIdeal (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1)))
          loadingCount (blockRoot b)) a • t) =
      a • inductionStandardizationEquiv hQ b hb0 he N t := by
  induction t using Ind.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul z n =>
    rw [Ind.smul_tmul]
    change inductionToStandardization hQ b hb0 he N (Ind.tmul _ n) =
      a • inductionToStandardization hQ b hb0 he N (Ind.tmul z n)
    exact (congrArg (fun v => (BalancedTensor.tmul (toBlockLeftStandard b hb0 v)
      (ModuleVia.of (σ := stratumCornerBlockEquiv hQ b hb0 he) n) :
        LeftStandardization Q Λ b rfl (rootNonViolated_of_zero b hb0)
          (ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N)))
      (stratumCornerStandardEquiv_smul _ he a z)).trans (BalancedTensor.smul_tmul' _ _ _).symm
  | add s t hs ht =>
    refine (congrArg (inductionStandardizationEquiv hQ b hb0 he N)
      (smul_add (Ideal.Quotient.mk (stratumIdeal (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1)))
        loadingCount (blockRoot b)) a : StratumRing
          (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))) loadingCount (blockRoot b)) s t)).trans ?_
    refine ((inductionStandardizationEquiv hQ b hb0 he N).map_add _ _).trans ?_
    refine (congrArg₂ (· + ·) hs ht).trans ?_
    refine (smul_add a _ _).symm.trans ?_
    exact congrArg (a • ·) ((inductionStandardizationEquiv hQ b hb0 he N).map_add s t).symm


/-- **`Δ_ξ N ≅ N ⊗_B S^L_α` as `T^λ`-modules** (Webster, arXiv:1309.3796v3, proof of
Corollary 5.27): induction along the corner of the stratum, viewed as a `T^λ`-module, is the
standardization of `N` viewed as a right `B`-module through `E_ξ ≅ Bᵐᵒᵖ`. -/
def inductionStandardizationLinearEquiv :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (stratumIdeal
        (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))) loadingCount (blockRoot b)))).obj
        (ModuleCat.of (StratumRing (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))) loadingCount
          (blockRoot b)) (Ind N (stratumCornerIncl
            (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he))) ≃ₗ[
        TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1))]
      LeftStandardization Q Λ b rfl (rootNonViolated_of_zero b hb0)
        (ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N) :=
  { inductionStandardizationEquiv hQ b hb0 he N with
    map_smul' := fun a t => inductionStandardizationEquiv_smul hQ b hb0 he N a t }



variable {C : QuantumGroup.CartanDatum I} (hR : IsRouquierQ C Q)

/-- **The standardization functors of `websterFGStandardStratification` at the stratum of a
block** (Webster, arXiv:1309.3796v3, proof of Corollary 5.27): `Δ_ξ N ≅ N ⊗_B S^L_α`, for the
stratum `ξ = blockRoot b` of a block `b` with `b_0 = 0`. -/
def websterFGStandardizationIso
    (hm : blockRoot b ∈ Set.range (loadingCount (ℓ := ℓ) (ν := blockPrefix b (ℓ + 1))))
    (N : FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b)
      (orthogonalIdempotents_loadingIdem Q Λ))) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
    haveI := fun ξ => isSerreClass_fgLabelling_le (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ)
      (finite_simpleLabel_tensorProduct (ν := blockPrefix b (ℓ + 1)) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) ξ
    haveI := fun ξ => isSerreClass_fgLabelling_ltIn (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ)
      (finite_simpleLabel_tensorProduct (ν := blockPrefix b (ℓ + 1)) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) ξ
    ((((websterFGStandardStratification (ν := blockPrefix b (ℓ + 1)) Q Λ hR hQ).Δ
      ⟨blockRoot b, hm⟩).obj N).obj.obj : ModuleCat _) ≅
      ModuleCat.of (TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1)))
        (LeftStandardization Q Λ b rfl (rootNonViolated_of_zero b hb0)
          (ModuleVia (stratumCornerBlockEquiv hQ b hb0 (orthogonalIdempotents_loadingIdem Q Λ))
            N.obj)) :=
  (inductionStandardizationLinearEquiv hQ b hb0 (orthogonalIdempotents_loadingIdem Q Λ)
    N.obj).toModuleIso


/-- **The standardization functors of `websterTupleStratification` at the root tuple of a
block** (Webster, arXiv:1309.3796v3, proof of Corollary 5.27): for a label `F` of the fibre of
`α` whose black counts are those of the block `b`, `Δ_α X ≅ X_F ⊗_B S^L_α`. -/
theorem nonempty_websterTupleStandardizationIso (α : RootTuple I ℓ)
    (F : haveI := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      relabelFibre (websterFGLabelling (ν := blockPrefix b (ℓ + 1)) Q Λ hR) websterTupleMap α)
    (hP : F.1.1 = blockRoot b)
    (X : haveI := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      haveI := isSerreClass_websterTupleLabelling_le (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      haveI := isSerreClass_websterTupleLabelling_ltIn (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      (websterTupleStratification (ν := blockPrefix b (ℓ + 1)) Q Λ hR hQ).Sub α) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_le (ν := blockPrefix b (ℓ + 1)) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn (ν := blockPrefix b (ℓ + 1)) Q Λ hR
    Nonempty (((((websterTupleStratification (ν := blockPrefix b (ℓ + 1)) Q Λ hR hQ).Δ
      α).obj X).obj.obj : ModuleCat _) ≅
      ModuleCat.of (TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1)))
        (LeftStandardization Q Λ b rfl (rootNonViolated_of_zero b hb0)
          (ModuleVia (stratumCornerBlockEquiv hQ b hb0 (orthogonalIdempotents_loadingIdem Q Λ))
            ((equivalenceOfIndexEq (fun P => FGModuleCat (StratumCorner
              (loadingCount (ν := blockPrefix b (ℓ + 1))) P
                (orthogonalIdempotents_loadingIdem Q Λ))) hP).functor.obj (X F)).obj))) := by
  obtain ⟨⟨P, hPm⟩, hF⟩ := F
  change P = blockRoot b at hP
  subst hP
  have := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
  have := isSerreClass_websterTupleLabelling_le (ν := blockPrefix b (ℓ + 1)) Q Λ hR
  have := isSerreClass_websterTupleLabelling_ltIn (ν := blockPrefix b (ℓ + 1)) Q Λ hR
  have := fun ξ => isSerreClass_fgLabelling_le (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct (ν := blockPrefix b (ℓ + 1)) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ) ξ
  have := fun ξ => isSerreClass_fgLabelling_ltIn (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ)
    (finite_simpleLabel_tensorProduct (ν := blockPrefix b (ℓ + 1)) Q Λ hR)
    (orthogonalIdempotents_loadingIdem Q Λ) ξ
  have := subsingleton_relabelFibre
    (websterFGLabelling (ν := blockPrefix b (ℓ + 1)) Q Λ hR) websterTupleMap
    (websterTupleMap_le_iff Q Λ hR) α
  have e := (relabelStandardizationIso (websterFGStandardStratification
    (ν := blockPrefix b (ℓ + 1)) Q Λ hR hQ) websterTupleMap (websterTupleMap_le_iff Q Λ hR)
    RootTuple.finite_gt RootTuple.finite_lt ⟨⟨_, hPm⟩, hF⟩).app X
  refine ⟨(((websterTupleLabelling (ν := blockPrefix b (ℓ + 1)) Q Λ hR).le α).ι ⋙
    ObjectProperty.ι _).mapIso e ≪≫ ?_⟩
  exact websterFGStandardizationIso hQ b hb0 hR hPm _

end Categorification.TensorProductCategorification
