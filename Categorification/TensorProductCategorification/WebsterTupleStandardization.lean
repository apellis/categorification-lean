/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStandardizationBlock

/-!
# Standardizations of Webster's root tuple stratification

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Corollary 5.27 (with Definition 5.4). Under the equivalence `websterTupleStratumEquivalenceOfEq`
of the stratum of a root tuple `α` with the weight space of the `g^{⊕ℓ}`-action, the
standardization of the object corresponding to `Z` is `N ⊗_B S^L_α`, with `N` the module over the
corner of the stratum of the blocks of `α` corresponding to `Z`
(`nonempty_websterTupleStandardizationIsoOfEq`).

* `moduleViaCongr`: `ModuleVia` applied to an isomorphism of modules.
* `rootTupleCornerEquivalence`: finitely generated modules over the corner of the stratum of the
  blocks of `α` as the weight space of `α` of the `g^{⊕ℓ}`-action.

This is an input for the clause TPC3 of Losev–Webster, arXiv:1303.1336v3, §3.2, for
`websterTPCData`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits Stendhal StendhalAlgebra KLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction

/-- `ModuleVia σ` applied to an isomorphism of modules. -/
def moduleViaCongr {E B' : Type*} [Ring E] [Ring B'] (σ : E ≃+* B') {N N' : Type*}
    [AddCommGroup N] [Module E N] [AddCommGroup N'] [Module E N'] (e : N ≃ₗ[E] N') :
    ModuleVia σ N ≃ₗ[B'] ModuleVia σ N' :=
  LinearEquiv.ofLinearMap (ModuleVia.map σ e.toLinearMap) (ModuleVia.map σ e.symm.toLinearMap)
    (LinearMap.ext fun n => e.apply_symm_apply n) (LinearMap.ext fun n => e.symm_apply_apply n)

/-- An isomorphism of finitely generated modules as a linear isomorphism. -/
def fgIsoLinearEquiv {A : Type} [Ring A] {M N : FGModuleCat A} (e : M ≅ N) :
    M.obj ≃ₗ[A] N.obj :=
  ((ObjectProperty.ι _).mapIso e).toLinearEquiv

section Generic

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} (hQ : KLRSymm Q)
  {C : CartanDatum I} (hR : IsRouquierQ C Q)

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-- The left standardization `M ⊗_B S^L_α` applied to an isomorphism of right `B`-modules. -/
def leftStandardizationCongr {b : Fin (ℓ + 1) → Multiset I} {ν : Multiset I}
    (hb : blockPrefix b (ℓ + 1) = ν) (hα : RootNonViolated (ν := ν) (blockRoot b))
    {M M' : Type} [AddCommGroup M] [Module k M] [Module (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    [IsScalarTower k (BlockAlgebra k Q Λ b)ᵐᵒᵖ M] [AddCommGroup M'] [Module k M']
    [Module (BlockAlgebra k Q Λ b)ᵐᵒᵖ M'] [IsScalarTower k (BlockAlgebra k Q Λ b)ᵐᵒᵖ M']
    (e : M ≃ₗ[(BlockAlgebra k Q Λ b)ᵐᵒᵖ] M') :
    ModuleCat.of (TensorProductAlgebra k Q Λ ν) (LeftStandardization Q Λ b hb hα M) ≅
      ModuleCat.of (TensorProductAlgebra k Q Λ ν) (LeftStandardization Q Λ b hb hα M') :=
  (BalancedTensor.congrRight e).toModuleIso

/-- `nonempty_websterTupleStandardizationIso` for any module isomorphic to the module of the
fibre. -/
theorem nonempty_websterTupleStandardizationIso_of_iso (b : Fin (ℓ + 1) → Multiset I)
    (hb0 : b 0 = 0) (α : RootTuple I ℓ)
    (F : haveI := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      relabelFibre (websterFGLabelling (ν := blockPrefix b (ℓ + 1)) Q Λ hR) websterTupleMap α)
    (hP : F.1.1 = blockRoot b)
    (X : haveI := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      haveI := isSerreClass_websterTupleLabelling_le (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      haveI := isSerreClass_websterTupleLabelling_ltIn (ν := blockPrefix b (ℓ + 1)) Q Λ hR
      (websterTupleStratification (ν := blockPrefix b (ℓ + 1)) Q Λ hR hQ).Sub α)
    (N : FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b)
      (orthogonalIdempotents_loadingIdem Q Λ)))
    (e : (equivalenceOfIndexEq (fun P => FGModuleCat (StratumCorner
      (loadingCount (ν := blockPrefix b (ℓ + 1))) P
        (orthogonalIdempotents_loadingIdem Q Λ))) hP).functor.obj (X F) ≅ N) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix b (ℓ + 1)) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_le (ν := blockPrefix b (ℓ + 1)) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn (ν := blockPrefix b (ℓ + 1)) Q Λ hR
    Nonempty (((((websterTupleStratification (ν := blockPrefix b (ℓ + 1)) Q Λ hR hQ).Δ
      α).obj X).obj.obj : ModuleCat _) ≅
      ModuleCat.of (TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1)))
        (LeftStandardization Q Λ b rfl (rootNonViolated_of_zero b hb0)
          (ModuleVia (stratumCornerBlockEquiv hQ b hb0 (orthogonalIdempotents_loadingIdem Q Λ))
            N.obj))) := by
  obtain ⟨e₁⟩ := nonempty_websterTupleStandardizationIso hQ b hb0 hR α F hP X
  exact ⟨e₁ ≪≫ leftStandardizationCongr _ _ (moduleViaCongr _ (fgIsoLinearEquiv e))⟩

end Generic

section Webster

open scoped Classical

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u₁

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q)
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
    RD.pair (RD.iY i) (Λw j))

/-- **The corner of the stratum of the blocks of `α` and the weight space of `α`** (Webster,
arXiv:1309.3796v3, Corollary 5.27): `stratumPowerFiniteActionEquivalence` for the blocks
`rootTupleBlocks α`, at the weight `RootTuple.weight RD (-Λw) α`. -/
abbrev rootTupleCornerEquivalence (α : RootTuple I ℓ) :
    FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)))
      (blockRoot (rootTupleBlocks α)) (orthogonalIdempotents_loadingIdem Q Λ)) ≌
      (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) α) :=
  (stratumPowerFiniteActionEquivalence RD Λw hQ hR hlead hdeg hΛ (rootTupleBlocks α) rfl
      (orthogonalIdempotents_loadingIdem Q Λ)).trans
    (equivalenceOfIndexEq (fun μ => (powerCyclotomicFiniteAction.{0} hQ hlead hdeg
      (fun _ _ => Polynomial.monic_X_pow _) Λw hΛ).fam.obj μ)
      (blockWeight_power_rootTupleBlocks RD Λw α))

omit [Fact (LinearIndependent ℤ RD.iX)] in
/-- A left standardization of a module with one element has one element. -/
theorem subsingleton_leftStandardization {b : Fin (ℓ + 1) → Multiset I} {ν : Multiset I}
    (hb : blockPrefix b (ℓ + 1) = ν) (hα : RootNonViolated (ν := ν) (blockRoot b))
    (M : Type) [AddCommGroup M] [Module k M] [Module (BlockAlgebra k Q Λ b)ᵐᵒᵖ M]
    [Subsingleton M] : Subsingleton (LeftStandardization Q Λ b hb hα M) := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨u, rfl⟩ := BalancedTensor.mk_surjective u
  obtain ⟨v, rfl⟩ := BalancedTensor.mk_surjective v
  exact congrArg _ (Subsingleton.elim u v)

/-- **The standardizations of `websterTupleStratification` through the weight spaces of the
`g^{⊕ℓ}`-action** (Webster, arXiv:1309.3796v3, proof of Corollary 5.27): for `ν` the black strands
of the blocks of `α` and an object `Z` of the weight space of `α`, the standardization of the
object of the stratum of `α` corresponding to `Z` is `N ⊗_B S^L_α`, with `N` the module over the
corner of the stratum of the blocks of `α` corresponding to `Z`. When `α` labels no simple
module both are zero. -/
theorem nonempty_websterTupleStandardizationIsoOfEq (α : RootTuple I ℓ) {ν : Multiset I}
    (hν : ν = blockPrefix (rootTupleBlocks α) (ℓ + 1))
    (hα : RootNonViolated (ν := ν) (blockRoot (rootTupleBlocks α)))
    (Z : (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) α)) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_le (ν := ν) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn (ν := ν) Q Λ hR
    Nonempty (((((websterTupleStratification (ν := ν) Q Λ hR hQ).Δ α).obj
      ((websterTupleStratumEquivalenceOfEq Λ hR hQ Λw hlead hdeg hΛ α hν).inverse.obj Z)).obj.obj :
        ModuleCat _) ≅
      ModuleCat.of (TensorProductAlgebra k Q Λ ν) (LeftStandardization Q Λ (rootTupleBlocks α)
        hν.symm hα (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks α) rfl
          (orthogonalIdempotents_loadingIdem Q Λ))
          ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z).obj))) := by
  subst hν
  have := isNoetherianRing_tensorProductAlgebra (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1))
    Q Λ hR
  have := isSerreClass_websterTupleLabelling_le
    (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR
  have := isSerreClass_websterTupleLabelling_ltIn
    (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR
  by_cases hne : Nonempty (relabelFibre
      (websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
      websterTupleMap α)
  · have := subsingleton_relabelFibre
      (websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
      websterTupleMap (websterTupleMap_le_iff Q Λ hR) α
    have hP : hne.some.1.1 = blockRoot (rootTupleBlocks α) :=
      eq_blockRoot_of_countTuple_eq (isCountLabel_of_mem_range hne.some.1)
        (fun r hr i => by
          obtain ⟨l, hl⟩ := hne.some.2.2
          rw [← hl]
          exact websterFGLabelling_rho_eq_zero Q Λ hR l r hr i)
        hne.some.2.1
    let 𝒞 := fun ξ : relabelFibre
        (websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
        websterTupleMap α =>
      FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)))
        ξ.1.1 (orthogonalIdempotents_loadingIdem Q Λ))
    let P := equivalenceOfIndexEq (fun P =>
      FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)))
        P (orthogonalIdempotents_loadingIdem Q Λ))) hP
    let N := (rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z
    let X := (websterTupleStratumEquivalenceOfEq Λ hR hQ Λw hlead hdeg hΛ α rfl).inverse.obj Z
    exact nonempty_websterTupleStandardizationIso_of_iso hQ hR (rootTupleBlocks α) rfl α
      hne.some hP X N (by
        simp only [X]
        unfold websterTupleStratumEquivalenceOfEq websterTupleStratumEquivalence
        dsimp only
        split
        · exact P.functor.mapIso ((piSubsingletonEquivalence hne.some 𝒞).counitIso.app _) ≪≫
            P.counitIso.app N
        · exact absurd hne ‹_›)
  · have : IsEmpty (relabelFibre
        (websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
        websterTupleMap α) := not_nonempty_iff.1 hne
    have hlab : ∀ l, ((websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1))
        Q Λ hR).ρ l).1 ≠ blockRoot (rootTupleBlocks α) := fun l hl =>
      hne ⟨⟨_, by
        change countTuple _ _ = α
        rw [hl]
        exact countTuple_blockRoot_rootTupleBlocks α, l, rfl⟩⟩
    have hN := isZero_stratumCorner_rootTupleBlocks Λ hR hQ α hlab
      ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z)
    have : Subsingleton ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj
        Z).obj := ModuleCat.subsingleton_of_isZero ((isZero_fullSubcategory_iff _).1 hN)
    have : Subsingleton (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks α) rfl
        (orthogonalIdempotents_loadingIdem Q Λ))
        ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z).obj) :=
      inferInstanceAs (Subsingleton
        ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z).obj)
    have := subsingleton_leftStandardization Λ (Q := Q) (b := rootTupleBlocks α) rfl hα
      (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks α) rfl
        (orthogonalIdempotents_loadingIdem Q Λ))
        ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z).obj)
    let S := websterTupleStratification (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR hQ
    let X₀ := (websterTupleStratumEquivalenceOfEq Λ hR hQ Λw hlead hdeg hΛ α rfl).inverse.obj Z
    have hX₀ : IsZero X₀ := isZero_pi_of_isEmpty X₀
    have := (S.adj α).leftAdjoint_preservesColimits
    have hI : IsInitial ((S.Δ α).obj X₀) := IsInitial.isInitialObj _ _ hX₀.isInitial
    have hΔ : IsZero ((S.Δ α).obj X₀) := (IsZero.iff_id_eq_zero _).2 (hI.hom_ext _ _)
    exact ⟨((isZero_fullSubcategory_iff _).1 ((isZero_fullSubcategory_iff _).1 hΔ)).iso
      (ModuleCat.isZero_of_subsingleton _)⟩

end Webster

end Categorification.TensorProductCategorification
