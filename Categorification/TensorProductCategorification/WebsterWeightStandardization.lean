/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterTupleStandardization
import Categorification.TensorProductCategorification.WebsterStandardizationE

/-!
# Standardizations of the weight spaces of Webster's action through the `g^{⊕ℓ}`-action

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Corollary 5.27 (with Definition 5.4). For a weight `x` with block `β`, the black strands of the
blocks of a root tuple `α`, the standardization in the weight space `x` of the object of the
stratum of `α` corresponding to an object `Z` of the weight space of `α` of the
`g^{⊕ℓ}`-action has block at `β` the flip of `N ⊗_B S^L_α`, with `N` the module over the
corner of the stratum of the blocks of `α` corresponding to `Z`
(`nonempty_websterWeightStandardizationBlockIso`). It is stated for any stratified labelling
equal to the one of `websterWeightStratification` at `β`, as the equivalences of
`websterTPCData` are built along such an equality.

This is an input for the clause TPC3 of Losev–Webster, arXiv:1303.1336v3, §3.2, for
`websterTPCData`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Stendhal StendhalAlgebra KLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction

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
    RD.pair (RD.iY i) (Λw j)) {Λ₀ : X}

/-- **The block of a standardization of a weight space through the `g^{⊕ℓ}`-action** (Webster,
arXiv:1309.3796v3, proof of Corollary 5.27): for a stratified labelling `S` of the weight space
`x` equal to that of `websterWeightStratification` at the block `β`, the black strands of the
blocks of `α`, the block at `β = δ` of the standardization of the object of the stratum of `α`
corresponding to `Z` (along `S` and `websterTupleStratumEquivalenceOfEq`) is the flip of
`N ⊗_B S^L_α`, `N` the module over the corner corresponding to `Z`. -/
theorem nonempty_websterWeightStandardizationBlockIso {x : X}
    (S : haveI := fun β : WeightBlocks RD Λ₀ x =>
        isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
      StratifiedLabelling.{0, 0, 1, 0, 1} (blackModFinite Q Λ RD Λ₀ x).FullSubcategory
        (RootTuple I ℓ))
    (β : WeightBlocks RD Λ₀ x)
    (p : haveI := fun β : WeightBlocks RD Λ₀ x =>
        isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
      S = { labelling := websterWeightLabelling Q Λ hR RD Λ₀ β
            isSerreClass_le := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ β
            isSerreClass_ltIn := isSerreClass_websterWeightLabelling_ltIn Q Λ hR RD Λ₀ β
            stratification := websterWeightSpaceStratification Q Λ hR RD Λ₀ hQ β })
    (α : RootTuple I ℓ) (hν : β.1 = blockPrefix (rootTupleBlocks α) (ℓ + 1))
    (δ : WeightBlocks RD Λ₀ x) (hδ : β = δ)
    (hb : blockPrefix (rootTupleBlocks α) (ℓ + 1) = δ.1)
    (hα : RootNonViolated (ν := δ.1) (blockRoot (rootTupleBlocks α)))
    (Z : (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) α)) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    Nonempty (((S.stratification.Δ α).obj (((StratifiedLabelling.subEquivOfEq p α).trans
        (websterTupleStratumEquivalenceOfEq Λ hR hQ Λw hlead hdeg hΛ α hν)).inverse.obj
          Z)).obj.obj δ ≅
      flipModule Q Λ δ.1 (ModuleCat.of _ (LeftStandardization Q Λ (rootTupleBlocks α) hb hα
        (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks α) rfl
          (orthogonalIdempotents_loadingIdem Q Λ))
          ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z).obj)))) := by
  subst hδ
  subst p
  obtain ⟨e⟩ := nonempty_websterTupleStandardizationIsoOfEq Λ hR hQ Λw hlead hdeg hΛ α hν hα Z
  exact ⟨websterWeightSpaceStandardizationBlockIso RD Λ₀ hR hQ β α _ ≪≫
    (ModuleCat.restrictScalars (tensorFlipRingEquiv (Q := Q) (Λ := Λ) β.1).symm.toRingHom).mapIso
      e⟩

end Categorification.TensorProductCategorification
