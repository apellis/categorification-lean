/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratumBump
import Categorification.TensorProductCategorification.StratumBlackRestriction

/-!
# Removing a simple root from a root tuple on the strata

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 5.5 and Corollary 5.27; Losev–Webster, arXiv:1303.1336v3, §3.2, TPC3. Under the
equivalences `rootTupleCornerEquivalence` of the corners of the strata with the weight spaces
of the `g^{⊕ℓ}`-action, `E_{(κ,i)}` from the weight space of `ξ = bump α κ i` to that of `α` is
Webster's `ₖEᵢ` (`nonempty_rootTupleCornerEquivalence_F`).

* `nonempty_F_equivalenceOfIndexEq`: `E_a` commutes with the identifications of weight spaces
  at equal weights.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Stendhal StendhalAlgebra KLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction

universe w v u u₁

/-- **`E_a` commutes with the identifications of weight spaces at equal weights.** -/
theorem nonempty_F_equivalenceOfIndexEq {J : Type*} {Cd : CartanDatum J} {X Y : Type u₁}
    [AddCommGroup X] [AddCommGroup Y] {k : Type w} [Field k] {RD : WeightDatum Cd X Y}
    {Q : J → J → MvPolynomial (Fin 2) k} (A : CategoricalAction.{w, v, u} k RD Q) (a : J)
    {μ μ' ν ν' : X} (p : μ = ν) (p' : μ' = ν') (h : μ + RD.iX a = μ') (h' : ν + RD.iX a = ν')
    (Z : A.fam.obj μ') :
    Nonempty ((A.fam.F a h').obj.obj
        ((equivalenceOfIndexEq (fun μ => A.fam.obj μ) p').functor.obj Z) ≅
      (equivalenceOfIndexEq (fun μ => A.fam.obj μ) p).functor.obj ((A.fam.F a h).obj.obj Z)) := by
  subst p p'
  exact ⟨Iso.refl _⟩

section Webster

open scoped Classical

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q)
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
    RD.pair (RD.iY i) (Λw j))

/-- **`E_{(κ,i)}` on the corners of the strata is Webster's `ₖEᵢ`** (Webster,
arXiv:1309.3796v3, Proposition 5.5 and Corollary 5.27): for `ξ = bump α κ i`, under
`rootTupleCornerEquivalence`, `E_{(κ,i)}` from the weight space of `ξ` of the `g^{⊕ℓ}`-action to
that of `α` corresponds to `stratumBlockBlackRes` from the corner of the stratum of the blocks of
`ξ` to that of `α` (`stratumPowerF_blockBlackRes`). -/
theorem nonempty_rootTupleCornerEquivalence_F (α ξ : RootTuple I ℓ) (κ : Fin ℓ) (i : I)
    (hξ : RootTuple.bump α κ i = ξ)
    (h0 : leftBlock (rootTupleBlocks α) = leftBlock (rootTupleBlocks ξ))
    (hr : ∀ r, r ≠ κ → rightBlock (rootTupleBlocks α) r = rightBlock (rootTupleBlocks ξ) r)
    (hκ : {i} + rightBlock (rootTupleBlocks α) κ = rightBlock (rootTupleBlocks ξ) κ)
    (hw : RootTuple.weight RD (-Λw) α + (RD.power ℓ).iX (κ, i) = RootTuple.weight RD (-Λw) ξ)
    (Z : (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) ξ)) :
    Nonempty ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj
        (((powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _)
          Λw hΛ).fam.F (κ, i) hw).obj.obj Z) ≅
      stratumBlockBlackRes hQ i κ h0 hr hκ rfl rfl hR (orthogonalIdempotents_loadingIdem Q Λ)
        (orthogonalIdempotents_loadingIdem Q Λ)
        ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ ξ).inverse.obj Z)) := by
  subst hξ
  let A := powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _)
    Λw hΛ
  let W := rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α
  let W' := rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ (RootTuple.bump α κ i)
  let N := W'.inverse.obj Z
  have h0w : blockWeight (RD.power ℓ) Λw (assemble (rightBlock (rootTupleBlocks α))) +
      (RD.power ℓ).iX (κ, i) = blockWeight (RD.power ℓ) Λw
        (assemble (rightBlock (rootTupleBlocks (RootTuple.bump α κ i)))) := by
    rw [blockWeight_power_rootTupleBlocks, blockWeight_power_rootTupleBlocks]
    exact hw
  obtain ⟨e₂⟩ := nonempty_F_equivalenceOfIndexEq A (κ, i)
    (blockWeight_power_rootTupleBlocks RD Λw α)
    (blockWeight_power_rootTupleBlocks RD Λw (RootTuple.bump α κ i)) h0w hw
    ((stratumPowerFiniteActionEquivalence RD Λw hQ hR hlead hdeg hΛ
      (rootTupleBlocks (RootTuple.bump α κ i)) rfl
      (orthogonalIdempotents_loadingIdem Q Λ)).functor.obj N)
  let e₃ := stratumPowerF_blockBlackRes hQ i κ h0 hr hκ rfl rfl RD Λw hR hlead hdeg hΛ
    (orthogonalIdempotents_loadingIdem Q Λ) (orthogonalIdempotents_loadingIdem Q Λ) h0w N
  let e : (A.fam.F (κ, i) hw).obj.obj Z ≅ W.functor.obj
      (stratumBlockBlackRes hQ i κ h0 hr hκ rfl rfl hR (orthogonalIdempotents_loadingIdem Q Λ)
        (orthogonalIdempotents_loadingIdem Q Λ) N) :=
    (A.fam.F (κ, i) hw).obj.mapIso (W'.counitIso.app Z).symm ≪≫ e₂ ≪≫
      (equivalenceOfIndexEq (fun μ => A.fam.obj μ)
        (blockWeight_power_rootTupleBlocks RD Λw α)).functor.mapIso e₃
  exact ⟨W.inverse.mapIso e ≪≫ (W.unitIso.app _).symm⟩

end Webster

end Categorification.TensorProductCategorification
