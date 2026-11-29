/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterTupleStandardization
import Categorification.TensorProductCategorification.StratumBlackInduction

/-!
# Adding a simple root to a root tuple on the strata

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 5.5 and Corollary 5.27; Losev–Webster, arXiv:1303.1336v3, §3.2, TPC3. For a root
tuple `α`, the blocks of `bump α κ i` are those of `α` with one more strand `i` right of the red
strand `κ` (`leftBlock_rootTupleBlocks_bump`, `rightBlock_rootTupleBlocks_bump_of_ne`,
`rightBlock_rootTupleBlocks_bump_self`, `blockPrefix_rootTupleBlocks_bump`), and under the
equivalences `rootTupleCornerEquivalence` of the corners of the strata with the weight spaces
of the `g^{⊕ℓ}`-action, `F_{(κ,i)}` is Webster's `ₖFᵢ` (`nonempty_rootTupleCornerEquivalence_E`).

* `nonempty_E_equivalenceOfIndexEq`: `F_a` commutes with the identifications of weight spaces
  at equal weights.
* `moduleViaRestrictLinearEquiv`: a module restricted along a ring isomorphism and viewed back
  through it is the module.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Stendhal StendhalAlgebra KLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction

universe w v u u₁

/-- **`F_a` commutes with the identifications of weight spaces at equal weights.** -/
theorem nonempty_E_equivalenceOfIndexEq {J : Type*} {Cd : CartanDatum J} {X Y : Type u₁}
    [AddCommGroup X] [AddCommGroup Y] {k : Type w} [Field k] {RD : WeightDatum Cd X Y}
    {Q : J → J → MvPolynomial (Fin 2) k} (A : CategoricalAction.{w, v, u} k RD Q) (a : J)
    {μ μ' ν ν' : X} (p : μ = ν) (p' : μ' = ν') (h : μ + RD.iX a = μ') (h' : ν + RD.iX a = ν')
    (Z : A.fam.obj μ) :
    Nonempty ((A.fam.E a h').obj.obj
        ((equivalenceOfIndexEq (fun μ => A.fam.obj μ) p).functor.obj Z) ≅
      (equivalenceOfIndexEq (fun μ => A.fam.obj μ) p').functor.obj ((A.fam.E a h).obj.obj Z)) := by
  subst p p'
  exact ⟨Iso.refl _⟩

/-- **A module restricted along a ring isomorphism `σ` and viewed through `σ` is the
module.** -/
def moduleViaRestrictLinearEquiv {E B' : Type} [Ring E] [Ring B'] (σ : E ≃+* B')
    (M : Type) [AddCommGroup M] [Module B' M] :
    ModuleVia σ ((ModuleCat.restrictScalars σ.toRingHom).obj (ModuleCat.of B' M)) ≃ₗ[B'] M where
  toFun n := n
  invFun n := n
  map_add' _ _ := rfl
  map_smul' b n := by
    change σ.toRingHom (σ.symm b) • (show M from n) = b • (show M from n)
    rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  left_inv _ := rfl
  right_inv _ := rfl

section Blocks

variable {I : Type} {ℓ : ℕ} (α : RootTuple I ℓ) (κ : Fin ℓ) (i : I)

/-- The blocks of `bump α κ i` have no black strand left of `λ_1`, as those of `α`. -/
theorem leftBlock_rootTupleBlocks_bump :
    leftBlock (rootTupleBlocks α) = leftBlock (rootTupleBlocks (RootTuple.bump α κ i)) := rfl

/-- The blocks of `bump α κ i` right of the red strands other than `κ` are those of `α`. -/
theorem rightBlock_rootTupleBlocks_bump_of_ne (r : Fin ℓ) (hr : r ≠ κ) :
    rightBlock (rootTupleBlocks α) r = rightBlock (rootTupleBlocks (RootTuple.bump α κ i)) r := by
  rw [rightBlock_rootTupleBlocks, rightBlock_rootTupleBlocks, RootTuple.bump,
    Function.update_of_ne hr]

/-- The block of `bump α κ i` right of the red strand `κ` has one more strand `i`. -/
theorem rightBlock_rootTupleBlocks_bump_self :
    {i} + rightBlock (rootTupleBlocks α) κ =
      rightBlock (rootTupleBlocks (RootTuple.bump α κ i)) κ := by
  rw [rightBlock_rootTupleBlocks, rightBlock_rootTupleBlocks, RootTuple.bump,
    Function.update_self, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
    add_comm]

/-- The blocks of `bump α κ i` have one more black strand `i`. -/
theorem blockPrefix_rootTupleBlocks_bump :
    blockPrefix (rootTupleBlocks (RootTuple.bump α κ i)) (ℓ + 1) =
      ({i} : Multiset I) + blockPrefix (rootTupleBlocks α) (ℓ + 1) := by
  classical
  rw [blockPrefix_rootTupleBlocks, blockPrefix_rootTupleBlocks]
  have h : ∀ β : RootTuple I ℓ, ∑ r, Finsupp.toMultiset (β r) =
      Finsupp.toMultiset (∑ r, β r) := fun β => (map_sum Finsupp.toMultiset _ _).symm
  rw [h, h, RootTuple.bump, Finset.sum_update_of_mem (Finset.mem_univ κ),
    Finsupp.toMultiset_add, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
    Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ α (Finset.mem_univ κ),
    Finsupp.toMultiset_add,
    add_comm (Finsupp.toMultiset (α κ)) {i}, add_assoc]

end Blocks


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

/-- **`F_{(κ,i)}` on the corners of the strata is Webster's `ₖFᵢ`** (Webster,
arXiv:1309.3796v3, Proposition 5.5 and Corollary 5.27): under `rootTupleCornerEquivalence`,
`F_{(κ,i)}` of the weight space of `α` of the `g^{⊕ℓ}`-action corresponds to
`stratumBlockBlackInd` from the corner of the stratum of the blocks of `α` to that of
`bump α κ i` (`stratumPowerE_blockBlackInd`). -/
theorem nonempty_rootTupleCornerEquivalence_E (α : RootTuple I ℓ) (κ : Fin ℓ) (i : I)
    (hw : RootTuple.weight RD (-Λw) α + (RD.power ℓ).iX (κ, i) =
      RootTuple.weight RD (-Λw) (RootTuple.bump α κ i))
    (Z : (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) α)) :
    Nonempty ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ
        (RootTuple.bump α κ i)).inverse.obj
        (((powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _)
          Λw hΛ).fam.E (κ, i) hw).obj.obj Z) ≅
      stratumBlockBlackInd hQ i κ (leftBlock_rootTupleBlocks_bump α κ i)
        (rightBlock_rootTupleBlocks_bump_of_ne α κ i) (rightBlock_rootTupleBlocks_bump_self α κ i)
        rfl rfl (orthogonalIdempotents_loadingIdem Q Λ) (orthogonalIdempotents_loadingIdem Q Λ)
        ((rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α).inverse.obj Z)) := by
  let A := powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _)
    Λw hΛ
  let W := rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ α
  let W' := rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ (RootTuple.bump α κ i)
  let N := W.inverse.obj Z
  have h0w : blockWeight (RD.power ℓ) Λw (assemble (rightBlock (rootTupleBlocks α))) +
      (RD.power ℓ).iX (κ, i) = blockWeight (RD.power ℓ) Λw
        (assemble (rightBlock (rootTupleBlocks (RootTuple.bump α κ i)))) := by
    rw [blockWeight_power_rootTupleBlocks, blockWeight_power_rootTupleBlocks]
    exact hw
  obtain ⟨e₂⟩ := nonempty_E_equivalenceOfIndexEq A (κ, i)
    (blockWeight_power_rootTupleBlocks RD Λw α)
    (blockWeight_power_rootTupleBlocks RD Λw (RootTuple.bump α κ i)) h0w hw
    ((stratumPowerFiniteActionEquivalence RD Λw hQ hR hlead hdeg hΛ (rootTupleBlocks α) rfl
      (orthogonalIdempotents_loadingIdem Q Λ)).functor.obj N)
  let e₃ := stratumPowerE_blockBlackInd hQ i κ (leftBlock_rootTupleBlocks_bump α κ i)
    (rightBlock_rootTupleBlocks_bump_of_ne α κ i) (rightBlock_rootTupleBlocks_bump_self α κ i)
    rfl rfl RD Λw hR hlead hdeg hΛ (orthogonalIdempotents_loadingIdem Q Λ)
    (orthogonalIdempotents_loadingIdem Q Λ) h0w N
  let e : (A.fam.E (κ, i) hw).obj.obj Z ≅ W'.functor.obj
      (stratumBlockBlackInd hQ i κ (leftBlock_rootTupleBlocks_bump α κ i)
        (rightBlock_rootTupleBlocks_bump_of_ne α κ i) (rightBlock_rootTupleBlocks_bump_self α κ i)
        rfl rfl (orthogonalIdempotents_loadingIdem Q Λ) (orthogonalIdempotents_loadingIdem Q Λ)
        N) :=
    (A.fam.E (κ, i) hw).obj.mapIso (W.counitIso.app Z).symm ≪≫ e₂ ≪≫
      (equivalenceOfIndexEq (fun μ => A.fam.obj μ)
        (blockWeight_power_rootTupleBlocks RD Λw (RootTuple.bump α κ i))).functor.mapIso e₃
  exact ⟨W'.inverse.mapIso e ≪≫ (W'.unitIso.app _).symm⟩

end Webster

end Categorification.TensorProductCategorification
