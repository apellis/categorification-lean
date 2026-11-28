/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.BlockAlgebraOpposite
import Categorification.TensorProductCategorification.PowerCornerMorita
import Categorification.TensorProductCategorification.PowerWeights
import Categorification.TensorProductCategorification.PowerCategoricalAction
import Categorification.WeightedKLR.RedStrands.PartialStandardizationStagedZero
import Categorification.WeightedKLR.RedStrands.PrependRedBlockInjective

/-!
# Strata of `T^λ` and weight spaces of the cyclotomic action of `g^{⊕ℓ}`

Webster, arXiv:1309.3796v3, Proposition 5.26 and Corollary 5.27. For a block `b` of the
tensor product algebra with no black strands left of the first red strand (`b 0 = 0`), modules
over the corner `E_ξ` of the stratum `ξ = blockRoot b` are equivalent to the weight space of
the cyclotomic categorical action of `g^{⊕ℓ}` (`powerCyclotomicAction`, cyclotomic polynomials
`X^{λ_j(i)}`) at the weight of the block `assemble (rightBlock b)`, when the simple roots are
linearly independent. The equivalence is the composite of

* `stratumCornerModuleEquivalence`: `E_ξ-mod ≌ B-mod` for the block algebra
  `B = R(b_0) ⊗ R^{λ_1}(b_1) ⊗ ⋯ ⊗ R^{λ_ℓ}(b_ℓ)`;
* `blockAlgebraEquivCopyTensor`: removal of the factor `R(b_0) = R(0) = k`;
* `copySortedEquivalence`: `⊗_j R^{λ_j}(b_j)-mod ≌ R^λ(assemble b)-mod` for `g^{⊕ℓ}`;
* `Pi.uniqueEquivalence`: the weight space has exactly one block (`block_eq_of_blockWeight_eq`).

## Main definitions

* `Pi.uniqueEquivalence`: a product of categories over a type with one element.
* `klrZeroEquiv`, `blockAlgebraEquivCopyTensor`.
* `stratumPowerBlockEquivalence`, `stratumPowerWeightSpaceEquivalence`,
  `stratumPowerActionEquivalence`.
-/

namespace CategoryTheory

universe v₁ u₁ w₀

/-- A product of categories indexed by `PUnit` is its only factor. -/
def Pi.punitEquivalence (D : PUnit.{w₀ + 1} → Type u₁) [∀ p, Category.{v₁} (D p)] :
    (∀ p, D p) ≌ D PUnit.unit where
  functor := Pi.eval D PUnit.unit
  inverse := Functor.pi' fun _ => 𝟭 _
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := (Category.comp_id _).trans ((Pi.eval D PUnit.unit).map_id X)

/-- **A product of categories over a type with one element is its only factor.** -/
noncomputable def Pi.uniqueEquivalence {J : Type w₀} [Unique J] (C : J → Type u₁)
    [∀ j, Category.{v₁} (C j)] : (∀ j, C j) ≌ C default :=
  (Pi.equivalenceOfEquiv C (Equiv.ofUnique PUnit.{w₀ + 1} J)).symm.trans
    (Pi.punitEquivalence (fun p => C (Equiv.ofUnique PUnit.{w₀ + 1} J p)))

end CategoryTheory

namespace Categorification.TensorProductCategorification

open QuantumGroup QuantumGroup.UDot KLR KLR.CycKLR KLR.CyclotomicAction CategoryTheory
open Stendhal StendhalAlgebra
open scoped TensorProduct

universe w u₁

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}

/-- The KLR algebra of the empty weight is the ground field (for symmetric `Q`). -/
noncomputable def klrZeroEquiv (hQ : KLRSymm Q) {ν : Multiset I} (h : ν = 0) :
    KLRAlgebra k Q ν ≃ₐ[k] k :=
  haveI := KLR.KLRAlgebra.nontrivial_of_symm hQ ν
  (AlgEquiv.ofBijective (Algebra.ofId k (KLRAlgebra k Q ν))
    ⟨(algebraMap k (KLRAlgebra k Q ν)).injective, fun z =>
      (klr_scalar_of_eq_zero Q h z).imp fun _ hc => hc.symm⟩).symm

/-- **Removal of the factor `R(b_0)`**: when `b 0 = 0`, the block algebra
`R(b_0) ⊗ ⨂_r R^{λ_r}(b_{r+1})` is the tensor product `⨂_r R^{λ_r}(b_{r+1})` of the cyclotomic
KLR algebras of the copies. -/
noncomputable def blockAlgebraEquivCopyTensor (hQ : KLRSymm Q) (b : Fin (ℓ + 1) → Multiset I)
    (hb0 : b 0 = 0) :
    BlockAlgebra k Q Λ b ≃ₐ[k] CopyTensor Q (fun r i => Λ r i) (rightBlock b) :=
  let e : KLRAlgebra k Q (leftBlock b) ≃ₐ[k] k := klrZeroEquiv hQ hb0
  let T := ⨂[k] r : Fin ℓ, CycKLR k Q (redCyc Λ r) (rightBlock b r)
  ((Algebra.TensorProduct.congr e (AlgEquiv.refl : T ≃ₐ[k] T)).trans
    (Algebra.TensorProduct.lid k T) :)

variable {C : CartanDatum I}

/-- **Webster, arXiv:1309.3796v3, Proposition 5.26 and Corollary 5.27 (one stratum).** For a
block `b` with `b 0 = 0`, modules over the corner `E_ξ` of the stratum `ξ = blockRoot b` are
equivalent to modules over the cyclotomic KLR algebra `R^λ(assemble b)` of `g^{⊕ℓ}`, with
cyclotomic polynomials `X^{λ_j(i)}` on the colours `(j, i)`: the composite of
`stratumCornerModuleEquivalence`, the removal of `R(b_0) = k` (`blockAlgebraEquivCopyTensor`) and
`copySortedEquivalence`. -/
noncomputable def stratumPowerBlockEquivalence (hQ : KLRSymm Q) (hP : IsRouquierQ C Q)
    (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
    (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1)))) :
    ModuleCat.{w} (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) ≌
      ModuleCat.{w} (CycKLR k (powerQ Q ℓ)
        (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (assemble (rightBlock b))) :=
  (stratumCornerModuleEquivalence hQ b hb0 he).trans
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (blockAlgebraEquivCopyTensor (Λ := Λ) hQ b hb0).toRingEquiv).symm.trans
      (copySortedEquivalence.{0, w} hP (fun r i => Λ r i) (rightBlock b)))

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)

/-- With linearly independent simple roots, the weight space of `g^{⊕ℓ}` at the weight of the
block `β` has `β` as its only block. -/
noncomputable instance uniqueWeightBlocks (β : Multiset (Fin ℓ × I)) :
    Unique (WeightBlocks (RD.power ℓ) Λw (blockWeight (RD.power ℓ) Λw β)) :=
  uniqueOfSubsingleton ⟨β, rfl⟩

/-- **Webster, arXiv:1309.3796v3, Corollary 5.27 (one stratum, weight-space form).** With
linearly independent simple roots, for a block `b` with `b 0 = 0`, modules over the corner `E_ξ`
of the stratum `ξ = blockRoot b` are equivalent to the weight space, at the weight of the block
`assemble (rightBlock b)`, of the cyclotomic categorical action of `g^{⊕ℓ}` with cyclotomic
polynomials `X^{λ_j(i)}` and highest weights `Λw` (the categories
`(powerCyclotomicAction …).fam.obj μ`, by `powerCyclotomicAction_obj`). -/
noncomputable def stratumPowerWeightSpaceEquivalence (hQ : KLRSymm Q) (hP : IsRouquierQ C Q)
    (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
    (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1)))) :
    ModuleCat.{w} (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) ≌
      weightSpace.{0, 0, w} (powerQ Q ℓ)
        (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (RD.power ℓ) Λw
        (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) :=
  (stratumPowerBlockEquivalence hQ hP b hb0 he).trans
    (Pi.uniqueEquivalence.{w, w + 1, 0} (fun β : WeightBlocks (RD.power ℓ) Λw
      (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) =>
        ModuleCat.{w} (CycKLR k (powerQ Q ℓ)
          (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) β.1))).symm

/-- **Webster, arXiv:1309.3796v3, Corollary 5.27 (one stratum).** With linearly independent
simple roots, for a block `b` with `b 0 = 0`, modules over the corner `E_ξ` of the stratum
`ξ = blockRoot b` are equivalent to the weight space, at the weight of the block
`assemble (rightBlock b)`, of the cyclotomic categorical action `powerCyclotomicAction` of
`g^{⊕ℓ}` with cyclotomic polynomials `X^{λ_j(i)}` and highest weights `Λw` (`hΛ`: `Λw_j` pairs
with `i_Y` to `λ_j(i)`). -/
noncomputable def stratumPowerActionEquivalence (hQ : KLRSymm Q) (hP : IsRouquierQ C Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
      RD.pair (RD.iY i) (Λw j))
    (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
    (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1)))) :
    ModuleCat.{w} (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) ≌
      (powerCyclotomicAction.{0, 0, w} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) :=
  stratumPowerWeightSpaceEquivalence RD Λw hQ hP b hb0 he

end Categorification.TensorProductCategorification
