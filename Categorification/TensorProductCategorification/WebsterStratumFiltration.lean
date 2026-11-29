/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterFiltrationTransfer
import Categorification.TensorProductCategorification.StratumBlackInduction
import Categorification.TensorProductCategorification.WebsterStratumStandardization
import Categorification.WeightedKLR.RedStrands.FiFiltrationFinite

/-!
# The `Fᵢ` filtration in the weight spaces of Webster's action

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 5.5 (`F`-part, finite-dimensional modules, `fiFiltration_finite_of_rouquier`), in the
form of the clause TPC3 of Losev–Webster, arXiv:1303.1336v3, §3.2: for a block `b` with
`b_0 = 0` of total weight the block `β₀` of a weight `x`, and a finitely generated module `N` over
the corner of the stratum of `b`, an object `W` of the weight space `x + i_X` whose block is
the flip of `Fᵢ(N ⊗_B S^L_α)` has a filtration with subquotients any objects `g κ` whose blocks
are the flips of the `ₖFᵢ N ⊗_{B'} S^L_{α'}`, in some order
(`exists_perm_hasFiltrationList_of_stratum`).

* `finite_blockAlgebra`: the block algebra is finite-dimensional, through
  `B ≅ End_{T^λ}(S^L_α)` (Proposition 5.26) for Rouquier parameters.
* `finiteDimensional_moduleVia_stratumCorner`: finitely generated modules over the corner,
  viewed as right `B`-modules, are finite-dimensional.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

universe u₁

open CategoryTheory Limits Stendhal StendhalAlgebra KLR QuantumGroup KLR.CyclotomicAction
  MulOpposite InductionAlong

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q)

section Finite

variable [DecidableEq I]

include hR in
/-- The left root standard module `S^L_α` is finite-dimensional for Rouquier parameters. -/
theorem finite_leftRootStandard {ν : Multiset I} (α : Fin ℓ → I → ℕ) :
    Module.Finite k (LeftRootStandard (ν := ν) Q Λ α) := by
  have := tensorProductAlgebra_finite (Q := Q) Λ ν hR
  unfold LeftRootStandard
  exact Module.Finite.pi

include hR hQ in
/-- **The block algebra is finite-dimensional** for Rouquier parameters: `B ≅ End_{T^λ}(S^L_α)`
(Webster, arXiv:1309.3796v3, Proposition 5.26), and `S^L_α` is finite-dimensional. -/
theorem finite_blockAlgebra (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0) :
    Module.Finite k (BlockAlgebra k Q Λ b) := by
  have := finite_leftRootStandard (Q := Q) (Λ := Λ) hR (ν := blockPrefix b (ℓ + 1)) (blockRoot b)
  have : Module.Finite k (Module.End (TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1)))
      (LeftRootStandard (ν := blockPrefix b (ℓ + 1)) Q Λ (blockRoot b))) :=
    Module.Finite.of_injective
      (LinearMap.restrictScalarsₗ k (TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1)))
        (LeftRootStandard (ν := blockPrefix b (ℓ + 1)) Q Λ (blockRoot b))
        (LeftRootStandard (ν := blockPrefix b (ℓ + 1)) Q Λ (blockRoot b)) k)
      fun _ _ h => LinearMap.restrictScalars_injective k h
  exact Module.Finite.equiv (blockActionEquiv Λ hQ b hb0).symm.toLinearEquiv

include hR in
/-- **Finitely generated modules over the corner of a stratum are finite-dimensional** as right
modules over the block algebra. -/
theorem finiteDimensional_moduleVia_stratumCorner (b : Fin (ℓ + 1) → Multiset I)
    (hb0 : b 0 = 0)
    (N : FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b)
      (orthogonalIdempotents_loadingIdem Q Λ))) :
    FiniteDimensional k
      (ModuleVia (stratumCornerBlockEquiv hQ b hb0 (orthogonalIdempotents_loadingIdem Q Λ))
        N.obj) := by
  have := finite_blockAlgebra (Λ := Λ) hR hQ b hb0
  have : Module.Finite k (BlockAlgebra k Q Λ b)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have : Module.Finite (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b)
      (orthogonalIdempotents_loadingIdem Q Λ)) N.obj := N.2
  have := moduleFinite_moduleVia
    (stratumCornerBlockEquiv hQ b hb0 (orthogonalIdempotents_loadingIdem Q Λ)) N.obj
  exact Module.Finite.trans (BlockAlgebra k Q Λ b)ᵐᵒᵖ _

end Finite


section Filtration

open scoped Classical TensorProduct

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y}
  [Fact (LinearIndependent ℤ RD.iX)] {Λ₀ : X} {x : X}

local notation "σ" b "," hb0 => stratumCornerBlockEquiv hQ b hb0
  (orthogonalIdempotents_loadingIdem Q Λ)

include hR in
/-- **TPC3 for `Fᵢ` from Webster's Proposition 5.5** (arXiv:1309.3796v3; Losev–Webster,
arXiv:1303.1336v3, §3.2): let `b` be a block with `b_0 = 0` whose black strands are those of
the block `β₀` of the weight `x`, `N` a finitely generated module over the corner of the stratum
of `b`, and `b' κ` the blocks with one more strand `i` right of the red strand `κ`. An object
`W` of the weight space `x + i_X` whose block at `i + β₀` is the flip of `Fᵢ(N ⊗_B S^L_α)` has a
filtration whose subquotients are, in some order, any objects `g κ` whose blocks at `i + β₀` are
the flips of the `ₖFᵢ N ⊗_{B'} S^L_{α'}` (`fiFiltration_finite_of_rouquier`, with `C = k`). -/
theorem exists_perm_hasFiltrationList_of_stratum (i : I) (β₀ : WeightBlocks RD Λ₀ x)
    (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0) (hb : blockPrefix b (ℓ + 1) = β₀.1)
    (hα : RootNonViolated (ν := β₀.1) (blockRoot b))
    (b' : Fin ℓ → Fin (ℓ + 1) → Multiset I) (h0 : ∀ κ, leftBlock b = leftBlock (b' κ))
    (hr : ∀ κ r, r ≠ κ → rightBlock b r = rightBlock (b' κ) r)
    (hκ : ∀ κ, {i} + rightBlock b κ = rightBlock (b' κ) κ)
    (hb' : ∀ κ, blockPrefix (b' κ) (ℓ + 1) = ({i} : Multiset I) + β₀.1)
    (hα' : ∀ κ, RootNonViolated (ν := ({i} : Multiset I) + β₀.1) (blockRoot (b' κ)))
    (N : FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b)
      (orthogonalIdempotents_loadingIdem Q Λ)))
    [hab : Abelian (blackModFinite Q Λ RD Λ₀ (x + RD.iX i)).FullSubcategory]
    (W : (blackModFinite Q Λ RD Λ₀ (x + RD.iX i)).FullSubcategory)
    (hW : Nonempty (W.obj (blockSucc RD Λ₀ i rfl β₀) ≅ flipModule Q Λ (({i} : Multiset I) + β₀.1)
      (ModuleCat.of _ (Ind (LeftStandardization Q Λ b hb hα (ModuleVia (σ b, hb0) N.obj))
        (appendBlackNU (Q := Q) (Λ := Λ) i β₀.1)))))
    (g : Fin ℓ → (blackModFinite Q Λ RD Λ₀ (x + RD.iX i)).FullSubcategory)
    (hg : ∀ κ, Nonempty ((g κ).obj (blockSucc RD Λ₀ i rfl β₀) ≅
      flipModule Q Λ (({i} : Multiset I) + β₀.1) (ModuleCat.of _
        (LeftStandardization Q Λ (b' κ) (hb' κ) (hα' κ)
          (BlockBlackInd Q Λ i κ (h0 κ) (hr κ) (hκ κ) (ModuleVia (σ b, hb0) N.obj)))))) :
    ∃ l : List (blackModFinite Q Λ RD Λ₀ (x + RD.iX i)).FullSubcategory,
      l.Perm (List.ofFn g) ∧ HasFiltrationList l W := by
  have hfd := finiteDimensional_moduleVia_stratumCorner hR hQ b hb0 N
  obtain ⟨m, hnd, hall, hF⟩ := fiFiltration_finite_of_rouquier i hR hQ ℓ Λ b β₀.1 hb0 hb hα b'
    h0 hr hκ hb' hα' k (ModuleVia (σ b, hb0) N.obj) hfd (Algebra.ofId _ _)
  let δ₀ := blockSucc RD Λ₀ i (rfl : x + RD.iX i = _) β₀
  have hfin : ∀ (Z : ModuleCat.{0} (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k))
      (V : (blackModFinite Q Λ RD Λ₀ (x + RD.iX i)).FullSubcategory)
      (e : V.obj δ₀ ≅ (flipRestrict Q Λ δ₀.1).obj Z), Module.Finite _ Z := fun Z V e => by
    have : Module.Finite _ (V.obj δ₀) := V.2.1 δ₀
    exact (moduleFinite_restrictScalars_iff (flipTensorRingEquiv Q Λ δ₀.1) Z).1
      (Module.Finite.equiv e.toLinearEquiv)
  let eTop := hW.some ≪≫ (fiTopFlipIso Q Λ i hb hα _ (Algebra.ofId _ _)).symm
  let eL := fun κ => (hg κ).some ≪≫ (fiLayerFlipIso Q Λ i β₀.1 κ (h0 κ) (hr κ) (hκ κ) (hb' κ)
    (hα' κ) _ (Algebra.ofId _ _)).symm
  exact exists_perm_hasFiltrationList_of_blockFlip (δ₀ := δ₀) hR hnd hall
    (Top := ⟨_, hfin _ W eTop⟩) hF (fun κ => ⟨_, hfin _ (g κ) (eL κ)⟩) (fun κ => ⟨Iso.refl _⟩) g
    (fun κ => ⟨blockFlipFunctorObjIso Q Λ RD Λ₀ δ₀ _ (g κ) (eL κ)⟩) W
    ⟨blockFlipFunctorObjIso Q Λ RD Λ₀ δ₀ _ W eTop⟩

end Filtration

end Categorification.TensorProductCategorification
