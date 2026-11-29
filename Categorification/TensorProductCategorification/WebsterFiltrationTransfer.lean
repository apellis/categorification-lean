/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.FiltrationListTransport
import Categorification.TensorProductCategorification.BlackInductionFlip
import Categorification.TensorProductCategorification.WebsterWeightStratification

/-!
# Filtrations of modules in the weight spaces of Webster's action

The filtrations of Webster's Proposition 5.5 (arXiv:1309.3796v3) are filtrations of modules over
`T^λ ⊗ C`; the clause TPC3 of Losev–Webster (arXiv:1303.1336v3, §3.2) asks for filtrations in
the weight spaces of Webster's categorical action on finitely generated right `T^λ`-modules
(`blackModFinite`). For a weight with a single block `δ₀`:

* `blockFlipFunctor`: the exact functor from finitely generated `T^λ_{δ₀} ⊗ k`-modules to the
  weight space, restriction along `flipTensorRingEquiv` followed by
  `blockwiseFiniteEquivalence`;
* `blockFlipFunctorObjIso`: an object of the weight space whose block at `δ₀` is the restriction
  of a module is its image;
* `hasFiltrationList_blockFlipFunctor`: a module filtration (`ModuleFiltration.HasFiltration`)
  of a finitely generated `T^λ_{δ₀} ⊗ k`-module gives a filtration of its image in the weight
  space, for any abelian structure on it.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

universe u₁

open CategoryTheory Limits Stendhal StendhalAlgebra KLR MulOpposite QuantumGroup
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] (RD : UDot.WeightDatum C X Y) (Λ₀ : X) {y : X}
  [Subsingleton (CyclotomicAction.WeightBlocks RD Λ₀ y)]
  (δ₀ : CyclotomicAction.WeightBlocks RD Λ₀ y)

/-- **Finitely generated `T^λ_{δ₀} ⊗ k`-modules in the weight space of `δ₀`**: restriction along
`flipTensorRingEquiv`, then `blockwiseFiniteEquivalence`. -/
def blockFlipFunctor :
    FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k) ⥤
      (blackModFinite Q Λ RD Λ₀ y).FullSubcategory :=
  (fgRingEquiv (flipTensorRingEquiv Q Λ δ₀.1)).functor ⋙
    (blockwiseFiniteEquivalence δ₀
      fun β : CyclotomicAction.WeightBlocks RD Λ₀ y => (TensorProductAlgebra k Q Λ β.1)ᵐᵒᵖ).inverse

instance : PreservesFiniteLimits (blockFlipFunctor Q Λ RD Λ₀ δ₀) := by
  unfold blockFlipFunctor
  infer_instance

instance : PreservesFiniteColimits (blockFlipFunctor Q Λ RD Λ₀ δ₀) := by
  unfold blockFlipFunctor
  infer_instance

/-- **An object of the weight space whose block at `δ₀` is a restricted module is its image**
under `blockFlipFunctor`. -/
def blockFlipFunctorObjIso (Z : FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k))
    (W : (blackModFinite Q Λ RD Λ₀ y).FullSubcategory)
    (e : W.obj δ₀ ≅ (flipRestrict Q Λ δ₀.1).obj Z.obj) :
    (blockFlipFunctor Q Λ RD Λ₀ δ₀).obj Z ≅ W :=
  ObjectProperty.isoMk _
    ((piSubsingletonEquivalence δ₀ fun β : CyclotomicAction.WeightBlocks RD Λ₀ y =>
        ModuleCat.{0} (TensorProductAlgebra k Q Λ β.1)ᵐᵒᵖ).inverse.mapIso e.symm ≪≫
      ((piSubsingletonEquivalence δ₀ fun β : CyclotomicAction.WeightBlocks RD Λ₀ y =>
        ModuleCat.{0} (TensorProductAlgebra k Q Λ β.1)ᵐᵒᵖ).unitIso.app W.obj).symm)

variable {Q Λ RD Λ₀ δ₀}

/-- **Module filtrations give filtrations in the weight space**: a module filtration of a
finitely generated `T^λ_{δ₀} ⊗ k`-module `Top` with subquotients `L c` gives a filtration of the
image of `Top` under `blockFlipFunctor`, with subquotients the images of finitely generated
modules isomorphic to the `L c`, for any abelian structure on the weight space. -/
theorem hasFiltrationList_blockFlipFunctor (hR : IsRouquierQ C Q)
    [Abelian (blackModFinite Q Λ RD Λ₀ y).FullSubcategory] {ι : Type*}
    {L : ι → ModuleCat.{0} (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k)} {m : List ι}
    {Top : FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k)}
    (h : ModuleFiltration.HasFiltration L m Top.obj)
    (L' : ι → FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k))
    (hL : ∀ c ∈ m, Nonempty (L c ≅ (L' c).obj)) :
    HasFiltrationList (m.map fun c => (blockFlipFunctor Q Λ RD Λ₀ δ₀).obj (L' c))
      ((blockFlipFunctor Q Λ RD Λ₀ δ₀).obj Top) := by
  have := isNoetherianRing_tensorProductAlgebra_op Λ hR δ₀.1
  have : IsNoetherianRing (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k) :=
    isNoetherianRing_of_ringEquiv _ (flipTensorRingEquiv Q Λ δ₀.1)
  have := (hasFiltrationList_fg_of_moduleFiltration h L' hL).map_of_exact
    (blockFlipFunctor Q Λ RD Λ₀ δ₀)
  rwa [List.map_map] at this

/-- **Filtrations of an object of the weight space with prescribed subquotients in any order**
(the shape of TPC3, Losev–Webster, arXiv:1303.1336v3, §3.2): from a module filtration of a
finitely generated `T^λ_{δ₀} ⊗ k`-module indexed by a list of all `κ : Fin n` without repetition,
whose image under `blockFlipFunctor` is `Z` and whose subquotients have images `g κ`. -/
theorem exists_perm_hasFiltrationList_of_blockFlip (hR : IsRouquierQ C Q)
    [Abelian (blackModFinite Q Λ RD Λ₀ y).FullSubcategory] {n : ℕ}
    {L : Fin n → ModuleCat.{0} (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k)} {m : List (Fin n)}
    (hm : m.Nodup) (hall : ∀ κ, κ ∈ m)
    {Top : FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k)}
    (h : ModuleFiltration.HasFiltration L m Top.obj)
    (L' : Fin n → FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k))
    (hL : ∀ κ, Nonempty (L κ ≅ (L' κ).obj))
    (g : Fin n → (blackModFinite Q Λ RD Λ₀ y).FullSubcategory)
    (hg : ∀ κ, Nonempty ((blockFlipFunctor Q Λ RD Λ₀ δ₀).obj (L' κ) ≅ g κ))
    (Z : (blackModFinite Q Λ RD Λ₀ y).FullSubcategory)
    (hZ : Nonempty ((blockFlipFunctor Q Λ RD Λ₀ δ₀).obj Top ≅ Z)) :
    ∃ l : List (blackModFinite Q Λ RD Λ₀ y).FullSubcategory,
      l.Perm (List.ofFn g) ∧ HasFiltrationList l Z := by
  refine ⟨m.map g, perm_map_ofFn_of_nodup g hm hall, ?_⟩
  refine ((hasFiltrationList_blockFlipFunctor hR h L' fun κ _ => hL κ).of_forall₂ ?_).of_iso
    hZ.some
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun κ _ => hg κ

end Categorification.TensorProductCategorification
