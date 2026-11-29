/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratumFiltration
import Categorification.TensorProductCategorification.StratumBlackRestriction
import Categorification.TensorProductCategorification.BlackRestrictionFlip
import Categorification.WeightedKLR.RedStrands.EiFiltration

/-!
# The `Eᵢ` filtration in the weight spaces of Webster's action

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 5.5 (`E`-part, `eiFiltration`), in the form of the clause TPC3 of Losev–Webster,
arXiv:1303.1336v3, §3.2: for a block `b` with `b_0 = 0` whose black strands are those of the
block `i + β₀` of a weight `x + i_X`, and a finitely generated module `N` over the corner of the
stratum of `b`, an object `W` of the weight space `x` whose block at `β₀` is the flip of
`Eᵢ(N ⊗_B S^L_α)` has a filtration whose subquotients are any objects `g κ` whose blocks at `β₀`
are the flips of the `ₖEᵢ N ⊗_{B'} S^L_{α'}`, `κ` running over the red strands right of which
`b` has a strand `i`, each once (`exists_hasFiltrationList_of_stratum_F`).

* `perm_map_reduceOption_ofFn`: the list of the values of a partial function on the indices
  where it is defined, in some order.
* `hasFiltrationList_map_of_blockFlip`: a module filtration over `T^λ_{δ₀} ⊗ k` gives a
  filtration of objects of the weight space of `δ₀`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

universe u₁

open CategoryTheory Limits Stendhal StendhalAlgebra KLR QuantumGroup KLR.CyclotomicAction
  MulOpposite InductionAlong
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-- **The values of a partial function on `Fin n` in some order**: a list of all indices where
`g` is defined (given through `P'`, equivalent to `P`), without repetition, lists the entries of
`(ofFn fun j => if h : P j then some (g j h) else none).reduceOption`. -/
theorem perm_map_reduceOption_ofFn {α : Type*} {n : ℕ} (P P' : Fin n → Prop) [DecidablePred P]
    (hP : ∀ j, P j ↔ P' j) (g : ∀ j, P j → α) {m : List {j // P' j}} (hm : m.Nodup)
    (hall : ∀ j, j ∈ m) :
    (m.map fun c => g c.1 ((hP c.1).2 c.2)).Perm
      (List.ofFn fun j => if h : P j then some (g j h) else none).reduceOption := by
  set f : Fin n → Option α := fun j => if h : P j then some (g j h) else none with hf
  have h1 : ∀ m' : List {j // P' j},
      (m'.map fun c => g c.1 ((hP c.1).2 c.2)) = (m'.map Subtype.val).filterMap f := by
    intro m'
    induction m' with
    | nil => rfl
    | cons c m' ih =>
      rw [List.map_cons, List.map_cons, List.filterMap_cons, ih]
      simp only [f, (hP c.1).2 c.2, dite_true]
  have h2 : (List.ofFn f).reduceOption =
      ((List.finRange n).filter fun j => P j).filterMap f := by
    rw [List.reduceOption, List.ofFn_eq_map, List.filterMap_map, List.filterMap_filter]
    congr 1
    funext j
    by_cases h : P j
    · simp [f, h]
    · simp [f, h]
  rw [h1, h2]
  refine List.Perm.filterMap f ((List.perm_ext_iff_of_nodup
    ((List.nodup_map_iff Subtype.val_injective).2 hm)
    ((List.nodup_finRange n).filter _)).2 fun j => ?_)
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨c, _, hc⟩ => hc ▸ (hP c.1).2 c.2, fun h => ⟨⟨j, (hP j).1 h⟩, hall _, rfl⟩⟩

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q)

section Transfer

variable [DecidableEq I] {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {RD : UDot.WeightDatum C X Y} {Λ₀ : X} {y : X}
  [Subsingleton (CyclotomicAction.WeightBlocks RD Λ₀ y)]
  {δ₀ : CyclotomicAction.WeightBlocks RD Λ₀ y}

include hR in
/-- **Filtrations of objects of a weight space with prescribed subquotients** (the shape of
TPC3, Losev–Webster, arXiv:1303.1336v3, §3.2): from a module filtration, indexed by a list `m`,
of a finitely generated `T^λ_{δ₀} ⊗ k`-module whose image under `blockFlipFunctor` is `Z` and
whose subquotients have images `g c`. -/
theorem hasFiltrationList_map_of_blockFlip
    [Abelian (blackModFinite Q Λ RD Λ₀ y).FullSubcategory] {ι : Type*}
    {L : ι → ModuleCat.{0} (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k)} {m : List ι}
    {Top : FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k)}
    (h : ModuleFiltration.HasFiltration L m Top.obj)
    (L' : ι → FGModuleCat (TensorProductAlgebra k Q Λ δ₀.1 ⊗[k] k))
    (hL : ∀ c, Nonempty (L c ≅ (L' c).obj))
    (g : ι → (blackModFinite Q Λ RD Λ₀ y).FullSubcategory)
    (hg : ∀ c, Nonempty ((blockFlipFunctor Q Λ RD Λ₀ δ₀).obj (L' c) ≅ g c))
    (Z : (blackModFinite Q Λ RD Λ₀ y).FullSubcategory)
    (hZ : Nonempty ((blockFlipFunctor Q Λ RD Λ₀ δ₀).obj Top ≅ Z)) :
    HasFiltrationList (m.map g) Z := by
  refine ((hasFiltrationList_blockFlipFunctor hR h L' fun c _ => hL c).of_forall₂ ?_).of_iso
    hZ.some
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun c _ => hg c

end Transfer

section Filtration

open scoped Classical TensorProduct

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y}
  [Fact (LinearIndependent ℤ RD.iX)] {Λ₀ : X} {x : X}

local notation "σ" b "," hb0 => stratumCornerBlockEquiv hQ b hb0
  (orthogonalIdempotents_loadingIdem Q Λ)

include hR in
/-- **TPC3 for `Eᵢ` from Webster's Proposition 5.5** (arXiv:1309.3796v3; Losev–Webster,
arXiv:1303.1336v3, §3.2): let `b` be a block with `b_0 = 0` whose black strands are those of
the block `i + β₀` of the weight `x + i_X`, `N` a finitely generated module over the corner of
the stratum of `b`, and `b' κ` the blocks with one strand `i` fewer right of the red strand `κ`,
for the `κ` right of which `b` has a strand `i`. An object `W` of the weight space `x` whose block
at `β₀` is the flip of `Eᵢ(N ⊗_B S^L_α)` has a filtration whose subquotients are, in some order,
any objects `g κ` whose blocks at `β₀` are the flips of the `ₖEᵢ N ⊗_{B'} S^L_{α'}`, each `κ`
once (`eiFiltration`, with `C = k`). -/
theorem exists_hasFiltrationList_of_stratum_F (i : I) (β₀ : WeightBlocks RD Λ₀ x)
    (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
    (hb : blockPrefix b (ℓ + 1) = ({i} : Multiset I) + β₀.1)
    (hα : RootNonViolated (ν := ({i} : Multiset I) + β₀.1) (blockRoot b))
    (b' : {κ : Fin ℓ // i ∈ rightBlock b κ} → Fin (ℓ + 1) → Multiset I)
    (h0 : ∀ κ, leftBlock (b' κ) = leftBlock b)
    (hr : ∀ κ r, r ≠ κ.1 → rightBlock (b' κ) r = rightBlock b r)
    (hκ : ∀ κ, {i} + rightBlock (b' κ) κ.1 = rightBlock b κ.1)
    (hb' : ∀ κ, blockPrefix (b' κ) (ℓ + 1) = β₀.1)
    (hα' : ∀ κ, RootNonViolated (ν := β₀.1) (blockRoot (b' κ)))
    (N : FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b)
      (orthogonalIdempotents_loadingIdem Q Λ)))
    [hab : Abelian (blackModFinite Q Λ RD Λ₀ x).FullSubcategory]
    (W : (blackModFinite Q Λ RD Λ₀ x).FullSubcategory)
    (hW : Nonempty (W.obj β₀ ≅ flipModule Q Λ β₀.1 (ModuleCat.of _
      (BlackRes (Q := Q) (Λ := Λ) i β₀.1
        (LeftStandardization Q Λ b hb hα (ModuleVia (σ b, hb0) N.obj))))))
    (g : {κ : Fin ℓ // i ∈ rightBlock b κ} → (blackModFinite Q Λ RD Λ₀ x).FullSubcategory)
    (hg : ∀ κ, Nonempty ((g κ).obj β₀ ≅ flipModule Q Λ β₀.1 (ModuleCat.of _
        (LeftStandardization Q Λ (b' κ) (hb' κ) (hα' κ)
          (BlockBlackRes Q Λ i κ.1 (h0 κ) (hr κ) (hκ κ) (ModuleVia (σ b, hb0) N.obj)))))) :
    ∃ m : List {κ : Fin ℓ // i ∈ rightBlock b κ}, m.Nodup ∧ (∀ κ, κ ∈ m) ∧
      HasFiltrationList (m.map g) W := by
  obtain ⟨m, hnd, hall, hF⟩ := eiFiltration Q i hQ ℓ Λ b β₀.1 hb0 hb hα b' h0 hr hκ hb' hα'
    k (ModuleVia (σ b, hb0) N.obj) (Algebra.ofId _ _)
  have hfin : ∀ (Z : ModuleCat.{0} (TensorProductAlgebra k Q Λ β₀.1 ⊗[k] k))
      (V : (blackModFinite Q Λ RD Λ₀ x).FullSubcategory)
      (e : V.obj β₀ ≅ (flipRestrict Q Λ β₀.1).obj Z), Module.Finite _ Z := fun Z V e => by
    have : Module.Finite _ (V.obj β₀) := V.2.1 β₀
    exact (moduleFinite_restrictScalars_iff (flipTensorRingEquiv Q Λ β₀.1) Z).1
      (Module.Finite.equiv e.toLinearEquiv)
  let eTop := hW.some ≪≫ (eiTopFlipIso Q Λ i β₀.1 hb hα _ (Algebra.ofId _ _)).symm
  let eL := fun κ => (hg κ).some ≪≫ (eiLayerFlipIso Q Λ i β₀.1 κ.1 (h0 κ) (hr κ) (hκ κ) (hb' κ)
    (hα' κ) _ (Algebra.ofId _ _)).symm
  exact ⟨m, hnd, hall, hasFiltrationList_map_of_blockFlip (δ₀ := β₀) hR
    (Top := ⟨_, hfin _ W eTop⟩) hF (fun κ => ⟨_, hfin _ (g κ) (eL κ)⟩) (fun κ => ⟨Iso.refl _⟩) g
    (fun κ => ⟨blockFlipFunctorObjIso Q Λ RD Λ₀ β₀ _ (g κ) (eL κ)⟩) W
    ⟨blockFlipFunctorObjIso Q Λ RD Λ₀ β₀ _ W eTop⟩⟩

end Filtration

end Categorification.TensorProductCategorification
