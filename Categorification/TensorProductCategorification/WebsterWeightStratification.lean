/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterFiniteLength
import Categorification.TensorProductCategorification.WebsterRootTupleStratification
import Categorification.WeightedKLR.RedStrands.BlackInductionExact

/-!
# The standard stratification of a weight space of Webster's action

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Corollary 5.22, in the form of I. Losev, B. Webster, arXiv:1303.1336v3, Definition 2.1, for the
weight spaces of `blackModuleFiniteAction` (Webster's action on finite-length right
`T^λ`-modules, `WebsterFiniteLength.lean`).

The weight space at `x` is the category of families of finitely generated right
`T^λ_β`-modules over the blocks `β` of weight `x`, finitely many nonzero (`blackModFinite`).
With linearly independent simple roots there is at most one block of weight `x`
(`subsingleton_weightBlocks`); for a block `β₀` the weight space is then equivalent to finitely
generated right `T^λ_{β₀}`-modules (`blockwiseFiniteEquivalence`), and, through the horizontal
reflection `tensorFlipRingEquiv : T ≃+* Tᵐᵒᵖ`, to finitely generated left modules
(`fgRingEquiv`). The standard stratification of finitely generated left `T^λ_{β₀}`-modules
labelled by root tuples (`websterTupleStratification`) is transported along this equivalence
(`StandardStratification.transport`). A weight without blocks has the zero weight space, with
the stratification without labels (`StandardStratification.ofIsZero`).

Linear independence of the simple roots, `[Fact (LinearIndependent ℤ RD.iX)]`, is a hypothesis
of this route only (it makes the block of a weight unique); it is not a hypothesis of Webster's
or Losev–Webster's statements.

## Main definitions and results

* `fgRingEquiv`: a ring isomorphism `R ≃+* S` gives `FGModuleCat S ≌ FGModuleCat R`.
* `blockwiseFiniteEquivalence`: over a subsingleton index set, blockwise finite modules are the
  finitely generated modules of the factor.
* `subsingleton_weightBlocks`: with linearly independent simple roots a weight has at most one
  block.
* `websterWeightSpaceEquivalence`: `FGModuleCat T^λ_{β₀} ≌` the weight space of `β₀`.
* `websterWeightSpaceStratification`: the `StandardStratification` of the weight space of a
  block, labelled by `RootTuple I ℓ`.
* `websterWeightStratification x`: a labelling by `RootTuple I ℓ` with its standard
  stratification for every weight `x`, for Rouquier parameters `Q` with `KLRSymm Q`, under
  `[Fact (LinearIndependent ℤ RD.iX)]`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits Stendhal StendhalAlgebra KLR QuantumGroup MulOpposite

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u v w

/-! ### Finitely generated modules along a ring isomorphism -/

section RingEquiv

/-- Finite generation is invariant under isomorphisms of modules. -/
instance isClosedUnderIsomorphisms_moduleFinite (R : Type u) [Ring R] :
    (moduleFinite R).IsClosedUnderIsomorphisms where
  of_iso e h := by
    have : Module.Finite R _ := h
    exact Module.Finite.equiv e.toLinearEquiv

variable {R : Type u} {S : Type u} [Ring R] [Ring S] (f : R ≃+* S)

/-- Restriction of scalars along a ring isomorphism preserves and reflects finite
generation. -/
theorem moduleFinite_restrictScalars_iff (M : ModuleCat.{u} S) :
    Module.Finite R ((ModuleCat.restrictScalars f.toRingHom).obj M) ↔ Module.Finite S M := by
  constructor
  · intro h
    exact Module.Finite.of_surjective_compatible
      (M := (ModuleCat.restrictScalars f.toRingHom).obj M) (AddMonoidHom.id M)
      Function.surjective_id f (fun r m => ModuleCat.restrictScalars.smul_def _ r m)
  · intro h
    refine Module.Finite.of_surjective_compatible (M := M)
      (V := (ModuleCat.restrictScalars f.toRingHom).obj M) (AddMonoidHom.id M)
      Function.surjective_id f.symm (fun s m => ?_)
    have := ModuleCat.restrictScalars.smul_def f.toRingHom (M := M) (f.symm s) m
    rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at this
    exact this.symm

/-- **Finitely generated modules along a ring isomorphism** `f : R ≃+* S`:
`FGModuleCat S ≌ FGModuleCat R` by restriction of scalars. -/
def fgRingEquiv : FGModuleCat S ≌ FGModuleCat R :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv f).congrFullSubcategory
    (funext fun M => propext (moduleFinite_restrictScalars_iff f M))

end RingEquiv

/-! ### Blockwise finite modules over a subsingleton index set -/

section Subsingleton

variable {J : Type w} [Subsingleton J] {j₀ : J} (R : J → Type u) [∀ j, Ring (R j)]

/-- Over a subsingleton index set, blockwise finiteness is finite generation of the factor. -/
theorem blockwiseFinite_iff_of_subsingleton (M : ∀ j, ModuleCat.{u} (R j)) :
    blockwiseFinite R M ↔ Module.Finite (R j₀) (M j₀) := by
  refine ⟨fun h => h.1 j₀, fun h => ⟨fun j => ?_, Set.toFinite _⟩⟩
  obtain rfl := Subsingleton.elim j₀ j
  exact h

variable (j₀) in
/-- **Blockwise finite modules over a subsingleton index set** are the finitely generated
modules of the factor at `j₀`. -/
def blockwiseFiniteEquivalence : (blockwiseFinite R).FullSubcategory ≌ FGModuleCat (R j₀) :=
  (piSubsingletonEquivalence j₀ fun j => ModuleCat.{u} (R j)).congrFullSubcategory
    (funext fun M => propext (blockwiseFinite_iff_of_subsingleton R M).symm)

end Subsingleton

/-! ### Blocks of a weight -/

section Blocks

variable {I : Type u} {C : CartanDatum I} {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {RD : UDot.WeightDatum C X Y}

/-- `Σ_{i ∈ β} i_X` is the `ℤ`-linear combination of the simple roots with the multiplicities
of `β`. -/
theorem multiset_sum_map_iX (β : Multiset I) [DecidableEq I] :
    (β.map RD.iX).sum = Finsupp.linearCombination ℤ RD.iX
      ((Multiset.toFinsupp β).mapRange (fun m : ℕ => (m : ℤ)) Nat.cast_zero) := by
  induction β using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Finsupp.mapRange_add (fun _ _ => Nat.cast_add _ _), map_add,
      Multiset.toFinsupp_singleton, Finsupp.mapRange_single, Finsupp.linearCombination_single]
    simp

/-- **With linearly independent simple roots, a weight space has at most one block**: the
weight `Σ_{i ∈ β} i_X - Λ` determines `β`. -/
theorem subsingleton_weightBlocks (hind : LinearIndependent ℤ RD.iX) (Λ₀ x : X) :
    Subsingleton (CyclotomicAction.WeightBlocks RD Λ₀ x) := by
  classical
  refine ⟨fun β β' => Subtype.ext ?_⟩
  have h := β.2.trans β'.2.symm
  simp only [CyclotomicAction.blockWeight, sub_left_inj] at h
  rw [multiset_sum_map_iX, multiset_sum_map_iX] at h
  exact Multiset.toFinsupp.injective
    (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective (hind h))

instance [Fact (LinearIndependent ℤ RD.iX)] (Λ₀ x : X) :
    Subsingleton (CyclotomicAction.WeightBlocks RD Λ₀ x) :=
  subsingleton_weightBlocks Fact.out Λ₀ x

end Blocks

/-! ### The weight spaces of Webster's action -/

section Weight

open CyclotomicAction

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I}
  (hR : IsRouquierQ C Q) {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  (RD : UDot.WeightDatum C X Y) (Λ₀ : X) {x : X}

/-- **A weight space with a single block** `β₀` is equivalent to finitely generated left
`T^λ_{β₀}`-modules: the weight space is finitely generated right `T^λ_{β₀}`-modules
(`blockwiseFiniteEquivalence`), and right modules are left modules through the horizontal
reflection `tensorFlipRingEquiv`. -/
def websterWeightSpaceEquivalence [Subsingleton (WeightBlocks RD Λ₀ x)]
    (β₀ : WeightBlocks RD Λ₀ x) :
    FGModuleCat (TensorProductAlgebra k Q Λ β₀.1) ≌
      (blackModFinite Q Λ RD Λ₀ x).FullSubcategory :=
  (fgRingEquiv (tensorFlipRingEquiv (Q := Q) (Λ := Λ) β₀.1)).symm.trans
    (blockwiseFiniteEquivalence β₀
      fun β : WeightBlocks RD Λ₀ x => (TensorProductAlgebra k Q Λ β.1)ᵐᵒᵖ).symm

/-- **The labelling of the simple objects of a weight space** with a single block `β₀` by root
tuples: the labelling `websterTupleLabelling` of finitely generated `T^λ_{β₀}`-modules,
transported along `websterWeightSpaceEquivalence`. -/
abbrev websterWeightLabelling [Subsingleton (WeightBlocks RD Λ₀ x)]
    (β₀ : WeightBlocks RD Λ₀ x) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    SimpleLabelling (blackModFinite Q Λ RD Λ₀ x).FullSubcategory (RootTuple I ℓ) :=
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  haveI := isNoetherianRing_tensorProductAlgebra (ν := β₀.1) Q Λ hR
  (websterTupleLabelling (ν := β₀.1) Q Λ hR).transport (websterWeightSpaceEquivalence Q Λ RD Λ₀ β₀)

/-- `C_{≤α}` of `websterWeightLabelling` is a Serre class. -/
theorem isSerreClass_websterWeightLabelling_le [Subsingleton (WeightBlocks RD Λ₀ x)]
    (β₀ : WeightBlocks RD Λ₀ x) (α : RootTuple I ℓ) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    ((websterWeightLabelling Q Λ hR RD Λ₀ β₀).le α).IsSerreClass :=
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  haveI := isNoetherianRing_tensorProductAlgebra (ν := β₀.1) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_le (ν := β₀.1) Q Λ hR α
  (websterTupleLabelling (ν := β₀.1) Q Λ hR).isSerreClass_transport_le
    (websterWeightSpaceEquivalence Q Λ RD Λ₀ β₀) α

/-- `C_{<α}` of `websterWeightLabelling` is a Serre class inside `C_{≤α}`. -/
theorem isSerreClass_websterWeightLabelling_ltIn [Subsingleton (WeightBlocks RD Λ₀ x)]
    (β₀ : WeightBlocks RD Λ₀ x) (α : RootTuple I ℓ) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    haveI := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ β₀ α
    ((websterWeightLabelling Q Λ hR RD Λ₀ β₀).ltIn α).IsSerreClass :=
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  haveI := isNoetherianRing_tensorProductAlgebra (ν := β₀.1) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_le (ν := β₀.1) Q Λ hR α
  haveI := isSerreClass_websterTupleLabelling_ltIn (ν := β₀.1) Q Λ hR α
  haveI := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ β₀ α
  (websterTupleLabelling (ν := β₀.1) Q Λ hR).isSerreClass_transport_ltIn
    (websterWeightSpaceEquivalence Q Λ RD Λ₀ β₀) α

/-- **The standard stratification of a weight space of Webster's action with a block** `β₀`
(Webster, arXiv:1309.3796v3, Corollary 5.22; Losev–Webster, arXiv:1303.1336v3, Definition 2.1
with the poset `RootTuple I ℓ` of TPC1), for Rouquier parameters `Q` with `KLRSymm Q`:
`websterTupleStratification` transported along `websterWeightSpaceEquivalence`. The
hypothesis `[Fact (LinearIndependent ℤ RD.iX)]` (linearly independent simple roots) is used by
this route only, to make `β₀` the only block of its weight (`subsingleton_weightBlocks`); it is
not a hypothesis of the source. -/
def websterWeightSpaceStratification [Fact (LinearIndependent ℤ RD.iX)] (hQ : KLRSymm Q)
    (β₀ : WeightBlocks RD Λ₀ x) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    haveI := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ β₀
    haveI := isSerreClass_websterWeightLabelling_ltIn Q Λ hR RD Λ₀ β₀
    StandardStratification (websterWeightLabelling Q Λ hR RD Λ₀ β₀) :=
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  haveI := isNoetherianRing_tensorProductAlgebra (ν := β₀.1) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_le (ν := β₀.1) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_ltIn (ν := β₀.1) Q Λ hR
  haveI := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ β₀
  haveI := isSerreClass_websterWeightLabelling_ltIn Q Λ hR RD Λ₀ β₀
  (websterTupleStratification (ν := β₀.1) Q Λ hR hQ).transport
    (websterWeightSpaceEquivalence Q Λ RD Λ₀ β₀)

/-- A weight space without blocks is the zero category. -/
theorem isZero_of_isEmpty_weightBlocks (h : IsEmpty (WeightBlocks RD Λ₀ x))
    (M : (blackModFinite Q Λ RD Λ₀ x).FullSubcategory) : IsZero M :=
  (isZero_fullSubcategory_iff _).2 (isZero_pi_of_isEmpty M.obj)

open Classical in
variable (x) in
/-- **The standard stratification of every weight space of Webster's action** (Webster,
arXiv:1309.3796v3, Corollary 5.22; Losev–Webster, arXiv:1303.1336v3, Definition 2.1 with the
poset `RootTuple I ℓ` of TPC1), for Rouquier parameters `Q` with `KLRSymm Q`: for a weight with
a block, `websterWeightSpaceStratification`; for a weight without blocks the weight space is
zero and carries the stratification with no labels (`StandardStratification.ofIsZero`). The
hypothesis `[Fact (LinearIndependent ℤ RD.iX)]` (linearly independent simple roots) is used by
this route only, to make a block the only block of its weight; it is not a hypothesis of the
source. -/
def websterWeightStratification [Fact (LinearIndependent ℤ RD.iX)] (hQ : KLRSymm Q) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    StratifiedLabelling.{0, 0, 1, 0, 1} (blackModFinite Q Λ RD Λ₀ x).FullSubcategory
      (RootTuple I ℓ) :=
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  if h : Nonempty (WeightBlocks RD Λ₀ x) then
    { labelling := websterWeightLabelling Q Λ hR RD Λ₀ h.some
      isSerreClass_le := isSerreClass_websterWeightLabelling_le Q Λ hR RD Λ₀ h.some
      isSerreClass_ltIn := isSerreClass_websterWeightLabelling_ltIn Q Λ hR RD Λ₀ h.some
      stratification := websterWeightSpaceStratification Q Λ hR RD Λ₀ hQ h.some }
  else
    haveI : IsEmpty (WeightBlocks RD Λ₀ x) := not_nonempty_iff.1 h
    { labelling := SimpleLabelling.ofIsZero (isZero_of_isEmpty_weightBlocks Q Λ RD Λ₀ this)
        RootTuple.finite_gt RootTuple.finite_lt
      isSerreClass_le := fun _ => inferInstance
      isSerreClass_ltIn := fun _ => inferInstance
      stratification := StandardStratification.ofIsZero _ _ _ PEmpty.{1}
        fun _ => ModuleCat.{0} k }

end Weight

end Categorification.TensorProductCategorification

end
