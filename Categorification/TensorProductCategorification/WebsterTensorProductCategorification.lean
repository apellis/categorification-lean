/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterK0
import Categorification.TensorProductCategorification.WebsterTPCFiltrationF
import Categorification.TensorProductCategorification.WebsterVacuumStratum
import Categorification.WeightedKLR.RedStrands.AbsoluteSimple
import Categorification.Algebra.DualRightModule

/-!
# Webster's tensor product categorification

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Corollary 5.27: Webster's categorical action on finitely generated `T^λ`-modules is a tensor
product categorification of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` in the sense of I. Losev, B. Webster,
arXiv:1303.1336v3, §3.2. The data are `websterTPCData`; this file proves the conditions
`TPCData.IsTensorProductCategorification`:

* `y` acts locally nilpotently (`blackModuleFiniteAction_dotLocallyNilpotent`);
* each weight space satisfies the standing assumptions of Losev–Webster §2.1
  (`websterTPCData_finiteBlocks`): with linearly independent simple roots it is finitely
  generated right modules over the finite-dimensional algebra `T^λ_β` of its only block, and the
  endomorphisms of a simple module are scalars (`exists_scalar_of_isSimpleModule_op`, from the
  absolute irreducibility `exists_scalar_of_simple`);
* the labels of the simple objects of weight `x` have total weight `x`
  (`websterWeightStratification_totalWeight`);
* the weight spaces of the `g^{⊕ℓ}`-action off the weights of root tuples vanish
  (`websterTPCData_isZero_grAction`);
* TPC2: the highest-weight stratum is finite-dimensional vector spaces
  (`websterTPCData_vacuum`) and `ℚ ⊗ K⁰(gr C) ≅ V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` (`websterTPCData_k0`);
* TPC3 (`websterTPCData_filtration_E`, `websterTPCData_filtration_F`).

## Main results

* `websterTPCData_isTensorProductCategorification`: Webster, arXiv:1309.3796v3,
  Corollary 5.27.

The hypothesis `hXR` (`X`-regularity of the root datum) is that of Kang–Kashiwara's integral
isomorphism (`projectiveIntegralEquiv`), used for the `K⁰` clause; it implies that the simple
roots are linearly independent (`linearIndependent_iX_of_isXRegular`), which the construction of
`websterTPCData` uses to make the block of a weight unique. Neither is a hypothesis of Webster's
or Losev–Webster's statements.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits Stendhal StendhalAlgebra KLR KLR.CycKLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction DoubleDiagram KL3.Diagram StringDiagrams TwoRep Stendhal.ClassicalTensor

open scoped Classical

attribute [local instance] CategoricalAction.abelianObj

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

attribute [local instance] preservesFiniteLimits_ι preservesFiniteColimits_ι

attribute [local instance] Stendhal.ClassicalTensor.evalOneAlgebra

universe w u₁

/-! ### Endomorphisms of simple modules -/

section Scalar

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I} (hR : IsRouquierQ C Q)

include hR in
/-- **Every endomorphism of a simple right `T^λ_ν`-module is a scalar** from `k`: pass to the
`k`-dual left module (`DualRightModule.exists_scalar_of_dual`) and use the absolute irreducibility
of simple `T^λ_ν`-modules (`exists_scalar_of_simple`). -/
theorem exists_scalar_of_isSimpleModule_op (ν : Multiset I)
    (M : ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ)
    [IsSimpleModule (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ M] (f : M ⟶ M) :
    ∃ c : k, ∀ v, f.hom v = algebraMap k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ c • v := by
  let T := TensorProductAlgebra k Q Λ ν
  let : Module k M := Module.compHom M (algebraMap k Tᵐᵒᵖ)
  have : IsScalarTower k Tᵐᵒᵖ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite k Tᵐᵒᵖ := tensorProductAlgebra_op_finite Λ hR _
  have : Nontrivial M := IsSimpleModule.nontrivial Tᵐᵒᵖ M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have : Module.Finite k M := Module.Finite.of_surjective
    ((LinearMap.toSpanSingleton Tᵐᵒᵖ M v).restrictScalars k)
    (IsSimpleModule.toSpanSingleton_surjective Tᵐᵒᵖ hv)
  let := DualRightModule.dualModule k T M
  have := DualRightModule.isScalarTower_dual (k := k) (T := T) (M := M)
  have := DualRightModule.isSimpleModule_dual k T M
  obtain ⟨c, hc⟩ := DualRightModule.exists_scalar_of_dual
    (fun g => exists_scalar_of_simple (M := Module.Dual k M) Λ ν hR g) f.hom
  exact ⟨c, hc⟩

end Scalar

/-! ### Total weights of labels -/

section Labels

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} (Q : I → I → MvPolynomial (Fin 2) k)
  (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I} (hR : IsRouquierQ C Q)

/-- **A simple `T^λ_ν`-module has a red strand or no black strand**: its label is the black
count of a loading `t` with `e(t) L ≠ 0`, which is not violated; with `ℓ = 0` every nonempty
loading starts with a black strand. -/
theorem websterFGLabelling_ne_zero_or {ν : Multiset I}
    (l : haveI := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
      (websterFGLabelling (ν := ν) Q Λ hR).Λ) : ℓ ≠ 0 ∨ ν = 0 := by
  have := isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR
  obtain ⟨t, -, m, hm⟩ := (isGreatest_simpleLabelling (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) (finite_simpleLabel_tensorProduct Q Λ hR) l).1
  have hv : ¬ IsViolated t.1 := fun hv =>
    hm (by rw [loadingIdem_eq_zero_of_isViolated Q Λ t hv, zero_smul])
  by_contra h
  rw [not_or, not_not] at h
  obtain ⟨hℓ, hν⟩ := h
  subst hℓ
  have hc : 0 < Multiset.card (stendhalWeight 0 ν) := by
    simpa [stendhalWeight, Multiset.card_pos] using hν
  refine hv ⟨hc, ?_⟩
  cases t.1.lbl ⟨0, hc⟩ with
  | inl i => rfl
  | inr r => exact r.elim0

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  (Λw : Fin ℓ → X) {Λ₀ : X} (hsum : ∑ j, Λw j = Λ₀)

include hsum in
/-- **The total weight of the root tuple of black counts** `P` is the weight of `ν`, when there
is a red strand or no black strand. -/
theorem totalWeight_countTuple {ν : Multiset I} {P : Fin ℓ → I → ℕ} (hP : IsCountLabel ν P)
    (hν : ℓ ≠ 0 ∨ ν = 0) :
    RootTuple.totalWeight RD (-Λw) (countTuple ν P) = blockWeight RD Λ₀ ν := by
  rw [← blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum (countTuple ν P)]
  congr 1
  refine Multiset.toFinsupp.injective ?_
  have h := toFinsupp_blockPrefix_rootTupleBlocks (countTuple ν P) (Fin.last ℓ)
  rw [Fin.val_last] at h
  rw [h]
  ext i
  rw [partialSums_countTuple_apply hP, Multiset.toFinsupp_apply, blackPartialCount]
  rcases hν with hℓ | rfl
  · simp [hℓ]
  · simp

variable [Fact (LinearIndependent ℤ RD.iX)] (hQ : KLRSymm Q)

include hsum in
/-- **The labels of the simple objects of weight `x` have total weight `x`** in
`websterWeightStratification`. -/
theorem websterWeightStratification_totalWeight (x : X) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    ∀ l, RootTuple.totalWeight RD (-Λw)
      ((websterWeightStratification Q Λ hR RD Λ₀ x hQ).labelling.ρ l) = x := by
  by_cases h : Nonempty (WeightBlocks RD Λ₀ x)
  · rw [websterWeightStratification, dite_eq_left h]
    intro l
    have := isNoetherianRing_tensorProductAlgebra (ν := h.some.1) Q Λ hR
    exact (totalWeight_countTuple RD Λw hsum (isCountLabel_of_mem_range _)
      (websterFGLabelling_ne_zero_or Q Λ hR l)).trans h.some.2
  · rw [websterWeightStratification, dite_eq_right h]
    intro l
    exact l.elim

end Labels

/-! ### Webster's tensor product categorification -/

section Webster

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q)
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
    RD.pair (RD.iY i) (Λw j))
  {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hN : CoverRelsNegligible.{0, 0, w} Λ C hR (coverDotCentral Λ C hR)
    (blockWeight (cyclotomicCoverWeightDatum Λ C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 : I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom) {Λ₀ : X} (hsum : ∑ j, Λw j = Λ₀)

local notation "𝒟" => websterTPCData Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum

/-- **The weight spaces of the `g^{⊕ℓ}`-action of `websterTPCData` vanish at weights that are
not of the form `RootTuple.weight RD (-Λw) ξ`**: a block `β` of weight `μ` has
`μ = RootTuple.weight RD (-Λw) (copyCounts β)` (`blockWeight_power`). -/
theorem websterTPCData_isZero_grAction (μ : Fin ℓ → X)
    (hμ : ∀ ξ, RootTuple.weight RD (-Λw) ξ ≠ μ) (M : ((𝒟).grAction).fam.obj μ) : IsZero M := by
  have : IsEmpty (WeightBlocks (RD.power ℓ) Λw μ) :=
    ⟨fun β => hμ (copyCounts β.1) ((blockWeight_power RD Λw β.1).symm.trans β.2)⟩
  exact (isZero_fullSubcategory_iff _).2 (isZero_pi_of_isEmpty M.obj)

/-- **The highest-weight stratum is finite-dimensional vector spaces** (Losev–Webster,
arXiv:1303.1336v3, §3.2, TPC2): the weight space of weight `-Λw` of the `g^{⊕ℓ}`-action of
`websterTPCData` is the stratum of the root tuple `0` (`grEquiv`), which is
`FGModuleCat k` (`websterWeightVacuumStratumEquiv`). -/
def websterTPCData_vacuum :
    ((𝒟).grAction).fam.obj (RootTuple.weight RD (-Λw) 0) ≌ FGModuleCat k := by
  have hβ : blockWeight RD Λ₀ (0 : Multiset I) = RootTuple.totalWeight RD (-Λw) 0 := by
    have := blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum 0
    rw [blockPrefix_rootTupleBlocks] at this
    refine Eq.trans ?_ this
    congr 1
    exact (Finset.sum_eq_zero fun _ _ => Finsupp.toMultiset_zero).symm
  exact ((𝒟).grEquiv _ 0 rfl).symm.trans
    (websterWeightVacuumStratumEquiv Q Λ hR RD Λ₀ hQ ⟨0, hβ⟩ rfl)

/-- **The weight spaces of Webster's action satisfy the standing assumptions of Losev–Webster**
(arXiv:1303.1336v3, §2.1): a weight space with a block `β₀` is finitely generated right
modules over the finite-dimensional algebra `T^λ_{β₀}` (`blockwiseFiniteEquivalence`), taken
as a single piece, and the endomorphisms of a simple object are scalars
(`exists_scalar_of_isSimpleModule_op`); a weight space without blocks is zero. -/
theorem websterTPCData_finiteBlocks (x : X) : IsFiniteBlockCategory k ((𝒟).action.fam.obj x) := by
  by_cases h : Nonempty (WeightBlocks RD Λ₀ x)
  · obtain ⟨β₀⟩ := h
    let E : (𝒟).action.fam.obj x ≌ FGModuleCat (TensorProductAlgebra k Q Λ β₀.1)ᵐᵒᵖ :=
      blockwiseFiniteEquivalence β₀
        fun β : WeightBlocks RD Λ₀ x => (TensorProductAlgebra k Q Λ β.1)ᵐᵒᵖ
    refine ⟨⟨PUnit, fun _ => ⊤, fun _ => inferInstance,
      fun b b' hb => (hb (Subsingleton.elim _ _)).elim,
      fun M => ⟨{PUnit.unit}, fun _ => M, fun _ => trivial, ⟨?_⟩⟩,
      fun _ => ⟨(TensorProductAlgebra k Q Λ β₀.1)ᵐᵒᵖ, inferInstance, inferInstance,
        tensorProductAlgebra_op_finite Λ hR _, ⟨(ObjectProperty.topEquivalence _).trans E⟩⟩⟩,
      fun L hL => ?_⟩
    · have : Unique (({PUnit.unit} : Finset PUnit) : Type _) :=
        ⟨⟨⟨PUnit.unit, Finset.mem_singleton_self _⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
      exact (coproductUniqueIso fun _ => M).symm
    have := isNoetherianRing_tensorProductAlgebra_op Λ hR β₀.1
    have hE : Simple (E.functor.obj L) := (simple_map_iff E.functor
      (fun {_ Y} _ _ => ⟨E.inverse.obj Y, ⟨E.counitIso.app Y⟩⟩) L).2 hL
    have hM : Simple (L.obj β₀) := (simple_map_iff (moduleFinite _).ι
      (fun f hf => exists_fg_of_mono f hf) (E.functor.obj L)).2 hE
    have := (simple_iff_isSimpleModule' _).1 hM
    refine (finrank_eq_one_iff_of_nonzero' (𝟙 L) (id_nonzero L)).2 fun w => ?_
    obtain ⟨c, hc⟩ := exists_scalar_of_isSimpleModule_op Λ hR β₀.1 (L.obj β₀) (w.hom β₀)
    refine ⟨c, ObjectProperty.hom_ext _ (funext fun β => ?_)⟩
    obtain rfl : β = β₀ := Subsingleton.elim _ _
    exact ModuleCat.hom_ext (LinearMap.ext fun v => (hc v).symm)
  · have : IsEmpty (WeightBlocks RD Λ₀ x) := not_nonempty_iff.1 h
    have h0 : ∀ M : (𝒟).action.fam.obj x, IsZero M := fun M =>
      (isZero_fullSubcategory_iff _).2 (isZero_pi_of_isEmpty M.obj)
    refine ⟨⟨PEmpty, fun _ => ⊤, fun b => b.elim, fun b => b.elim,
      fun M => ⟨∅, fun b => b.1.elim, fun b => b.1.elim, ⟨(h0 M).iso ?_⟩⟩, fun b => b.elim⟩,
      fun L hL => absurd (h0 L) (Simple.not_isZero L)⟩
    exact h0 _

/-- `websterTPCData_isTensorProductCategorification` with the linear independence of the simple
roots, used to construct `websterTPCData`, as an instance. -/
theorem websterTPCData_isTensorProductCategorification_of_linearIndependent [Finite I]
    (hXR : (projectiveRootDatum RD).IsXRegular) :
    (𝒟).IsTensorProductCategorification
      (classicalTensor (powerFactorWeight RD (fun a => Λ a.1 a.2) Λw (websterPowerPair Λ Λw hΛ)))
      (fun a => factorF _ a.1 a.2) (fun a => factorE _ hXR a.1 a.2) where
  dotLocallyNilpotent := blackModuleFiniteAction_dotLocallyNilpotent _ _ _ _
  finiteBlocks := websterTPCData_finiteBlocks Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum
  totalWeight_label := websterWeightStratification_totalWeight Q Λ hR RD Λw hsum hQ
  isZero_grAction := websterTPCData_isZero_grAction Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum
  vacuum := ⟨websterTPCData_vacuum Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum⟩
  k0 := websterTPCData_k0 Λ hR hQ Λw hlead hdeg hΛ hN hwf hXR hsum
  filtration_E := websterTPCData_filtration_E Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum
  filtration_F := websterTPCData_filtration_F Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum

omit [Fact (LinearIndependent ℤ RD.iX)] in
/-- **Webster's tensor product categorification** (Webster, arXiv:1309.3796v3, Corollary 5.27):
the categorical action on finitely generated `T^λ`-modules with the standard stratifications of
Corollary 5.22 (`websterTPCData`) is a tensor product categorification of
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` in the sense of Losev–Webster, arXiv:1303.1336v3, §3.2
(`TPCData.IsTensorProductCategorification`), with `ⱼE_i` acting on `K⁰` by `Fᵢ` on the `j`-th
factor and `ⱼF_i` by `Eᵢ` (library weight convention, the negative of Losev–Webster's).

Hypotheses: a field `k`; Rouquier parameters `Q` (`hR`) with `KLRSymm Q` (`hQ`), whose
leading coefficients are units (`hlead`) and degrees are `-⟨α_i^∨, α_j⟩` (`hdeg`); cyclotomic
weights `⟨α_i^∨, Λw_j⟩ = λ_j(i)` (`hΛ`) with `Λ₀ = Σ_j Λw_j` (`hsum`); the presentation
`P` of the cyclotomic cover with negligible cover relations (`hN`) and well-founded domain
(`hwf`); finitely many colours (`[Finite I]`, with any decidable equality, used by the
classical tensor product); and `X`-regularity of the root datum (`hXR`).

`hXR` is a route hypothesis, inherited from Kang–Kashiwara's integral isomorphism
`projectiveIntegralEquiv` through the `K⁰` clause (`websterTPCData_k0`); it implies that the
simple roots are linearly independent (`linearIndependent_iX_of_isXRegular`), which the
construction of `websterTPCData` uses so that each weight has at most one block. Dependent
simple roots, with several blocks merged in one weight space, are a future extension. -/
theorem websterTPCData_isTensorProductCategorification [Finite I] [DecidableEq I]
    (hXR : (projectiveRootDatum RD).IsXRegular) :
    haveI : Fact (LinearIndependent ℤ RD.iX) := ⟨linearIndependent_iX_of_isXRegular RD hXR⟩
    (𝒟).IsTensorProductCategorification
      (classicalTensor (powerFactorWeight RD (fun a => Λ a.1 a.2) Λw (websterPowerPair Λ Λw hΛ)))
      (fun a => factorF _ a.1 a.2) (fun a => factorE _ hXR a.1 a.2) := by
  have : Fact (LinearIndependent ℤ RD.iX) := ⟨linearIndependent_iX_of_isXRegular RD hXR⟩
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  exact websterTPCData_isTensorProductCategorification_of_linearIndependent Λ hR hQ Λw hlead hdeg
    hΛ hN hwf hsum hXR

end Webster

end Categorification.TensorProductCategorification
