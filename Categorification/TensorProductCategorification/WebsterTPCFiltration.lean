/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratumFiltration
import Categorification.TensorProductCategorification.WebsterWeightStandardization
import Categorification.TensorProductCategorification.WebsterStratumBump

/-!
# TPC3 for Webster's tensor product categorification

Losev–Webster, arXiv:1303.1336v3, §3.2, TPC3, for `websterTPCData` (B. Webster,
arXiv:1309.3796v3, Corollary 5.27 with Proposition 5.5): for a standardization `Δ_ξ M` of
weight `x`, `E_i Δ_ξ M` has a filtration whose subquotients are the standardizations
`Δ_{bump ξ j i}(ⱼE_i M)`, `j = 1, …, ℓ`, in some order (`websterTPCData_filtration_E`). Here
`E_i` is the functor of the categorical action that adds a black strand `i` (induction), which
is Webster's `F_i`; its filtration is the `F`-part of Webster's Proposition 5.5.

The proof identifies, through the equivalences of `websterTPCData`, `Δ_ξ M` with the flip of
`N ⊗_B S^L_α` (`nonempty_websterWeightStandardizationBlockIso`), `F_i` of it with the flip of
`Fᵢ(N ⊗_B S^L_α)` (`blackModEBlockFlipIso`), and the `Δ_{bump ξ j i}(ⱼF_i M)` with the flips of
the `ⱼFᵢ N ⊗_{B'} S^L_{α'}` (`nonempty_rootTupleCornerEquivalence_E`), and applies Webster's
Proposition 5.5 (`exists_perm_hasFiltrationList_of_stratum`).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits Stendhal StendhalAlgebra KLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction DoubleDiagram KL3.Diagram StringDiagrams TwoRep InductionAlong

open scoped Classical

attribute [local instance] CategoricalAction.abelianObj

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe w u₁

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

/-- `exists_perm_hasFiltrationList_of_stratum` in the weight spaces of
`blackModuleFiniteAction`, with their abelian structures. -/
theorem exists_perm_hasFiltrationList_of_stratum_action
    (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ)) {x : X} (i : I)
    (β₀ : WeightBlocks RD Λ₀ x)
    (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0) (hb : blockPrefix b (ℓ + 1) = β₀.1)
    (hα : RootNonViolated (ν := β₀.1) (blockRoot b))
    (b' : Fin ℓ → Fin (ℓ + 1) → Multiset I) (h0 : ∀ κ, leftBlock b = leftBlock (b' κ))
    (hr : ∀ κ r, r ≠ κ → rightBlock b r = rightBlock (b' κ) r)
    (hκ : ∀ κ, {i} + rightBlock b κ = rightBlock (b' κ) κ)
    (hb' : ∀ κ, blockPrefix (b' κ) (ℓ + 1) = ({i} : Multiset I) + β₀.1)
    (hα' : ∀ κ, RootNonViolated (ν := ({i} : Multiset I) + β₀.1) (blockRoot (b' κ)))
    (N : FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b)
      (orthogonalIdempotents_loadingIdem Q Λ)))
    (W : (blackModuleFiniteAction hN hwf hQ hΛ₀).fam.obj (x + RD.iX i))
    (hW : Nonempty (W.obj (blockSucc RD Λ₀ i rfl β₀) ≅ flipModule Q Λ (({i} : Multiset I) + β₀.1)
      (ModuleCat.of _ (Ind (LeftStandardization Q Λ b hb hα
        (ModuleVia (stratumCornerBlockEquiv hQ b hb0 (orthogonalIdempotents_loadingIdem Q Λ))
          N.obj))
        (appendBlackNU (Q := Q) (Λ := Λ) i β₀.1)))))
    (g : Fin ℓ → (blackModuleFiniteAction hN hwf hQ hΛ₀).fam.obj (x + RD.iX i))
    (hg : ∀ κ, Nonempty ((g κ).obj (blockSucc RD Λ₀ i rfl β₀) ≅
      flipModule Q Λ (({i} : Multiset I) + β₀.1) (ModuleCat.of _
        (LeftStandardization Q Λ (b' κ) (hb' κ) (hα' κ)
          (BlockBlackInd Q Λ i κ (h0 κ) (hr κ) (hκ κ)
            (ModuleVia (stratumCornerBlockEquiv hQ b hb0
              (orthogonalIdempotents_loadingIdem Q Λ)) N.obj)))))) :
    ∃ l : List ((blackModuleFiniteAction hN hwf hQ hΛ₀).fam.obj (x + RD.iX i)),
      l.Perm (List.ofFn g) ∧ HasFiltrationList l W :=
  exists_perm_hasFiltrationList_of_stratum hR hQ i β₀ b hb0 hb hα b' h0 hr hκ hb' hα' N
    (hab := CategoricalAction.abelianObj (blackModuleFiniteAction hN hwf hQ hΛ₀) (x + RD.iX i))
    W hW g hg

/-- **TPC3 for `E_i` for Webster's tensor product categorification** (Losev–Webster,
arXiv:1303.1336v3, §3.2; Webster, arXiv:1309.3796v3, Corollary 5.27 with the `F`-part of
Proposition 5.5, `E_i` adding a black strand being Webster's `F_i`): for `M` in the stratum `ξ`
of weight `x`, `E_i Δ_ξ M` has a filtration whose subquotients are the `Δ_{bump ξ j i}(ⱼE_i M)`,
`j : Fin ℓ`, in some order. This is the field `filtration_E` of
`IsTensorProductCategorification` for `websterTPCData`, with its hypotheses. -/
theorem websterTPCData_filtration_E (x : X) (ξ : RootTuple I ℓ)
    (hξ : RootTuple.totalWeight RD (-Λw) ξ = x) (i : I) (M : ((𝒟).stratification x).Sub ξ) :
    ∃ l : List ((𝒟).action.fam.obj (x + RD.iX i)),
      l.Perm (List.ofFn fun j =>
        (𝒟).standardize (x + RD.iX i) (RootTuple.bump ξ j i) ((𝒟).grE x ξ hξ j i M)) ∧
      HasFiltrationList l (((𝒟).action.fam.E i rfl).obj.obj ((𝒟).standardize x ξ M)) := by
  have := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  have := fun β : WeightBlocks RD Λ₀ (x + RD.iX i) =>
    isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  -- the block of `x`
  have hne : Nonempty (WeightBlocks RD Λ₀ x) :=
    ⟨⟨_, (blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum ξ).trans hξ⟩⟩
  have hν : hne.some.1 = blockPrefix (rootTupleBlocks ξ) (ℓ + 1) :=
    congrArg Subtype.val (Subsingleton.elim hne.some
      ⟨_, (blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum ξ).trans hξ⟩)
  have hα : RootNonViolated (ν := hne.some.1) (blockRoot (rootTupleBlocks ξ)) := by
    rw [hν]
    exact rootNonViolated_of_zero _ rfl
  -- the object of the weight space of the `g^{⊕ℓ}`-action
  let Z := ((𝒟).grEquiv x ξ hξ).functor.obj M
  let N := (rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ ξ).inverse.obj Z
  let Top := (𝒟).standardize x ξ (((𝒟).grEquiv x ξ hξ).inverse.obj Z)
  have eTop : (𝒟).standardize x ξ M ≅ Top :=
    (((𝒟).stratification x).Δ ξ ⋙ ObjectProperty.ι _).mapIso
      (((𝒟).grEquiv x ξ hξ).unitIso.app M)
  obtain ⟨eT⟩ := nonempty_websterWeightStandardizationBlockIso Λ hR hQ Λw hlead hdeg hΛ
    (websterWeightStratification Q Λ hR RD Λ₀ x hQ) hne.some
    (dite_eq_left_of_eq_true (eq_true hne)) ξ hν hne.some rfl hν.symm hα Z
  have hW : Nonempty ((((𝒟).action.fam.E i rfl).obj.obj Top).obj
      (blockSucc RD Λ₀ i rfl hne.some) ≅ flipModule Q Λ (({i} : Multiset I) + hne.some.1)
        (ModuleCat.of _ (Ind (LeftStandardization Q Λ (rootTupleBlocks ξ) hν.symm hα
          (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks ξ) rfl
            (orthogonalIdempotents_loadingIdem Q Λ)) N.obj))
          (appendBlackNU (Q := Q) (Λ := Λ) i hne.some.1)))) :=
    ⟨blackModEBlockFlipIso Q Λ RD Λ₀ i hne.some Top.obj _ eT⟩
  -- the blocks of `bump ξ κ i`
  have hb' : ∀ κ, blockPrefix (rootTupleBlocks (RootTuple.bump ξ κ i)) (ℓ + 1) =
      ({i} : Multiset I) + hne.some.1 := fun κ => by
    rw [blockPrefix_rootTupleBlocks_bump, hν]
  have hα' : ∀ κ, RootNonViolated (ν := ({i} : Multiset I) + hne.some.1)
      (blockRoot (rootTupleBlocks (RootTuple.bump ξ κ i))) := fun κ => by
    rw [← hb' κ]
    exact rootNonViolated_of_zero _ rfl
  -- the block of `x + i_X`
  have hne' : Nonempty (WeightBlocks RD Λ₀ (x + RD.iX i)) := ⟨blockSucc RD Λ₀ i rfl hne.some⟩
  have hδ : hne'.some = blockSucc RD Λ₀ i rfl hne.some := Subsingleton.elim _ _
  have hg : ∀ κ, Nonempty (((𝒟).standardize (x + RD.iX i) (RootTuple.bump ξ κ i)
      ((𝒟).grE x ξ hξ κ i M)).obj (blockSucc RD Λ₀ i rfl hne.some) ≅
      flipModule Q Λ (({i} : Multiset I) + hne.some.1) (ModuleCat.of _
        (LeftStandardization Q Λ (rootTupleBlocks (RootTuple.bump ξ κ i)) (hb' κ) (hα' κ)
          (BlockBlackInd Q Λ i κ (leftBlock_rootTupleBlocks_bump ξ κ i)
            (rightBlock_rootTupleBlocks_bump_of_ne ξ κ i)
            (rightBlock_rootTupleBlocks_bump_self ξ κ i)
            (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks ξ) rfl
              (orthogonalIdempotents_loadingIdem Q Λ)) N.obj))))) := fun κ => by
    have hw := (RootTuple.weight_bump RD (-Λw) ξ κ i).symm
    obtain ⟨eg⟩ := nonempty_websterWeightStandardizationBlockIso Λ hR hQ Λw hlead hdeg hΛ
      (websterWeightStratification Q Λ hR RD Λ₀ (x + RD.iX i) hQ) hne'.some
      (dite_eq_left_of_eq_true (eq_true hne')) (RootTuple.bump ξ κ i)
      ((congrArg Subtype.val hδ).trans (hb' κ).symm) _ hδ (hb' κ) (hα' κ)
      (((𝒟).grAction.fam.E (κ, i) hw).obj.obj Z)
    have hB := nonempty_rootTupleCornerEquivalence_E Λ hR hQ Λw hlead hdeg hΛ ξ κ i hw
      (((𝒟).grEquiv x ξ hξ).functor.obj M)
    exact hB.map fun eB => eg ≪≫ (ModuleCat.restrictScalars (tensorFlipRingEquiv (Q := Q) (Λ := Λ)
      (({i} : Multiset I) + hne.some.1)).symm.toRingHom).mapIso
      (leftStandardizationCongr _ _ ((moduleViaCongr _ (fgIsoLinearEquiv eB)).trans
        (moduleViaRestrictLinearEquiv _ _)))
  obtain ⟨l, hl, hF⟩ := exists_perm_hasFiltrationList_of_stratum_action Λ hR hQ hN hwf
    (pair_iY_of_sum_eq Λ Λw hΛ hsum) i hne.some (rootTupleBlocks ξ) rfl hν.symm hα
    (fun κ => rootTupleBlocks (RootTuple.bump ξ κ i))
    (fun κ => leftBlock_rootTupleBlocks_bump ξ κ i)
    (fun κ => rightBlock_rootTupleBlocks_bump_of_ne ξ κ i)
    (fun κ => rightBlock_rootTupleBlocks_bump_self ξ κ i) hb' hα' N
    (((𝒟).action.fam.E i rfl).obj.obj Top) hW
    (fun j => (𝒟).standardize (x + RD.iX i) (RootTuple.bump ξ j i) ((𝒟).grE x ξ hξ j i M)) hg
  exact ⟨l, hl, hF.of_iso (((𝒟).action.fam.E i rfl).obj.mapIso eTop.symm)⟩

end Categorification.TensorProductCategorification
