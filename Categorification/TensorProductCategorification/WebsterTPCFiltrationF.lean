/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterTPCFiltration
import Categorification.TensorProductCategorification.WebsterStratumFiltrationF
import Categorification.TensorProductCategorification.WebsterStratumUnbump

/-!
# TPC3 for `F_i` for Webster's tensor product categorification

Losev–Webster, arXiv:1303.1336v3, §3.2, TPC3, for `websterTPCData` (B. Webster,
arXiv:1309.3796v3, Corollary 5.27 with Proposition 5.5): for a standardization `Δ_ξ M` of
weight `x + i_X`, `F_i Δ_ξ M` has a filtration whose subquotients are the standardizations
`Δ_{unbump ξ j i}(ⱼF_i M)`, for the `j` with `ξ_j(i) > 0`, in some order
(`websterTPCData_filtration_F`). Here `F_i` is the functor of the categorical action that
removes a black strand `i` (restriction), which is Webster's `E_i`; its filtration is the
`E`-part of Webster's Proposition 5.5 (`eiFiltration`).

The proof identifies, through the equivalences of `websterTPCData`, `Δ_ξ M` with the flip of
`N ⊗_B S^L_ξ` (`nonempty_websterWeightStandardizationBlockIso`), `F_i` of it with the flip of
`Eᵢ(N ⊗_B S^L_ξ)` (`blackModFBlockFlipIso`), and the `Δ_{unbump ξ j i}(ⱼF_i M)` with the flips of
the `ⱼEᵢ N ⊗_{B'} S^L_{ξ'}` (`nonempty_rootTupleCornerEquivalence_F`), and applies Webster's
Proposition 5.5 (`exists_hasFiltrationList_of_stratum_F`). When the weight `x` has no block,
both sides vanish.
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

/-- `exists_hasFiltrationList_of_stratum_F` in the weight spaces of
`blackModuleFiniteAction`, with their abelian structures. -/
theorem exists_hasFiltrationList_of_stratum_F_action
    (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ)) {x : X} (i : I)
    (β₀ : WeightBlocks RD Λ₀ x)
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
    (W : (blackModuleFiniteAction hN hwf hQ hΛ₀).fam.obj x)
    (hW : Nonempty (W.obj β₀ ≅ flipModule Q Λ β₀.1 (ModuleCat.of _
      (BlackRes (Q := Q) (Λ := Λ) i β₀.1
        (LeftStandardization Q Λ b hb hα (ModuleVia (stratumCornerBlockEquiv hQ b hb0
          (orthogonalIdempotents_loadingIdem Q Λ)) N.obj))))))
    (g : {κ : Fin ℓ // i ∈ rightBlock b κ} → (blackModuleFiniteAction hN hwf hQ hΛ₀).fam.obj x)
    (hg : ∀ κ, Nonempty ((g κ).obj β₀ ≅ flipModule Q Λ β₀.1 (ModuleCat.of _
        (LeftStandardization Q Λ (b' κ) (hb' κ) (hα' κ)
          (BlockBlackRes Q Λ i κ.1 (h0 κ) (hr κ) (hκ κ)
            (ModuleVia (stratumCornerBlockEquiv hQ b hb0
              (orthogonalIdempotents_loadingIdem Q Λ)) N.obj)))))) :
    ∃ m : List {κ : Fin ℓ // i ∈ rightBlock b κ}, m.Nodup ∧ (∀ κ, κ ∈ m) ∧
      HasFiltrationList (m.map g) W :=
  exists_hasFiltrationList_of_stratum_F hR hQ i β₀ b hb0 hb hα b' h0 hr hκ hb' hα' N
    (hab := CategoricalAction.abelianObj (blackModuleFiniteAction hN hwf hQ hΛ₀) x) W hW g hg

/-- **TPC3 for `F_i` for Webster's tensor product categorification** (Losev–Webster,
arXiv:1303.1336v3, §3.2; Webster, arXiv:1309.3796v3, Corollary 5.27 with the `E`-part of
Proposition 5.5, `F_i` removing a black strand being Webster's `E_i`): for `M` in the stratum
`ξ` of weight `x + i_X`, `F_i Δ_ξ M` has a filtration whose subquotients are the
`Δ_{unbump ξ j i}(ⱼF_i M)`, for the `j : Fin ℓ` with `ξ_j(i) > 0`, in some order. This is the
field `filtration_F` of `IsTensorProductCategorification` for `websterTPCData`, with its
hypotheses. -/
theorem websterTPCData_filtration_F (x : X) (ξ : RootTuple I ℓ) (i : I)
    (hξ : RootTuple.totalWeight RD (-Λw) ξ = x + RD.iX i)
    (M : ((𝒟).stratification (x + RD.iX i)).Sub ξ) :
    ∃ l : List ((𝒟).action.fam.obj x),
      l.Perm (List.ofFn fun j => if h : 0 < ξ j i then
          some ((𝒟).standardize x (RootTuple.unbump ξ j i) ((𝒟).grF x ξ j i hξ h M))
        else none).reduceOption ∧
      HasFiltrationList l (((𝒟).action.fam.F i rfl).obj.obj
        ((𝒟).standardize (x + RD.iX i) ξ M)) := by
  have := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  have := fun β : WeightBlocks RD Λ₀ (x + RD.iX i) =>
    isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  by_cases hx : Nonempty (WeightBlocks RD Λ₀ x)
  swap
  · -- the weight `x` has no block: both sides vanish
    have : IsEmpty (WeightBlocks RD Λ₀ x) := not_nonempty_iff.1 hx
    refine ⟨[], ?_, .nil ((isZero_fullSubcategory_iff _).2 (isZero_pi_of_isEmpty _))⟩
    rw [List.reduceOption, List.filterMap_eq_nil_iff.2 fun o ho => ?_]
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
    simp only [id]
    split_ifs with h
    · exact (hx ⟨⟨_, (blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum _).trans
        (TPCData.totalWeight_unbump hξ h)⟩⟩).elim
    · rfl
  -- the blocks of `x + i_X` and of `x`
  have hne' : Nonempty (WeightBlocks RD Λ₀ (x + RD.iX i)) :=
    ⟨⟨_, (blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum ξ).trans hξ⟩⟩
  have hν' : hne'.some.1 = blockPrefix (rootTupleBlocks ξ) (ℓ + 1) :=
    congrArg Subtype.val (Subsingleton.elim hne'.some
      ⟨_, (blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum ξ).trans hξ⟩)
  have hsucc : hne'.some = blockSucc RD Λ₀ i rfl hx.some := Subsingleton.elim _ _
  have hb : blockPrefix (rootTupleBlocks ξ) (ℓ + 1) = ({i} : Multiset I) + hx.some.1 :=
    hν'.symm.trans (congrArg Subtype.val hsucc)
  have hα : RootNonViolated (ν := ({i} : Multiset I) + hx.some.1)
      (blockRoot (rootTupleBlocks ξ)) := by
    rw [← hb]
    exact rootNonViolated_of_zero _ rfl
  -- the object of the weight space of the `g^{⊕ℓ}`-action
  let Z := ((𝒟).grEquiv (x + RD.iX i) ξ hξ).functor.obj M
  let N := (rootTupleCornerEquivalence Λ hR hQ Λw hlead hdeg hΛ ξ).inverse.obj Z
  let Top := (𝒟).standardize (x + RD.iX i) ξ (((𝒟).grEquiv (x + RD.iX i) ξ hξ).inverse.obj Z)
  have eTop : (𝒟).standardize (x + RD.iX i) ξ M ≅ Top :=
    (((𝒟).stratification (x + RD.iX i)).Δ ξ ⋙ ObjectProperty.ι _).mapIso
      (((𝒟).grEquiv (x + RD.iX i) ξ hξ).unitIso.app M)
  obtain ⟨eT⟩ := nonempty_websterWeightStandardizationBlockIso Λ hR hQ Λw hlead hdeg hΛ
    (websterWeightStratification Q Λ hR RD Λ₀ (x + RD.iX i) hQ) hne'.some
    (dite_eq_left_of_eq_true (eq_true hne')) ξ hν' (blockSucc RD Λ₀ i rfl hx.some) hsucc hb hα Z
  have hW : Nonempty ((((𝒟).action.fam.F i rfl).obj.obj Top).obj hx.some ≅
      flipModule Q Λ hx.some.1 (ModuleCat.of _ (BlackRes (Q := Q) (Λ := Λ) i hx.some.1
        (LeftStandardization Q Λ (rootTupleBlocks ξ) hb hα
          (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks ξ) rfl
            (orthogonalIdempotents_loadingIdem Q Λ)) N.obj))))) :=
    ⟨blackModFBlockFlipIso Q Λ i RD Λ₀ hx.some Top.obj _ eT⟩
  -- the blocks of `unbump ξ κ i`
  have hP : ∀ j, 0 < ξ j i ↔ i ∈ rightBlock (rootTupleBlocks ξ) j := fun j => by
    rw [rightBlock_rootTupleBlocks, Finsupp.mem_toMultiset, Finsupp.mem_support_iff,
      Nat.pos_iff_ne_zero]
  have hpos : ∀ κ : {κ : Fin ℓ // i ∈ rightBlock (rootTupleBlocks ξ) κ}, 0 < ξ κ.1 i :=
    fun κ => (hP κ.1).2 κ.2
  have h0 : ∀ κ : {κ : Fin ℓ // i ∈ rightBlock (rootTupleBlocks ξ) κ},
      leftBlock (rootTupleBlocks (RootTuple.unbump ξ κ.1 i)) = leftBlock (rootTupleBlocks ξ) :=
    fun _ => rfl
  have hr : ∀ (κ : {κ : Fin ℓ // i ∈ rightBlock (rootTupleBlocks ξ) κ}) r, r ≠ κ.1 →
      rightBlock (rootTupleBlocks (RootTuple.unbump ξ κ.1 i)) r =
        rightBlock (rootTupleBlocks ξ) r := fun κ r hr => by
    rw [rightBlock_rootTupleBlocks, rightBlock_rootTupleBlocks, RootTuple.unbump,
      Function.update_of_ne hr]
  have hκ : ∀ κ : {κ : Fin ℓ // i ∈ rightBlock (rootTupleBlocks ξ) κ},
      {i} + rightBlock (rootTupleBlocks (RootTuple.unbump ξ κ.1 i)) κ.1 =
        rightBlock (rootTupleBlocks ξ) κ.1 := fun κ => by
    rw [rightBlock_rootTupleBlocks_bump_self, RootTuple.bump_unbump (hpos κ)]
  have hb' : ∀ κ : {κ : Fin ℓ // i ∈ rightBlock (rootTupleBlocks ξ) κ},
      blockPrefix (rootTupleBlocks (RootTuple.unbump ξ κ.1 i)) (ℓ + 1) = hx.some.1 :=
    fun κ => by
      have h := blockPrefix_rootTupleBlocks_bump (RootTuple.unbump ξ κ.1 i) κ.1 i
      rw [RootTuple.bump_unbump (hpos κ), hb] at h
      exact (add_left_cancel h).symm
  have hα' : ∀ κ : {κ : Fin ℓ // i ∈ rightBlock (rootTupleBlocks ξ) κ},
      RootNonViolated (ν := hx.some.1)
        (blockRoot (rootTupleBlocks (RootTuple.unbump ξ κ.1 i))) := fun κ => by
    rw [← hb' κ]
    exact rootNonViolated_of_zero _ rfl
  have hg : ∀ κ : {κ : Fin ℓ // i ∈ rightBlock (rootTupleBlocks ξ) κ},
      Nonempty (((𝒟).standardize x (RootTuple.unbump ξ κ.1 i)
        ((𝒟).grF x ξ κ.1 i hξ (hpos κ) M)).obj hx.some ≅
      flipModule Q Λ hx.some.1 (ModuleCat.of _
        (LeftStandardization Q Λ (rootTupleBlocks (RootTuple.unbump ξ κ.1 i)) (hb' κ) (hα' κ)
          (BlockBlackRes Q Λ i κ.1 (h0 κ) (hr κ) (hκ κ)
            (ModuleVia (stratumCornerBlockEquiv hQ (rootTupleBlocks ξ) rfl
              (orthogonalIdempotents_loadingIdem Q Λ)) N.obj))))) := fun κ => by
    have hw : RootTuple.weight RD (-Λw) (RootTuple.unbump ξ κ.1 i) + (RD.power ℓ).iX (κ.1, i) =
        RootTuple.weight RD (-Λw) ξ :=
      (RootTuple.weight_bump RD (-Λw) _ κ.1 i).symm.trans
        (congrArg (RootTuple.weight RD (-Λw)) (RootTuple.bump_unbump (hpos κ)))
    obtain ⟨eg⟩ := nonempty_websterWeightStandardizationBlockIso Λ hR hQ Λw hlead hdeg hΛ
      (websterWeightStratification Q Λ hR RD Λ₀ x hQ) hx.some
      (dite_eq_left_of_eq_true (eq_true hx)) (RootTuple.unbump ξ κ.1 i) (hb' κ).symm hx.some rfl
      (hb' κ) (hα' κ) (((𝒟).grAction.fam.F (κ.1, i) hw).obj.obj Z)
    have hB := nonempty_rootTupleCornerEquivalence_F Λ hR hQ Λw hlead hdeg hΛ
      (RootTuple.unbump ξ κ.1 i) ξ κ.1 i (RootTuple.bump_unbump (hpos κ)) (h0 κ) (hr κ) (hκ κ)
      hw (((𝒟).grEquiv (x + RD.iX i) ξ hξ).functor.obj M)
    exact hB.map fun eB => eg ≪≫ (ModuleCat.restrictScalars (tensorFlipRingEquiv (Q := Q)
      (Λ := Λ) hx.some.1).symm.toRingHom).mapIso
      (leftStandardizationCongr _ _ ((moduleViaCongr _ (fgIsoLinearEquiv eB)).trans
        (moduleViaRestrictLinearEquiv _ _)))
  obtain ⟨m, hnd, hall, hF⟩ := exists_hasFiltrationList_of_stratum_F_action Λ hR hQ hN hwf
    (pair_iY_of_sum_eq Λ Λw hΛ hsum) i hx.some (rootTupleBlocks ξ) rfl hb hα
    (fun κ => rootTupleBlocks (RootTuple.unbump ξ κ.1 i)) h0 hr hκ hb' hα' N
    (((𝒟).action.fam.F i rfl).obj.obj Top) hW
    (fun κ => (𝒟).standardize x (RootTuple.unbump ξ κ.1 i) ((𝒟).grF x ξ κ.1 i hξ (hpos κ) M))
    hg
  exact ⟨_, perm_map_reduceOption_ofFn (fun j => 0 < ξ j i)
      (fun j => i ∈ rightBlock (rootTupleBlocks ξ) j) hP
      (fun j h => (𝒟).standardize x (RootTuple.unbump ξ j i) ((𝒟).grF x ξ j i hξ h M)) hnd hall,
    hF.of_iso (((𝒟).action.fam.F i rfl).obj.mapIso eTop.symm)⟩

end Categorification.TensorProductCategorification
