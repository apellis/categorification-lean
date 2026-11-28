/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.PowerCyclotomicFiniteAction
import Categorification.TensorProductCategorification.Definition

/-!
# Webster's tensor product categorification

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Corollaries 5.22 and 5.27, assembled as the data of a tensor product categorification
(I. Losev, B. Webster, arXiv:1303.1336v3, §3.2, TPC1 and the first part of TPC2): `TPCData` for
Webster's action on finitely generated `T^λ`-modules.

* The categorical `g`-action is `blackModuleFiniteAction`.
* The labelling of the simple objects of a weight space and its standard stratification are
  `websterWeightStratification` (Corollary 5.22).
* The categorical `g^{⊕ℓ}`-action is the cyclotomic action on finitely generated modules
  `powerCyclotomicFiniteAction`, with cyclotomic polynomials `X^{λ_j(i)}` and highest weights
  `Λw`, where `⟨α_i^∨, Λw_j⟩ = λ_j(i)`; the highest weights of `TPCData` are `ν = -Λw`
  (library convention, `blockWeight_power`).
* The stratum `C_α` of a root tuple `α` (`α_r` the black strands between `λ_r` and `λ_{r+1}`,
  `countTuple`) is the weight space of weight `RootTuple.weight RD ν α` of the `g^{⊕ℓ}`-action
  (Corollary 5.27): for the blocks `rootTupleBlocks α` (no black strand left of `λ_1`, the strands
  of `α_r` right of `λ_r`), the stratum is finitely generated modules over the corner of the
  stratum `blockRoot (rootTupleBlocks α)`, and `stratumPowerFiniteActionEquivalence` identifies
  them with the weight space. A root tuple that labels no simple module has a zero stratum, and
  the weight space of the `g^{⊕ℓ}`-action is then zero as well
  (`StandardStratification.isZero_sub_of_forall_ne`).

The hypothesis `[Fact (LinearIndependent ℤ RD.iX)]` (linearly independent simple roots) is used by
this route only (it makes the block of a weight unique); it is not a hypothesis of Webster's or
Losev–Webster's statements.

## Main definitions and results

* `equivalenceOfForallIsZero`: two categories all of whose objects are zero are equivalent.
* `StandardStratification.isZero_sub_of_forall_ne`: the stratum at a point labelling no simple
  object is zero.
* `rootTupleBlocks`: the blocks of a root tuple.
* `websterTupleStratumEquivalence`: the stratum of `α` in `websterTupleStratification` is the
  weight space of `α` of `powerCyclotomicFiniteAction`.
* `websterTPCData`: Webster's tensor product categorification data.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits Stendhal StendhalAlgebra KLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction ZeroObject DoubleDiagram KL3.Diagram StringDiagrams TwoRep

universe w v u v' u'

/-! ### Categories all of whose objects are zero -/

section Zero

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Two categories all of whose objects are zero are equivalent**, given an object of each. -/
def equivalenceOfForallIsZero (hC : ∀ X : C, IsZero X) (hD : ∀ Y : D, IsZero Y) (X₀ : C)
    (Y₀ : D) : C ≌ D where
  functor := (Functor.const C).obj Y₀
  inverse := (Functor.const D).obj X₀
  unitIso := NatIso.ofComponents (fun X => (hC X).iso (hC X₀)) fun _ => (hC _).eq_of_src _ _
  counitIso := NatIso.ofComponents (fun Y => (hD Y₀).iso (hD Y)) fun _ => (hD _).eq_of_src _ _
  functor_unitIso_comp _ := (hD _).eq_of_src _ _

end Zero

/-! ### Strata at points that label no simple object -/

section Stratum

variable {C : Type u} [Category.{v} C] [Abelian C] {Ξ : Type w} [PartialOrder Ξ]
  {σ : SimpleLabelling C Ξ} [∀ ξ, (σ.le ξ).IsSerreClass] [∀ ξ, (σ.ltIn ξ).IsSerreClass]

omit [∀ ξ, (σ.le ξ).IsSerreClass] [∀ ξ, (σ.ltIn ξ).IsSerreClass] in
/-- At a point `ξ` that is the label of no simple object, `C_{<ξ}` is all of `C_{≤ξ}`. -/
theorem SimpleLabelling.ltIn_of_forall_ne {ξ : Ξ} (h : ∀ l, σ.ρ l ≠ ξ)
    (X : (σ.le ξ).FullSubcategory) : σ.ltIn ξ X := by
  intro L hL
  obtain ⟨l, hl, i⟩ := X.2 L hL
  exact ⟨l, lt_of_le_of_ne hl (h l), i⟩

/-- **The stratum at a point that labels no simple object is zero**: `π_ξ` inverts the zero
endomorphism of every object of `C_{≤ξ} = C_{<ξ}`, which factors through a zero object, and `π_ξ`
(a right adjoint) sends zero objects to terminal objects. -/
theorem StandardStratification.isZero_sub_of_forall_ne
    (S : StandardStratification.{w, v, u, v', u'} σ) {ξ : Ξ} [HasZeroMorphisms (S.Sub ξ)]
    (h : ∀ l, σ.ρ l ≠ ξ) (Y : S.Sub ξ) : IsZero Y := by
  have := S.isLocalization ξ
  have : (S.π ξ).EssSurj := Localization.essSurj _ (σ.ltIn ξ).isoModSerre
  have := (S.adj ξ).rightAdjoint_preservesLimits
  set X := (S.π ξ).objPreimage Y
  have hZ : IsZero (0 : (σ.le ξ).FullSubcategory) := isZero_zero _
  have hT : IsTerminal ((S.π ξ).obj 0) := IsTerminal.isTerminalObj _ _ hZ.isTerminal
  have hX : σ.ltIn ξ X := SimpleLabelling.ltIn_of_forall_ne h X
  have : IsIso ((S.π ξ).map (0 : X ⟶ X)) :=
    Localization.inverts (S.π ξ) (σ.ltIn ξ).isoModSerre _
      (((σ.ltIn ξ).isoModSerre_zero_iff X X).2 ⟨hX, hX⟩)
  have h0 : (0 : X ⟶ X) = hZ.from_ X ≫ hZ.to_ X := by
    rw [hZ.eq_zero_of_src (hZ.to_ X), comp_zero]
  have hid : 𝟙 ((S.π ξ).obj X) = 0 := by
    rw [← cancel_mono ((S.π ξ).map (0 : X ⟶ X)), h0, Functor.map_comp, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact hT.hom_ext _ _
  exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 hid) ((S.π ξ).objObjPreimageIso Y).symm

end Stratum

/-- **Equal stratified labellings have equivalent strata**: the identity, along `S = S'`. -/
def StratifiedLabelling.subEquivOfEq {C : Type u} [Category.{v} C] [Abelian C] {Ξ : Type w}
    [PartialOrder Ξ] {S S' : StratifiedLabelling C Ξ} (h : S = S') (ξ : Ξ) :
    S.stratification.Sub ξ ≌ S'.stratification.Sub ξ := by
  subst h
  exact CategoryTheory.Equivalence.refl

/-! ### The blocks of a root tuple -/

section Blocks

variable {I : Type} [DecidableEq I] {ℓ : ℕ}

/-- **The blocks of a root tuple** `α`: no black strand left of `λ_1`, and the black strands of
`α_r` between `λ_r` and `λ_{r+1}`. -/
def rootTupleBlocks (α : RootTuple I ℓ) : Fin (ℓ + 1) → Multiset I :=
  Fin.cons 0 fun r => Finsupp.toMultiset (α r)

omit [DecidableEq I] in
@[simp] theorem rootTupleBlocks_zero (α : RootTuple I ℓ) : rootTupleBlocks α 0 = 0 := rfl

omit [DecidableEq I] in
/-- The block right of `λ_r` is `α_r`. -/
theorem rightBlock_rootTupleBlocks (α : RootTuple I ℓ) (r : Fin ℓ) :
    rightBlock (rootTupleBlocks α) r = Finsupp.toMultiset (α r) := rfl

/-- The black strands left of `λ_{k+1}` are the partial sum `α_1 + ⋯ + α_k`. -/
theorem toFinsupp_blockPrefix_rootTupleBlocks (α : RootTuple I ℓ) (k : Fin (ℓ + 1)) :
    Multiset.toFinsupp (blockPrefix (rootTupleBlocks α) (k + 1)) = RootTuple.partialSums α k := by
  induction k using Fin.induction with
  | zero =>
    rw [Fin.val_zero, zero_add, blockPrefix_succ _ (Nat.succ_pos ℓ), blockPrefix_zero]
    simp [rootTupleBlocks, RootTuple.partialSums]
  | succ j ih =>
    have ih' : Multiset.toFinsupp (blockPrefix (rootTupleBlocks α) (j + 1)) =
        RootTuple.partialSums α j.castSucc := ih
    rw [Fin.val_succ, blockPrefix_succ _ (by omega), Multiset.toFinsupp_add, ih',
      RootTuple.partialSums, Fin.partialSum_succ, ← RootTuple.partialSums]
    congr 1
    exact Finsupp.toMultiset_toFinsupp (α j)

/-- The count of `i` left of `λ_{k+1}`. -/
theorem count_blockPrefix_rootTupleBlocks (α : RootTuple I ℓ) (k : Fin (ℓ + 1)) (i : I) :
    (blockPrefix (rootTupleBlocks α) (k + 1)).count i = RootTuple.partialSums α k i := by
  rw [← toFinsupp_blockPrefix_rootTupleBlocks, Multiset.toFinsupp_apply]

omit [DecidableEq I] in
/-- All the black strands of the blocks of `α`. -/
theorem blockPrefix_rootTupleBlocks (α : RootTuple I ℓ) :
    blockPrefix (rootTupleBlocks α) (ℓ + 1) = ∑ r, Finsupp.toMultiset (α r) := by
  rw [blockPrefix_of_le _ le_rfl, Fin.sum_univ_succ]
  simp [rootTupleBlocks]

/-- The black counts of the blocks of `α` have partial sums those of `α`. -/
theorem blackPartialCount_blockRoot_rootTupleBlocks (α : RootTuple I ℓ) (k : Fin (ℓ + 1))
    (i : I) :
    blackPartialCount (blockPrefix (rootTupleBlocks α) (ℓ + 1)) (blockRoot (rootTupleBlocks α))
      k i = RootTuple.partialSums α k i := by
  unfold blackPartialCount blockRoot
  split_ifs with h0 hl
  · obtain rfl : k = 0 := Fin.ext h0
    simp [RootTuple.partialSums]
  · exact count_blockPrefix_rootTupleBlocks α k i
  · have hk : k = Fin.last ℓ := Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
    subst hk
    exact count_blockPrefix_rootTupleBlocks α (Fin.last ℓ) i

/-- The black counts of the blocks of `α` satisfy `IsCountLabel`. -/
theorem isCountLabel_blockRoot_rootTupleBlocks (α : RootTuple I ℓ) :
    IsCountLabel (blockPrefix (rootTupleBlocks α) (ℓ + 1)) (blockRoot (rootTupleBlocks α)) :=
  ⟨fun r r' i h => Multiset.count_le_of_le i (blockPrefix_mono _ (by
      have := Fin.le_def.1 h; omega)),
    fun r i => Multiset.count_le_of_le i (blockPrefix_mono _ (by have := r.2; omega))⟩

/-- **The root tuple of the black counts of the blocks of `α` is `α`.** -/
theorem countTuple_blockRoot_rootTupleBlocks (α : RootTuple I ℓ) :
    countTuple (blockPrefix (rootTupleBlocks α) (ℓ + 1)) (blockRoot (rootTupleBlocks α)) = α :=
  RootTuple.partialSums_injective (funext fun k => Finsupp.ext fun i =>
    (partialSums_countTuple_apply (isCountLabel_blockRoot_rootTupleBlocks α) k i).trans
      (blackPartialCount_blockRoot_rootTupleBlocks α k i))

/-- **Black counts with root tuple `α` and no black strand left of `λ_1` are the black counts of
the blocks of `α`.** -/
theorem eq_blockRoot_of_countTuple_eq {α : RootTuple I ℓ} {P : Fin ℓ → I → ℕ}
    (hP : IsCountLabel (blockPrefix (rootTupleBlocks α) (ℓ + 1)) P)
    (h0 : ∀ r : Fin ℓ, r.val = 0 → ∀ i, P r i = 0)
    (h : countTuple (blockPrefix (rootTupleBlocks α) (ℓ + 1)) P = α) :
    P = blockRoot (rootTupleBlocks α) := by
  funext r i
  by_cases hr : r.val = 0
  · rw [h0 r hr i, blockRoot]
    have := count_blockPrefix_rootTupleBlocks α 0 i
    rw [Fin.val_zero] at this
    rw [hr, this]
    simp [RootTuple.partialSums]
  · have := partialSums_countTuple_apply hP r.castSucc i
    rw [h, ← blackPartialCount_blockRoot_rootTupleBlocks α r.castSucc i] at this
    simpa [blackPartialCount, hr] using this.symm

/-- The cyclotomic weight of the blocks right of the red strands is the weight of `α`. -/
theorem blockWeight_power_rootTupleBlocks {C : CartanDatum I} {X Y : Type v} [AddCommGroup X]
    [AddCommGroup Y] (RD : WeightDatum C X Y) (Λw : Fin ℓ → X) (α : RootTuple I ℓ) :
    blockWeight (RD.power ℓ) Λw (assemble (rightBlock (rootTupleBlocks α))) =
      RootTuple.weight RD (-Λw) α := by
  rw [blockWeight_power]
  congr 1
  exact copyCounts_ofRootTuple α

omit [DecidableEq I] in
/-- `Σ_{i ∈ μ} i_X = Σ_i μ(i) i_X`. -/
theorem sum_map_toMultiset {X : Type*} [AddCommGroup X] (g : I → X) (f : I →₀ ℕ) :
    ((Finsupp.toMultiset f).map g).sum = f.sum fun i m => m • g i := by
  rw [Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun a (n : ℕ) => n • a) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]

omit [DecidableEq I] in
/-- **The weight of the blocks of `α`** for the highest weight `Λ₀ = Σ_j Λw_j` is the total
weight of `α` for the highest weights `ν = -Λw`. -/
theorem blockWeight_blockPrefix_rootTupleBlocks {C : CartanDatum I} {X Y : Type v}
    [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y) (Λw : Fin ℓ → X) {Λ₀ : X}
    (hsum : ∑ j, Λw j = Λ₀) (α : RootTuple I ℓ) :
    blockWeight RD Λ₀ (blockPrefix (rootTupleBlocks α) (ℓ + 1)) =
      RootTuple.totalWeight RD (-Λw) α := by
  have h : ((∑ r, Finsupp.toMultiset (α r)).map RD.iX).sum =
      ∑ r, ((Finsupp.toMultiset (α r)).map RD.iX).sum :=
    map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom RD.iX)) _ _
  rw [blockPrefix_rootTupleBlocks, blockWeight, RootTuple.totalWeight, h]
  simp only [sum_map_toMultiset, RootTuple.weight, Pi.neg_apply,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum]
  abel

end Blocks

/-! ### Equivalences along equal indices -/

/-- Members of a family of categories at equal indices are equivalent. -/
def equivalenceOfIndexEq {ι : Type*} (F : ι → Type u) [∀ i, Category.{v} (F i)] {i j : ι}
    (h : i = j) : F i ≌ F j := by
  subst h
  exact CategoryTheory.Equivalence.refl

/-! ### Corners of empty strata -/

section EmptyStratum

variable {A : Type u} [Ring A] {T : Type*} [Fintype T] {e : T → A} {Ξ : Type*} [PartialOrder Ξ]
  (β : T → Ξ) (ξ : Ξ)

omit [PartialOrder Ξ] in
open Classical in
/-- The idempotent of a stratum without idempotents is zero. -/
theorem stratumIdempotent_eq_zero (h : ξ ∉ Set.range β) : stratumIdempotent e β ξ = 0 :=
  Finset.sum_eq_zero fun t ht => absurd ⟨t, (Finset.mem_filter.1 ht).2⟩ h

/-- **The corner of a stratum without idempotents is the zero ring.** -/
theorem subsingleton_stratumCorner (he : OrthogonalIdempotents e) (h : ξ ∉ Set.range β) :
    Subsingleton (StratumCorner β ξ he) := by
  have he0 : Ideal.Quotient.mk (stratumIdeal e β ξ) (stratumIdempotent e β ξ) = 0 := by
    rw [stratumIdempotent_eq_zero β ξ h, map_zero]
  have h0 : ∀ x : StratumCorner β ξ he, x.1 = 0 := fun x =>
    calc x.1 = Ideal.Quotient.mk (stratumIdeal e β ξ) (stratumIdempotent e β ξ) * x.1 :=
          ((Subsemigroup.mem_corner_iff (isIdempotentElem_stratumIdempotent_mk β ξ he)).1
            x.2).1.symm
      _ = 0 := (congrArg (· * x.1) he0).trans (zero_mul _)
  exact ⟨fun x y => Subtype.ext ((h0 x).trans (h0 y).symm)⟩

end EmptyStratum

/-- A finitely generated module over the zero ring is zero. -/
theorem isZero_fgModuleCat_of_subsingleton {R : Type u} [Ring R] [Subsingleton R]
    (M : FGModuleCat R) : IsZero M :=
  haveI := Module.subsingleton R M.obj
  (isZero_fullSubcategory_iff _).2 (ModuleCat.isZero_of_subsingleton _)

/-! ### The strata of Webster's stratification -/

section Webster

open scoped Classical

attribute [local instance] CategoricalAction.abelianObj

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u₁

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q)
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
    RD.pair (RD.iY i) (Λw j))

include hQ in
/-- **The corner of the stratum of the blocks of `α` is zero when `α` labels no simple module**:
either the stratum has no loading, and its idempotent is zero, or it is a stratum of
`websterFGStandardStratification` labelling no simple module
(`StandardStratification.isZero_sub_of_forall_ne`). -/
theorem isZero_stratumCorner_rootTupleBlocks (α : RootTuple I ℓ)
    (h : haveI := (isNoetherianRing_tensorProductAlgebra
        (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
      ∀ l, ((websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR).ρ l).1 ≠
        blockRoot (rootTupleBlocks α))
    (M : FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)))
      (blockRoot (rootTupleBlocks α)) (orthogonalIdempotents_loadingIdem Q Λ))) :
    IsZero M := by
  by_cases hm : blockRoot (rootTupleBlocks α) ∈
      Set.range (loadingCount (ℓ := ℓ) (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)))
  · have := isNoetherianRing_tensorProductAlgebra
      (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR
    have := fun ξ => isSerreClass_fgLabelling_le (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ)
      (finite_simpleLabel_tensorProduct (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) ξ
    have := fun ξ => isSerreClass_fgLabelling_ltIn (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ)
      (finite_simpleLabel_tensorProduct (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
      (orthogonalIdempotents_loadingIdem Q Λ) ξ
    let S := websterFGStandardStratification (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1))
      Q Λ hR hQ
    have : HasZeroMorphisms (S.Sub ⟨_, hm⟩) := inferInstanceAs (HasZeroMorphisms (FGModuleCat _))
    exact S.isZero_sub_of_forall_ne (ξ := ⟨_, hm⟩) (fun l hl => h l (congrArg Subtype.val hl)) M
  · have := subsingleton_stratumCorner _ _ (orthogonalIdempotents_loadingIdem Q Λ) hm
    exact isZero_fgModuleCat_of_subsingleton M

/-- **The stratum of a root tuple is a weight space of the `g^{⊕ℓ}`-action** (Webster,
arXiv:1309.3796v3, Corollary 5.27): the stratum of `α` in the stratification
`websterTupleStratification` of finitely generated `T^λ_ν`-modules, `ν` the black strands of the
blocks `rootTupleBlocks α`, is equivalent to the weight space of weight
`RootTuple.weight RD (-Λw) α` of `powerCyclotomicFiniteAction`. If `α` is the root tuple of the
label of a simple module, the stratum is finitely generated modules over the corner of the
stratum `blockRoot (rootTupleBlocks α)` (`eq_blockRoot_of_countTuple_eq`), identified with the
weight space by `stratumPowerFiniteActionEquivalence`; otherwise both categories are zero
(`isZero_stratumCorner_rootTupleBlocks`). -/
def websterTupleStratumEquivalence (α : RootTuple I ℓ) :
    haveI := (isNoetherianRing_tensorProductAlgebra
      (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
    haveI := isSerreClass_websterTupleLabelling_le
      (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn
      (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR
    (websterTupleStratification (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR hQ).Sub α ≌
      (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) α) :=
  haveI := (isNoetherianRing_tensorProductAlgebra
    (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
  haveI := isSerreClass_websterTupleLabelling_le
    (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_ltIn
    (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR
  let E := (stratumPowerFiniteActionEquivalence RD Λw hQ hR hlead hdeg hΛ (rootTupleBlocks α) rfl
      (orthogonalIdempotents_loadingIdem Q Λ)).trans
    (equivalenceOfIndexEq (fun μ => (powerCyclotomicFiniteAction.{0} hQ hlead hdeg
      (fun _ _ => Polynomial.monic_X_pow _) Λw hΛ).fam.obj μ)
      (blockWeight_power_rootTupleBlocks RD Λw α))
  if hne : Nonempty (relabelFibre
      (websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
      websterTupleMap α) then
    haveI := subsingleton_relabelFibre
      (websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
      websterTupleMap (websterTupleMap_le_iff Q Λ hR) α
    have hP : hne.some.1.1 = blockRoot (rootTupleBlocks α) :=
      eq_blockRoot_of_countTuple_eq (isCountLabel_of_mem_range hne.some.1)
        (fun r hr i => by
          obtain ⟨l, hl⟩ := hne.some.2.2
          rw [← hl]
          exact websterFGLabelling_rho_eq_zero Q Λ hR l r hr i)
        hne.some.2.1
    (piSubsingletonEquivalence hne.some fun ξ =>
        FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)))
          ξ.1.1 (orthogonalIdempotents_loadingIdem Q Λ))).trans
      ((equivalenceOfIndexEq (fun P =>
        FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)))
          P (orthogonalIdempotents_loadingIdem Q Λ))) hP).trans E)
  else
    haveI : IsEmpty (relabelFibre
        (websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1)) Q Λ hR)
        websterTupleMap α) := not_nonempty_iff.1 hne
    have hlab : ∀ l, ((websterFGLabelling (ν := blockPrefix (rootTupleBlocks α) (ℓ + 1))
        Q Λ hR).ρ l).1 ≠ blockRoot (rootTupleBlocks α) := fun l hl =>
      hne ⟨⟨_, by
        change countTuple _ _ = α
        rw [hl]
        exact countTuple_blockRoot_rootTupleBlocks α, l, rfl⟩⟩
    equivalenceOfForallIsZero isZero_pi_of_isEmpty
      (fun M => (E.functor.map_isZero
        (isZero_stratumCorner_rootTupleBlocks Λ hR hQ α hlab (E.inverse.obj M))).of_iso
          (E.counitIso.app M).symm)
      (fun ξ => isEmptyElim ξ) 0

/-- `websterTupleStratumEquivalence` for any multiset of black strands equal to that of the
blocks of `α`. -/
def websterTupleStratumEquivalenceOfEq (α : RootTuple I ℓ) {ν : Multiset I}
    (hν : ν = blockPrefix (rootTupleBlocks α) (ℓ + 1)) :
    haveI := (isNoetherianRing_tensorProductAlgebra (ν := ν) Q Λ hR)
    haveI := isSerreClass_websterTupleLabelling_le (ν := ν) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn (ν := ν) Q Λ hR
    (websterTupleStratification (ν := ν) Q Λ hR hQ).Sub α ≌
      (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) α) := by
  subst hν
  exact websterTupleStratumEquivalence Λ hR hQ Λw hlead hdeg hΛ α

/-- **The strata of Webster's weight spaces are the weight spaces of the `g^{⊕ℓ}`-action**
(Webster, arXiv:1309.3796v3, Corollary 5.27): for highest weights `Λ₀ = Σ_j Λw_j`, the stratum of
`α` in the weight space of weight `x = Σ_j (-Λw_j + Σ_i α_j(i) i_X)` (`websterWeightStratification`)
is the weight space of weight `RootTuple.weight RD (-Λw) α` of `powerCyclotomicFiniteAction`.
The weight `x` has the block `blockPrefix (rootTupleBlocks α) (ℓ + 1)`, its only block. -/
def websterWeightStratumEquivalence {Λ₀ : X} (hsum : ∑ j, Λw j = Λ₀) (x : X)
    (α : RootTuple I ℓ) (h : RootTuple.totalWeight RD (-Λw) α = x) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    (websterWeightStratification Q Λ hR RD Λ₀ x hQ).stratification.Sub α ≌
      (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (RootTuple.weight RD (-Λw) α) := by
  have hne : Nonempty (WeightBlocks RD Λ₀ x) :=
    ⟨⟨_, (blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum α).trans h⟩⟩
  have hν : hne.some.1 = blockPrefix (rootTupleBlocks α) (ℓ + 1) :=
    congrArg Subtype.val (Subsingleton.elim hne.some
      ⟨_, (blockWeight_blockPrefix_rootTupleBlocks RD Λw hsum α).trans h⟩)
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  exact (StratifiedLabelling.subEquivOfEq (dite_eq_left_of_eq_true (eq_true hne)) α).trans
    (websterTupleStratumEquivalenceOfEq Λ hR hQ Λw hlead hdeg hΛ α hν)

omit [Fact (LinearIndependent ℤ RD.iX)] in
include hΛ in
/-- The highest weight `Λ₀ = Σ_j Λw_j` pairs with `α_i^∨` to `Σ_j λ_j(i)`. -/
theorem pair_iY_of_sum_eq {Λ₀ : X} (hsum : ∑ j, Λw j = Λ₀) (i : I) :
    RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ) := by
  rw [← hsum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hΛ r i, Polynomial.natDegree_X_pow]

variable {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hN : CoverRelsNegligible.{0, 0, w} Λ C hR (coverDotCentral Λ C hR)
    (blockWeight (cyclotomicCoverWeightDatum Λ C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 : I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)

/-- **Webster's tensor product categorification** (Webster, arXiv:1309.3796v3, Corollaries 5.22
and 5.27; Losev–Webster, arXiv:1303.1336v3, §3.2, TPC1 and the first part of TPC2): the data
`TPCData` of `V_{λ_1} ⊗ ⋯ ⊗ V_{λ_ℓ}` with highest weights `ν = -Λw` (library convention), for
Rouquier parameters `Q` with `KLRSymm Q`, cyclotomic weights `⟨α_i^∨, Λw_j⟩ = λ_j(i)` and
`Λ₀ = Σ_j Λw_j`:

* the categorical `g`-action `blackModuleFiniteAction` on finitely generated `T^λ`-modules;
* on each weight space, the labelling by root tuples and the standard stratification
  `websterWeightStratification`;
* the cyclotomic categorical `g^{⊕ℓ}`-action `powerCyclotomicFiniteAction` on finitely generated
  modules;
* the equivalences `websterWeightStratumEquivalence` of the strata with its weight spaces.

The hypothesis `[Fact (LinearIndependent ℤ RD.iX)]` (linearly independent simple roots) is used by
this route only; it is not a hypothesis of the sources. -/
def websterTPCData {Λ₀ : X} (hsum : ∑ j, Λw j = Λ₀) :
    TPCData.{0, 0, 1, 1, 0} k RD Q ℓ (-Λw) where
  action := blackModuleFiniteAction hN hwf hQ (pair_iY_of_sum_eq Λ Λw hΛ hsum)
  labelling x :=
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    (websterWeightStratification Q Λ hR RD Λ₀ x hQ).labelling
  isSerreClass_le x :=
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    (websterWeightStratification Q Λ hR RD Λ₀ x hQ).isSerreClass_le
  isSerreClass_ltIn x :=
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    (websterWeightStratification Q Λ hR RD Λ₀ x hQ).isSerreClass_ltIn
  stratification x :=
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    (websterWeightStratification Q Λ hR RD Λ₀ x hQ).stratification
  grAction := powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _)
    Λw hΛ
  grEquiv x α h := websterWeightStratumEquivalence Λ hR hQ Λw hlead hdeg hΛ hsum x α h

end Webster

end Categorification.TensorProductCategorification
