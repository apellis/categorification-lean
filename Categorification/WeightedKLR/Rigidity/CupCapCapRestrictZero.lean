/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapCapLastStrand
import Categorification.WeightedKLR.Rigidity.CupCapProp721ModuleCategories

/-!
# `𝔈⁺_i 𝕂_β = 0` for `i ∉ β`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Proposition 7.21, the part for `𝔈_i`, on the blocks `γ` of `λ⁺` with `{i} + γ = β + ν₀` that are
not of the form `β' + ν₀`, i.e. with `i ∉ β`. There the right side `𝕂 𝔈_i` of Proposition 7.21
is zero (there is no block `β - i`), and so is the left side: the idempotent of restriction
`𝔈⁺_i` is the sum of the idempotents of the loadings of `λ⁺` ending in a black strand of colour
`i`, and these kill `K_β` (`CupCap.capBimodule_e_smul_eq_zero`).

## Main results

* `Stendhal.appendBlackOpOfEq_one_smul_eq_zero`: the idempotent of `𝔈_i` acts by zero on a
  module killed by the idempotents of the loadings ending in a black strand `i`.
* `CupCap.capBimodule_appendBlackOpOfEq_one_smul`: it kills `K_β` for `i ∉ β`.
* `CupCap.isZero_blackEOfEq_ordTensor`: `𝔈⁺_i (N ⊗_{T^λ} K_β) = 0` on modules.
* `Stendhal.isZero_mapDerivedCategory_obj`: an exact functor with zero values has a derived
  functor with zero values.
* `CupCap.isZero_moduleCoevaluation_derivedEOfEq`: `𝔈⁺_i 𝕂_β X = 0` on Mathlib's derived
  categories, for every `X`.

Route hypotheses (tracked), those of `CupCap.moduleCapEIso`: `hL`, `hQ`, `hκ`, `hP`, `hPL`,
`hfin`, `hproj`.
-/

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Limits KLR MulOpposite InductionAlong

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Generic

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k] {ℓ' : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ' : Fin ℓ' → I →₀ ℕ}

/-- **The idempotent of `𝔈_i` acts by zero** on a right module over `T^{λ'}_δ` on which the
idempotents of all red-ordered loadings ending in a black strand of colour `i` act by zero. -/
theorem appendBlackOpOfEq_one_smul_eq_zero (i : I) {γ δ : Multiset I}
    (h : ({i} : Multiset I) + γ = δ) {N : Type*} [AddCommGroup N]
    [Module (TensorProductAlgebra k Q Λ' δ)ᵐᵒᵖ N]
    (hN : ∀ (X : Seq (stendhalWeight ℓ' δ)) (hX : IsRedOrdered X)
      (c : Fin (Multiset.card (stendhalWeight ℓ' δ))),
      c.val + 1 = Multiset.card (stendhalWeight ℓ' δ) → X.lbl c = .inl i → ∀ z : N,
        (op (TensorProductAlgebra.mk Q Λ' δ (StendhalAlgebra.e (k := k) X hX)) :
          (TensorProductAlgebra k Q Λ' δ)ᵐᵒᵖ) • z = 0)
    (z : N) : appendBlackOpOfEq Q Λ' i h 1 • z = 0 := by
  classical
  subst h
  have hcard := congrArg Multiset.card (stendhalWeight_addBlack (ℓ := ℓ') i γ)
  rw [Multiset.card_add, Multiset.card_singleton] at hcard
  change (op (appendBlack Q Λ' i γ 1) : (TensorProductAlgebra k Q Λ' ({i} + γ))ᵐᵒᵖ) • z = 0
  rw [appendBlack_one, Finset.op_sum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun s _ => ?_
  exact hN _ _ ⟨Multiset.card (stendhalWeight ℓ' γ), by omega⟩ (by simp only; omega)
    (appendBlackLoading_lbl_of_eq i γ s.1 _ rfl) z

end Generic

/-- **Derived functors of functors with zero values have zero values**: for an exact functor `F`
all of whose values are zero objects, every value of `F.mapDerivedCategory` is a zero object. -/
theorem isZero_mapDerivedCategory_obj {C₁ C₂ : Type*} [Category* C₁] [Abelian C₁]
    [HasDerivedCategory C₁] [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂] (F : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ X, IsZero (F.obj X)) (X : DerivedCategory C₁) :
    IsZero (F.mapDerivedCategory.obj X) := by
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (DerivedCategory.Q.obj K ≅ X) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso X⟩⟩
  refine IsZero.of_iso ?_ (F.mapDerivedCategory.mapIso e).symm
  refine IsZero.of_iso ?_ ((F.mapDerivedCategoryFactors).app K)
  refine Functor.map_isZero DerivedCategory.Q (X := (F.mapHomologicalComplex _).obj K) ?_
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n => ?_)
  exact (hF (K.X n)).eq_of_src _ _

namespace CupCap

open KLRAlgebra DG.DegreeZero

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hP : PullOff k Q Λc ν₀ L) (hPL : PullOffLeft k Q Λc ν₀ L)
  (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i'))
  {β γ : Multiset I} {i : I}

set_option hygiene false in
local notation "TA" => TensorProductAlgebra k Q Λ β
set_option hygiene false in
local notation "TPp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (β + ν₀)
set_option hygiene false in
local notation "CB" => CapBimodule k Q Λ Λc j hj β ν₀ L
set_option hygiene false in
local notation "OrdK" => ordTensor TPpᵐᵒᵖ TAᵐᵒᵖ (OpBimodule TA CB)

include hL hP hPL hκ in
/-- **The idempotent of `𝔈⁺_i` kills `K_β` for `i ∉ β`** (Webster, arXiv:1309.3796v3, §7.3). -/
theorem capBimodule_appendBlackOpOfEq_one_smul (h : ({i} : Multiset I) + γ = β + ν₀)
    (hi : i ∉ β) (z : CB) :
    appendBlackOpOfEq Q (plusLabels Λ Λc j hj) i h 1 • z = 0 :=
  appendBlackOpOfEq_one_smul_eq_zero i h
    (fun X hX c hc hXc z => capBimodule_e_smul_eq_zero hL hP hPL hκ X hX c hc hXc hi z) z

include hL hP hPL hκ in
/-- **`𝔈⁺_i (N ⊗_{T^λ} K_β) = 0` for `i ∉ β`**, on modules. -/
theorem isZero_blackEOfEq_ordTensor (h : ({i} : Multiset I) + γ = β + ν₀) (hi : i ∉ β)
    (N : ModuleCat.{0} TAᵐᵒᵖ) :
    IsZero ((blackEOfEq Q (plusLabels Λ Λc j hj) i h).obj ((OrdK).obj N)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  have hx : ∀ x : Res (appendBlackOpOfEq Q (plusLabels Λ Λc j hj) i h)
      (DG.TensorProductOver TAᵐᵒᵖ (InDegreeZero (OpBimodule TA CB)) (InDegreeZero N)),
      x = 0 := by
    intro x
    apply Res.ext
    rw [← x.prop, Res.val_zero]
    generalize x.val = t
    induction t using DG.TensorProductOver.induction_on with
    | zero => rw [smul_zero]
    | tmul m n =>
      rw [DG.TensorProductOver.smul_tmul]
      have hm : (appendBlackOpOfEq Q (plusLabels Λ Λc j hj) i h 1 • m :
          InDegreeZero (OpBimodule TA CB)) = 0 :=
        capBimodule_appendBlackOpOfEq_one_smul hL hP hPL hκ h hi (m : CB)
      rw [hm, DG.TensorProductOver.zero_tmul]
    | add t t' ht ht' => rw [smul_add, ht, ht', add_zero]
  exact (hx x).trans (hx y).symm

section Derived

attribute [local instance] OpBimodule.projective_opOp

variable [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  (hQ : KLRSymm Q)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))

include hL hQ hP hPL hκ hfin hproj in
/-- **`𝔈⁺_i 𝕂_β = 0` for `i ∉ β`** on Mathlib's derived categories (Webster,
arXiv:1309.3796v3, §7.3, Proposition 7.21 on the blocks `γ` of `λ⁺` with `{i} + γ = β + ν₀`
and `i ∉ β`). Route hypotheses (tracked): those of `CupCap.moduleCapEIso`. -/
theorem isZero_moduleCoevaluation_derivedEOfEq (h : ({i} : Multiset I) + γ = β + ν₀)
    (hi : i ∉ β) (X : DerivedCategory (ModuleCat.{0} TAᵐᵒᵖ)) :
    IsZero ((derivedEOfEq Q (plusLabels Λ Λc j hj) i h).obj
      ((moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β).obj X)) := by
  have := projective_midCapBimodule (j := j) (hj := hj) (Λ := Λ) (ν := β) hL hQ hκ hP hPL
    hfin hproj
  let Φ := DG.DegreeZero.derivedComparison.{0, 0} TAᵐᵒᵖ
  let e : Φ ⋙ moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β ≅
      Φ ⋙ (OrdK).mapDerivedCategory :=
    (moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L β).symm ≪≫
      coevaluationComparisonOrdIso.{0, 0} k Q Λ Λc j hj ν₀ L β
  let Y := Φ.objPreimage X
  refine IsZero.of_iso ?_ ((derivedEOfEq Q (plusLabels Λ Λc j hj) i h).mapIso
    ((moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β).mapIso (Φ.objObjPreimageIso X).symm ≪≫
      e.app Y))
  refine IsZero.of_iso ?_ ((Functor.mapDerivedCategoryCompIso (OrdK)
    (blackEOfEq Q (plusLabels Λ Λc j hj) i h)).app (Φ.obj Y))
  exact isZero_mapDerivedCategory_obj _
    (fun N => isZero_blackEOfEq_ordTensor hL hP hPL hκ h hi N) _

end Derived

end CupCap

end Categorification.Stendhal
