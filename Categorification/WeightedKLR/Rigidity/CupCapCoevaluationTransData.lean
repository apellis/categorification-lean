/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapCoevaluationLinear
import Categorification.WeightedKLR.Rigidity.CupCapProp721ModuleDot
import Categorification.WeightedKLR.Rigidity.CupCapProp721ModuleCounit
import Categorification.WeightedKLR.Rigidity.CupCapProp721ModuleCross
import Categorification.TwoRep.BlockSumCounitPaste
import Categorification.TwoRep.RouqTransDataMate
import Categorification.TwoRep.RouqTransDataBrundan
import Categorification.TwoRep.BlockSumComp
import Categorification.TwoRep.BlockSumCrossPaste
import Categorification.TwoRep.BlockSumCrossingZero
import Categorification.TwoRep.RouqPresCLStrongTrans
import Categorification.WeightedKLR.RedStrands.BlackRouqLocQ

/-!
# The coevaluation functor as generator data of a strong transformation

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, using Definition 7.18 and Proposition 7.21. The coevaluation functors
`𝕂_β : D(T^λ_β) ⥤ D(T^{λ⁺}_{β+ν₀})` assemble blockwise into `k`-linear functors `coevApp x`
between the weight spaces of Webster's derived actions for `λ` (weight `Λ₀`) and
`λ⁺ = plusLabels Λ Λc j hj` (weight `Λ₀⁺ = Λ₀ + α_{ν₀}`, `CupCap.plusWeight`). The isomorphisms
`𝕂 ⋙ 𝔉⁺_i ≅ 𝔉_i ⋙ 𝕂` and `𝕂 ⋙ 𝔈⁺_i ≅ 𝔈_i ⋙ 𝕂` of Proposition 7.21 give the isomorphisms
`coevIsoE`, `coevIsoF` of generator data `CupCap.coevTransData`; the summands of `𝔈⁺_i 𝕂` off
the image of `β ↦ β + ν₀` vanish (`CupCap.coevIsoF_zero`). `coevIsoE` is compatible with the
upward dots (`CupCap.coevTransData_dot`).

## Main results

* `CupCap.plusWeight`, `CupCap.pair_plusWeight`.
* `CupCap.coevApp`, `CupCap.coevIsoE`, `CupCap.coevIsoF`, `CupCap.coevTransData`.
* `CupCap.coevIsoE_dot`, `CupCap.coevTransData_dot`.
* `CupCap.moduleCapFIsoOfEq_cross`, `CupCap.moduleCapFIsoOfEq_mixedCross`: the crossing part of
  Proposition 7.21 on blocks along content equalities.
* `CupCap.coevIsoE_cross`: the crossings on weight spaces, from their compatibility on blocks.
* `CupCap.coevTransData_compat`: `RouqFamily.RouqTransData.Compat`.

Route hypotheses (tracked): those of `CupCap.moduleCapFIso` and `CupCap.moduleCapEIso`, those
of `Stendhal.blackRouqFamily` for `λ` and `λ⁺`, and the compatibility `hν₀` of `α_{ν₀}` with the
labels `Λc` (see `CupCap.coevTransData`).
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory CategoryTheory.Limits KLR KLRAlgebra MulOpposite DG.DegreeZero TwoRep
  QuantumGroup CyclotomicAction
open CategoryTheory.Bicategory

universe u u₁ w v

/-! ### Components of 2-morphisms in `LinearCat` -/

section LinearCatApp

variable {k : Type w} [CommRing k] {C D E F : LinearCat.{w, v, u} k}

theorem linearCat_comp_hom_app {f g h : C ⟶ D} (α : f ⟶ g) (β : g ⟶ h) (N : C) :
    (α ≫ β).hom.app N = α.hom.app N ≫ β.hom.app N := rfl

theorem linearCat_whiskerLeft_hom_app (f : C ⟶ D) {g h : D ⟶ E} (η : g ⟶ h) (N : C) :
    (f ◁ η).hom.app N = η.hom.app (f.obj.obj N) := rfl

theorem linearCat_whiskerRight_hom_app {f g : C ⟶ D} (η : f ⟶ g) (h : D ⟶ E) (N : C) :
    (η ▷ h).hom.app N = h.obj.map (η.hom.app N) := rfl

theorem linearCat_leftUnitor_hom_hom_app (f : C ⟶ D) (N : C) :
    (λ_ f).hom.hom.app N = 𝟙 _ := rfl

theorem linearCat_rightUnitor_inv_hom_app (f : C ⟶ D) (N : C) :
    (ρ_ f).inv.hom.app N = 𝟙 _ := rfl

theorem linearCat_associator_hom_hom_app (f : C ⟶ D) (g : D ⟶ E) (h : E ⟶ F) (N : C) :
    (α_ f g h).hom.hom.app N = 𝟙 _ := rfl

theorem linearCat_associator_inv_hom_app (f : C ⟶ D) (g : D ⟶ E) (h : E ⟶ F) (N : C) :
    (α_ f g h).inv.hom.app N = 𝟙 _ := rfl

end LinearCatApp

/-! ### The weight of `λ⁺` -/

section Weights

variable {I : Type u} {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : UDot.WeightDatum C X Y) (Λ₀ : X) (ν₀ : Multiset I)

/-- **The weight `Λ₀⁺ = Λ₀ + α_{ν₀}`** attached to the labels `λ⁺`, so that the block `β + ν₀`
of `λ⁺` has the weight of the block `β` of `λ`. -/
def plusWeight : X := Λ₀ + (ν₀.map RD.iX).sum

theorem blockWeight_plusWeight (β : Multiset I) :
    blockWeight RD (plusWeight RD Λ₀ ν₀) (β + ν₀) = blockWeight RD Λ₀ β := by
  simp only [blockWeight, plusWeight, Multiset.map_add, Multiset.sum_add]
  abel

variable {RD Λ₀ ν₀}

/-- **`β ↦ β + ν₀`** on blocks of weight `x`. -/
def plusBlock {x : X} (β : WeightBlocks RD Λ₀ x) : WeightBlocks RD (plusWeight RD Λ₀ ν₀) x :=
  ⟨β.1 + ν₀, by rw [blockWeight_plusWeight, β.2]⟩

@[simp] theorem plusBlock_val {x : X} (β : WeightBlocks RD Λ₀ x) :
    (plusBlock (ν₀ := ν₀) β).1 = β.1 + ν₀ := rfl

theorem plusBlock_injective {x : X} :
    Function.Injective (plusBlock (RD := RD) (Λ₀ := Λ₀) (ν₀ := ν₀) (x := x)) :=
  fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))

instance {x : X} (γ : WeightBlocks RD (plusWeight RD Λ₀ ν₀) x) :
    Subsingleton {β : WeightBlocks RD Λ₀ x // plusBlock β = γ} :=
  ⟨fun β β' => Subtype.ext (plusBlock_injective (β.2.trans β'.2.symm))⟩

theorem plusBlock_blockSucc (i : I) {x y : X} (h : x + RD.iX i = y) (β : WeightBlocks RD Λ₀ x) :
    plusBlock (ν₀ := ν₀) (blockSucc RD Λ₀ i h β) =
      blockSucc RD (plusWeight RD Λ₀ ν₀) i h (plusBlock β) :=
  Subtype.ext (add_assoc _ _ _)

instance (i : I) {x y : X} (h : x + RD.iX i = y)
    (γ : WeightBlocks RD (plusWeight RD Λ₀ ν₀) y) :
    Subsingleton {β : WeightBlocks RD Λ₀ x // plusBlock (blockSucc RD Λ₀ i h β) = γ} :=
  ⟨fun β β' => Subtype.ext (Subtype.ext (add_left_cancel (add_right_cancel
    (congrArg Subtype.val (β.2.trans β'.2.symm)))))⟩

instance (i : I) {x y : X} (h : x + RD.iX i = y)
    (γ : WeightBlocks RD (plusWeight RD Λ₀ ν₀) y) :
    Subsingleton {β : WeightBlocks RD Λ₀ x //
      blockSucc RD (plusWeight RD Λ₀ ν₀) i h (plusBlock β) = γ} :=
  ⟨fun β β' => Subtype.ext (Subtype.ext (add_right_cancel (add_left_cancel
    (congrArg Subtype.val (β.2.trans β'.2.symm)))))⟩

/-- **The compatibility of `Λ₀⁺` with the labels `λ⁺`**, from that of `Λ₀` with `λ` and
`⟨h_i, α_{ν₀}⟩ = μ(i) + μ*(i)` for the labels `Λc = (μ, μ*)` of the cap. -/
theorem pair_plusWeight {ℓ : ℕ} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ} {j : ℕ}
    {hj : j ≤ ℓ} (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))
    (hν₀ : ∀ i, RD.pair (RD.iY i) (ν₀.map RD.iX).sum = ∑ r : Fin 2, (Λc r i : ℤ)) (i : I) :
    RD.pair (RD.iY i) (plusWeight RD Λ₀ ν₀) =
      ∑ r : Fin (ℓ + 2), (plusLabels Λ Λc j hj r i : ℤ) := by
  rw [plusWeight, map_add, hΛ₀, hν₀]
  unfold plusLabels
  rw [← Equiv.sum_comp (insertPos ℓ 2 j hj), Fintype.sum_sum_type]
  simp

end Weights

/-! ### The coevaluation functor along content equalities -/

section Blocks

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

open scoped Classical

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]

set_option hygiene false in
local notation "DA" β:max => DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)
set_option hygiene false in
local notation "DP" β:max =>
  DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)

variable (k Q Λ Λc j hj ν₀ L) in
/-- **The coevaluation functor `𝕂_β : D(T^λ_β) ⥤ D(T^{λ⁺}_γ)`** along a content equality
`β + ν₀ = γ`. -/
def moduleCoevaluationOfEq {β γ : Multiset I} (h : β + ν₀ = γ) : (DA β) ⥤ (DP γ) := by
  subst h
  exact moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β

variable [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hP : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  {C : QuantumGroup.CartanDatum I} (hRq : IsRouquierQ C Q)

include hL hQ hκ hP hPL hfin hproj in
/-- `CupCap.moduleCoevaluationOfEq` is additive. -/
theorem moduleCoevaluationOfEq_additive {β γ : Multiset I} (h : β + ν₀ = γ) :
    (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L h).Additive := by
  subst h
  exact moduleCoevaluationFunctor_additive hL hP hPL hκ hQ hfin hproj β

include hL hQ hκ hP hPL hfin hproj in
/-- `CupCap.moduleCoevaluationOfEq` is `k`-linear. -/
theorem moduleCoevaluationOfEq_linear {β γ : Multiset I} (h : β + ν₀ = γ) :
    (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L h).Linear k := by
  subst h
  exact moduleCoevaluationFunctor_linear hL hP hPL hκ hQ hfin hproj β

/-- **`𝕂 ⋙ 𝔉⁺_i ≅ 𝔉_i ⋙ 𝕂` along content equalities** (`CupCap.moduleCapFIso`). -/
def moduleCapFIsoOfEq (i : I) {ν β γ δ : Multiset I} (h : ({i} : Multiset I) + ν = β)
    (hν : ν + ν₀ = γ) (hβ : β + ν₀ = δ) (hp : ({i} : Multiset I) + γ = δ) :
    moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hν ⋙ derivedFOfEq (plusLabels Λ Λc j hj) hRq i hp ≅
      derivedFOfEq Λ hRq i h ⋙ moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hβ := by
  subst hν hβ
  exact moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp

/-- **`𝕂 ⋙ 𝔈⁺_i ≅ 𝔈_i ⋙ 𝕂` along content equalities** (`CupCap.moduleCapEIso`). -/
def moduleCapEIsoOfEq (i : I) {ν β γ δ : Multiset I} (h : ({i} : Multiset I) + ν = β)
    (hν : ν + ν₀ = γ) (hβ : β + ν₀ = δ) (hp : ({i} : Multiset I) + γ = δ) :
    moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hβ ⋙ derivedEOfEq Q (plusLabels Λ Λc j hj) i hp ≅
      derivedEOfEq Q Λ i h ⋙ moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hν := by
  subst hν hβ
  exact moduleCapEIso hL hQ hκ hP hPL hfin hproj h hp

include hL hQ hκ hP hPL hfin hproj in
/-- **`𝔈⁺_i 𝕂_β = 0` for `i ∉ β`**, along content equalities
(`CupCap.isZero_moduleCoevaluation_derivedEOfEq`). -/
theorem isZero_moduleCoevaluationOfEq_derivedEOfEq (i : I) {β γ δ : Multiset I}
    (hβ : β + ν₀ = δ) (hp : ({i} : Multiset I) + γ = δ) (hi : i ∉ β) (X : DA β) :
    IsZero ((derivedEOfEq Q (plusLabels Λ Λc j hj) i hp).obj
      ((moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hβ).obj X)) := by
  subst hβ
  exact isZero_moduleCoevaluation_derivedEOfEq hL hP hPL hκ hQ hfin hproj hp hi X

/-! ### The coevaluation functor on weight spaces -/

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y}
  {Λ₀ : X}

set_option hygiene false in
local notation "Λ₀⁺" => plusWeight RD Λ₀ ν₀
set_option hygiene false in
local notation "pb" => plusBlock (RD := RD) (Λ₀ := Λ₀) (ν₀ := ν₀)

variable (k Q Λ Λc j hj ν₀ L RD Λ₀) in
/-- The blocks of the coevaluation functor on weight spaces: `𝕂_β` from the block `β` of `λ` to
the block `β + ν₀` of `λ⁺`. -/
abbrev coevBlock (x : X) (β : WeightBlocks RD Λ₀ x) (γ : WeightBlocks RD Λ₀⁺ x)
    (h : pb β = γ) : (DA β.1) ⥤ (DP γ.1) :=
  moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L (congrArg Subtype.val h)

/-- **The coevaluation functor on weight spaces** (Webster, arXiv:1309.3796v3, Definition 7.18,
proof of Proposition 7.22): `𝕂_β` on each block, from the weight space at `x` of `λ` (weight
`Λ₀`) to that of `λ⁺` (weight `Λ₀⁺ = Λ₀ + α_{ν₀}`). Route hypotheses (tracked): those of
`CupCap.moduleCapEIso`. -/
def coevApp (x : X) :
    blackWeightSpace Q Λ RD Λ₀ x ⟶ blackWeightSpace Q (plusLabels Λ Λc j hj) RD Λ₀⁺ x :=
  haveI : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  haveI : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x β γ h).Linear k := fun _ _ h =>
    moduleCoevaluationOfEq_linear hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  LinearCat.LinFun.of (TwoRep.blockSum pb (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x))

theorem coevApp_obj (x : X) :
    (coevApp hL hQ hκ hP hPL hfin hproj x).obj =
      TwoRep.blockSum pb (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x) := rfl

/-- **`𝕂 𝔉_i ≅ 𝔉⁺_i 𝕂` on weight spaces** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22, from Proposition 7.21): both composites are block sums along
`β ↦ {i} + β + ν₀` (`TwoRep.blockSumCompIso`), compared blockwise by `CupCap.moduleCapFIso`
(`TwoRep.blockSumCongrIso`). Here `𝔉_i` is the Rouquier generator `E_i` (`blackRouqE`). -/
def coevIsoE (i : I) {x y : X} (h : x + RD.iX i = y) :
    blackRouqE Λ hRq RD Λ₀ i h ≫ coevApp hL hQ hκ hP hPL hfin hproj y ≅
      coevApp hL hQ hκ hP hPL hfin hproj x ≫
        blackRouqE (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h :=
  haveI : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  ObjectProperty.isoMk _
    (blockSumCompCongrIso (blockSucc RD Λ₀ i h) pb pb (blockSucc RD Λ₀⁺ i h)
      (fun a => plusBlock_blockSucc i h a) (derivedFBlock Λ hRq RD Λ₀ i h)
      (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y) (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x)
      (derivedFBlock (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h)
      (fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i rfl rfl
        (congrArg Subtype.val hd) _).symm))

/-- **`CupCap.moduleCapFIsoOfEq` carries the dot to the dot** (`CupCap.moduleCapFIso_dot`). -/
theorem moduleCapFIsoOfEq_dot (i : I) {ν β γ δ : Multiset I} (h : ({i} : Multiset I) + ν = β)
    (hν : ν + ν₀ = γ) (hβ : β + ν₀ = δ) (hp : ({i} : Multiset I) + γ = δ) :
    Functor.whiskerRight (derivedIndDotOfEq Λ hRq i h)
        (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hβ) ≫
        (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h hν hβ hp).inv =
      (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h hν hβ hp).inv ≫
        Functor.whiskerLeft (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hν)
          (derivedIndDotOfEq (plusLabels Λ Λc j hj) hRq i hp) := by
  subst hν hβ
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (moduleCapFIso_dot hL hQ hκ hP hPL hfin hproj hRq h hp).symm

/-- **`CupCap.moduleCapFIsoOfEq` and `CupCap.moduleCapEIsoOfEq` are compatible with the counits
of `𝔉_i ⊣ 𝔈_i`** (`CupCap.moduleCapFIso_counit`). -/
theorem moduleCapFIsoOfEq_counit (i : I) {ν β γ δ : Multiset I} (h : ({i} : Multiset I) + ν = β)
    (hν : ν + ν₀ = γ) (hβ : β + ν₀ = δ) (hp : ({i} : Multiset I) + γ = δ) (X : DA β) :
    (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hβ).map ((derivedAdjOfEq Λ hRq i h).counit.app X) =
      (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h hν hβ hp).inv.app
          ((derivedEOfEq Q Λ i h).obj X) ≫
        (derivedFOfEq (plusLabels Λ Λc j hj) hRq i hp).map
          ((moduleCapEIsoOfEq hL hQ hκ hP hPL hfin hproj i h hν hβ hp).inv.app X) ≫
        (derivedAdjOfEq (plusLabels Λ Λc j hj) hRq i hp).counit.app
          ((moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hβ).obj X) := by
  subst hν hβ
  exact moduleCapFIso_counit hL hQ hκ hP hPL hfin hproj hRq h hp X

/-- **`CupCap.moduleCapFIsoOfEq` carries the same-colour crossing to the crossing** along
content equalities (`CupCap.moduleCapFIso_cross`), in the blockwise form used by
`CupCap.coevIsoE_cross`. -/
theorem moduleCapFIsoOfEq_cross (i : I) {μ β₁ β₂ δ μ' β₁' β₂' δ' : Multiset I}
    (h₁ : ({i} : Multiset I) + μ = β₁) (h₂ : ({i} : Multiset I) + β₁ = δ)
    (h₃ : ({i} : Multiset I) + μ = β₂) (h₄ : ({i} : Multiset I) + β₂ = δ)
    (hμ : μ + ν₀ = μ') (hβ₁ : β₁ + ν₀ = β₁') (hβ₂ : β₂ + ν₀ = β₂') (hδ : δ + ν₀ = δ')
    (hp₁ : ({i} : Multiset I) + μ' = β₁') (hp₂ : ({i} : Multiset I) + β₁' = δ')
    (hp₃ : ({i} : Multiset I) + μ' = β₂') (hp₄ : ({i} : Multiset I) + β₂' = δ') (N : DA μ) :
    (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hδ).map
        ((derivedIndCrossOfEq Λ hRq hQ i i h₁ h₂ h₃ h₄).app N) ≫
      (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h₄ hβ₂ hδ hp₄).inv.app
        ((derivedFOfEq Λ hRq i h₃).obj N) ≫
      (derivedFOfEq (plusLabels Λ Λc j hj) hRq i hp₄).map
        ((moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h₃ hμ hβ₂ hp₃).inv.app N) =
    (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h₂ hβ₁ hδ hp₂).inv.app
        ((derivedFOfEq Λ hRq i h₁).obj N) ≫
      (derivedFOfEq (plusLabels Λ Λc j hj) hRq i hp₂).map
        ((moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h₁ hμ hβ₁ hp₁).inv.app N) ≫
      (derivedIndCrossOfEq (plusLabels Λ Λc j hj) hRq hQ i i hp₁ hp₂ hp₃ hp₄).app
        ((moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hμ).obj N) := by
  subst h₁ h₃ h₂ hμ hβ₁ hβ₂ hδ
  have H := congrArg (fun t => NatTrans.app t N)
    (moduleCapFIso_cross (j := j) (hj := hj) hL hQ hκ hP hPL hfin hproj hRq rfl h₄ hp₁ hp₂)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.symm_hom] at H
  rw [← Iso.app_inv, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at H
  simp only [Iso.app_hom, squarePaste_hom_app, Iso.symm_hom, Category.assoc] at H
  exact H.symm

/-- **`CupCap.moduleCapFIsoOfEq` carries the crossing of different colours to the crossing**
along content equalities (`CupCap.moduleCapFIso_mixedCross`), in the blockwise form used by
`CupCap.coevIsoE_cross`. -/
theorem moduleCapFIsoOfEq_mixedCross (i i' : I) (hii : i ≠ i')
    {μ β₁ β₂ δ μ' β₁' β₂' δ' : Multiset I}
    (h₁ : ({i'} : Multiset I) + μ = β₁) (h₂ : ({i} : Multiset I) + β₁ = δ)
    (h₃ : ({i} : Multiset I) + μ = β₂) (h₄ : ({i'} : Multiset I) + β₂ = δ)
    (hμ : μ + ν₀ = μ') (hβ₁ : β₁ + ν₀ = β₁') (hβ₂ : β₂ + ν₀ = β₂') (hδ : δ + ν₀ = δ')
    (hp₁ : ({i'} : Multiset I) + μ' = β₁') (hp₂ : ({i} : Multiset I) + β₁' = δ')
    (hp₃ : ({i} : Multiset I) + μ' = β₂') (hp₄ : ({i'} : Multiset I) + β₂' = δ') (N : DA μ) :
    (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hδ).map
        ((derivedIndCrossOfEq Λ hRq hQ i i' h₁ h₂ h₃ h₄).app N) ≫
      (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i' h₄ hβ₂ hδ hp₄).inv.app
        ((derivedFOfEq Λ hRq i h₃).obj N) ≫
      (derivedFOfEq (plusLabels Λ Λc j hj) hRq i' hp₄).map
        ((moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h₃ hμ hβ₂ hp₃).inv.app N) =
    (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i h₂ hβ₁ hδ hp₂).inv.app
        ((derivedFOfEq Λ hRq i' h₁).obj N) ≫
      (derivedFOfEq (plusLabels Λ Λc j hj) hRq i hp₂).map
        ((moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i' h₁ hμ hβ₁ hp₁).inv.app N) ≫
      (derivedIndCrossOfEq (plusLabels Λ Λc j hj) hRq hQ i i' hp₁ hp₂ hp₃ hp₄).app
        ((moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L hμ).obj N) := by
  subst h₁ h₃ h₂ hμ hβ₁ hβ₂ hδ
  have H := congrArg (fun t => NatTrans.app t N)
    (moduleCapFIso_mixedCross (j := j) (hj := hj) hL hQ hκ hP hPL hfin hproj hRq hii hp₁ hp₂
      hp₃ hp₄)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.symm_hom] at H
  rw [← Iso.app_inv, Iso.comp_inv_eq, Category.assoc, ← Iso.app_inv, Iso.eq_inv_comp] at H
  simp only [Iso.app_hom, squarePaste_hom_app, Iso.symm_hom, Category.assoc] at H
  exact H.symm

/-- The functor-level form of `coevIsoE_dot`. -/
theorem coevIsoE_hom_dot (i : I) {x y : X} (h : x + RD.iX i = y) :
    haveI : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y β γ h).Additive := fun _ _ h =>
      moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
    Functor.whiskerRight (blockSumMap (blockSucc RD Λ₀ i h)
        fun _ _ hβ => derivedIndDotOfEq Λ hRq i (blockSucc_eq RD Λ₀ i hβ))
        (TwoRep.blockSum pb (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y)) ≫
        (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h).hom.hom =
      (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h).hom.hom ≫
        Functor.whiskerLeft (TwoRep.blockSum pb (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x))
          (blockSumMap (blockSucc RD Λ₀⁺ i h) fun _ _ hβ =>
            derivedIndDotOfEq (plusLabels Λ Λc j hj) hRq i (blockSucc_eq RD Λ₀⁺ i hβ)) := by
  have : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  exact blockSumCompCongrIso_whisker (s₁ := blockSucc RD Λ₀ i h) (s₂ := pb) (s₁' := pb)
    (s₂' := blockSucc RD Λ₀⁺ i h) (hfg := fun a => plusBlock_blockSucc i h a)
    (L₁ := derivedFBlock Λ hRq RD Λ₀ i h) (L₂ := coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y)
    (L₁' := coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x)
    (L₂' := derivedFBlock (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h)
    (e := fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i rfl rfl
        (congrArg Subtype.val hd) _).symm)
    (fun _ _ hβ => derivedIndDotOfEq Λ hRq i (blockSucc_eq RD Λ₀ i hβ))
    (fun _ _ hβ => derivedIndDotOfEq (plusLabels Λ Λc j hj) hRq i (blockSucc_eq RD Λ₀⁺ i hβ))
    (fun _ _ hd =>
      moduleCapFIsoOfEq_dot hL hQ hκ hP hPL hfin hproj hRq i rfl rfl (congrArg Subtype.val hd) _)

/-- **`coevIsoE` carries the dot to the dot** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22, from Proposition 7.21): the field `dot` of `RouqFamily.RouqTransData.Compat`
for `coevTransData`. -/
theorem coevIsoE_dot (i : I) {x y : X} (h : x + RD.iX i = y) :
    blackRouqDot Λ hRq RD Λ₀ i h ▷ coevApp hL hQ hκ hP hPL hfin hproj y ≫
        (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h).hom =
      (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h).hom ≫
        coevApp hL hQ hκ hP hPL hfin hproj x ◁
          blackRouqDot (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h :=
  ObjectProperty.hom_ext _ (coevIsoE_hom_dot hL hQ hκ hP hPL hfin hproj hRq i h)

/-- The blockwise isomorphism of `coevIsoE` at an intermediate block given by an equality is
`CupCap.moduleCapFIsoOfEq`. -/
theorem compBlockIsoOfEq_coevIsoE (i : I) {x y : X} (h : x + RD.iX i = y)
    (β : WeightBlocks RD Λ₀ x) (δ : WeightBlocks RD Λ₀ y) (δ' : WeightBlocks RD Λ₀⁺ y)
    (hβ : blockSucc RD Λ₀ i h β = δ) (h₅ : pb δ = δ') :
    compBlockIsoOfEq (blockSucc RD Λ₀ i h) pb pb (blockSucc RD Λ₀⁺ i h)
        (fun a => plusBlock_blockSucc i h a) (derivedFBlock Λ hRq RD Λ₀ i h)
        (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x) (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y)
        (derivedFBlock (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h)
        (fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i rfl rfl
          (congrArg Subtype.val hd) _).symm) β δ δ' hβ h₅ =
      (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i (blockSucc_eq RD Λ₀ i hβ) rfl
        (congrArg Subtype.val h₅) _).symm := by
  subst hβ
  rfl

open Categorification.Diagrams.BicatInterp in
/-- **`coevIsoE` carries the crossings to the crossings** (Webster, arXiv:1309.3796v3, proof
of Proposition 7.22, from Proposition 7.21): the field `cross` of
`RouqFamily.RouqTransData.Compat` for `coevTransData` on weight spaces, assembled by
`TwoRep.blockCross_paste` from the compatibility of the blockwise isomorphisms
`CupCap.moduleCapFIsoOfEq` with the derived crossings `derivedIndCrossOfEq` of `λ` and `λ⁺`
(`CupCap.moduleCapFIsoOfEq_cross` for one colour, `CupCap.moduleCapFIsoOfEq_mixedCross` for
two). Route hypotheses (tracked): those of `CupCap.moduleCapFIso`. -/
theorem coevIsoE_cross (i i' : I) {a b c d : X} (h₁ : a + RD.iX i' = b) (h₂ : b + RD.iX i = d)
    (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX i' = d) :
    blackRouqCross Λ hRq RD Λ₀ hQ i i' h₁ h₂ h₃ h₄ ▷ coevApp hL hQ hκ hP hPL hfin hproj d ≫
        (pasteIso (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h₃)
          (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i' h₄)).hom =
      (pasteIso (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i' h₁)
          (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h₂)).hom ≫
        coevApp hL hQ hκ hP hPL hfin hproj a ◁
          blackRouqCross (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ hQ i i' h₁ h₂ h₃ h₄ := by
  have : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ b β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  have : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ c β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  have : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ d β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun N => ?_)
  have H := blockCross_paste (s₁ := blockSucc RD Λ₀ i' h₁) (s₂ := blockSucc RD Λ₀ i h₂)
    (qa := pb) (qb := pb) (qd := pb) (t₁ := blockSucc RD Λ₀⁺ i' h₁)
    (t₂ := blockSucc RD Λ₀⁺ i h₂) (hfg₁ := fun a => plusBlock_blockSucc i' h₁ a)
    (hfg₂ := fun a => plusBlock_blockSucc i h₂ a) (L₁ := derivedFBlock Λ hRq RD Λ₀ i' h₁)
    (L₂ := derivedFBlock Λ hRq RD Λ₀ i h₂) (Ka := coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ a)
    (Kb := coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ b) (Kd := coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ d)
    (L₁' := derivedFBlock (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i' h₁)
    (L₂' := derivedFBlock (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h₂)
    (e₁ := fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i' rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (e₂ := fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (s₃ := blockSucc RD Λ₀ i h₃) (s₄ := blockSucc RD Λ₀ i' h₄) (qc := pb)
    (t₃ := blockSucc RD Λ₀⁺ i h₃) (t₄ := blockSucc RD Λ₀⁺ i' h₄)
    (hfg₃ := fun a => plusBlock_blockSucc i h₃ a) (hfg₄ := fun a => plusBlock_blockSucc i' h₄ a)
    (L₃ := derivedFBlock Λ hRq RD Λ₀ i h₃) (L₄ := derivedFBlock Λ hRq RD Λ₀ i' h₄)
    (Kc := coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ c)
    (L₃' := derivedFBlock (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h₃)
    (L₄' := derivedFBlock (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i' h₄)
    (e₃ := fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (e₄ := fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i' rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (hc := blockSucc_comm RD Λ₀ i i' h₁ h₂ h₃ h₄)
    (τ := fun _ _ _ _ hb hd hb' hd' => derivedIndCrossOfEq Λ hRq hQ i i'
      (blockSucc_eq RD Λ₀ i' hb) (blockSucc_eq RD Λ₀ i hd) (blockSucc_eq RD Λ₀ i hb')
      (blockSucc_eq RD Λ₀ i' hd'))
    (hc' := blockSucc_comm RD Λ₀⁺ i i' h₁ h₂ h₃ h₄)
    (τ' := fun _ _ _ _ hb hd hb' hd' => derivedIndCrossOfEq (plusLabels Λ Λc j hj) hRq hQ i i'
      (blockSucc_eq RD Λ₀⁺ i' hb) (blockSucc_eq RD Λ₀⁺ i hd) (blockSucc_eq RD Λ₀⁺ i hb')
      (blockSucc_eq RD Λ₀⁺ i' hd'))
    (fun γ δ δ' h₂' h₄' h₅ M => by
      rw [compBlockIsoOfEq_coevIsoE, compBlockIsoOfEq_coevIsoE]
      by_cases hii : i = i'
      · subst hii
        exact moduleCapFIsoOfEq_cross hL hQ hκ hP hPL hfin hproj hRq i _ _ _ _ _ _ _ _ _ _ _ _ M
      · exact moduleCapFIsoOfEq_mixedCross hL hQ hκ hP hPL hfin hproj hRq i i' hii _ _ _ _ _ _ _ _
          _ _ _ _ M) N
  simp only [pasteIso_hom, Category.assoc,
    linearCat_comp_hom_app, linearCat_whiskerLeft_hom_app, linearCat_whiskerRight_hom_app,
    linearCat_associator_hom_hom_app, linearCat_associator_inv_hom_app]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact H

include hL hQ hκ hP hPL hfin hproj in
/-- The blocks of `λ⁺` of weight `y` of the form `{i} + γ'` outside the image of the blocks of
`λ` of weight `x` are killed by `𝔈⁺_i ∘ 𝕂`: such a block `β` has no strand `i`. -/
theorem coevIsoF_zero (i : I) {x y : X} (h : x + RD.iX i = y)
    (d' : WeightBlocks RD Λ₀⁺ x) (q : {a : WeightBlocks RD Λ₀ y // pb a = blockSucc RD Λ₀⁺ i h d'})
    (hq : ∀ p : {a' : WeightBlocks RD Λ₀ x // pb a' = d'},
      fibreMap pb pb (blockSucc RD Λ₀ i h) (blockSucc RD Λ₀⁺ i h)
        (fun a => plusBlock_blockSucc i h a) p ≠ q)
    (M : DA q.1.1) :
    IsZero ((derivedEBlock Q (plusLabels Λ Λc j hj) RD Λ₀⁺ i h d' (blockSucc RD Λ₀⁺ i h d')
      rfl).obj ((coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y q.1 (blockSucc RD Λ₀⁺ i h d') q.2).obj
        M)) := by
  refine isZero_moduleCoevaluationOfEq_derivedEOfEq hL hQ hκ hP hPL hfin hproj i _ _
    (fun hi => ?_) M
  obtain ⟨α, hα⟩ := Multiset.exists_cons_of_mem hi
  have hq2 : q.1.1 + ν₀ = {i} + d'.1 := congrArg Subtype.val q.2
  rw [hα, ← Multiset.singleton_add, add_assoc] at hq2
  have hw : blockWeight RD Λ₀ α = x := by
    have := q.1.2
    rw [hα, ← Multiset.singleton_add, blockWeight_cons, ← h] at this
    exact add_right_cancel this
  refine hq ⟨⟨α, hw⟩, Subtype.ext (add_left_cancel hq2)⟩ ?_
  exact Subtype.ext (Subtype.ext ((Multiset.singleton_add _ _).trans hα.symm))

/-- **`𝕂 𝔈_i ≅ 𝔈⁺_i 𝕂` on weight spaces** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22, from Proposition 7.21): blockwise `CupCap.moduleCapEIso` on the blocks
`β + ν₀`, and both sides zero on the other blocks of `λ⁺` (`coevIsoF_zero`), assembled by
`TwoRep.blockResCrossIsoOfZero`. Here `𝔈_i` is the Rouquier generator `F_i` (`blackRouqF`). -/
def coevIsoF (i : I) {x y : X} (h : x + RD.iX i = y) :
    blackRouqF Q Λ RD Λ₀ i h ≫ coevApp hL hQ hκ hP hPL hfin hproj x ≅
      coevApp hL hQ hκ hP hPL hfin hproj y ≫
        blackRouqF Q (plusLabels Λ Λc j hj) RD Λ₀⁺ i h :=
  ObjectProperty.isoMk _
    (blockResCrossIsoOfZero pb pb (blockSucc RD Λ₀ i h) (blockSucc RD Λ₀⁺ i h)
      (fun a => plusBlock_blockSucc i h a) (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y)
      (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x) (derivedEBlock Q Λ RD Λ₀ i h)
      (derivedEBlock Q (plusLabels Λ Λc j hj) RD Λ₀⁺ i h)
      (fun _ _ _ hpp' => Subtype.ext (Subtype.ext
        (add_left_cancel (congrArg (fun q => q.1.1) hpp'))))
      (coevIsoF_zero hL hQ hκ hP hPL hfin hproj i h)
      (fun _ _ hd => (moduleCapEIsoOfEq hL hQ hκ hP hPL hfin hproj i rfl
        (congrArg Subtype.val hd) _ _).symm))

open Categorification.Diagrams.BicatInterp in
/-- **`coevIsoE` and `coevIsoF` are compatible with the counits of `𝔉_i ⊣ 𝔈_i`** on weight
spaces (Webster, arXiv:1309.3796v3, proof of Proposition 7.22, from Proposition 7.21): the field
`counit` of `RouqFamily.RouqTransData.Compat` for `coevTransData`, assembled from
`CupCap.moduleCapFIsoOfEq_counit` by `TwoRep.blockSum_counit_paste`. -/
theorem coevIso_counit (i : I) {x y : X} (h : x + RD.iX i = y) :
    (blackRouqAdj Λ hRq RD Λ₀ i h).counit ▷ coevApp hL hQ hκ hP hPL hfin hproj y ≫
        (unitIso (coevApp hL hQ hκ hP hPL hfin hproj y)).hom =
      (pasteIso (coevIsoF hL hQ hκ hP hPL hfin hproj i h)
          (coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h)).hom ≫
        coevApp hL hQ hκ hP hPL hfin hproj y ◁
          (blackRouqAdj (plusLabels Λ Λc j hj) hRq RD Λ₀⁺ i h).counit := by
  have : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hP hPL hfin hproj (congrArg Subtype.val h)
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun N => ?_)
  have H := blockSum_counit_paste (blockSucc RD Λ₀ i h) (blockSucc RD Λ₀⁺ i h) pb pb
    (fun a => plusBlock_blockSucc i h a)
    (fun _ _ hβ => derivedAdjOfEq Λ hRq i (blockSucc_eq RD Λ₀ i hβ))
    (fun _ _ hβ => derivedAdjOfEq (plusLabels Λ Λc j hj) hRq i (blockSucc_eq RD Λ₀⁺ i hβ))
    (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x) (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ y)
    (fun _ _ hd => (moduleCapFIsoOfEq hL hQ hκ hP hPL hfin hproj hRq i rfl rfl
        (congrArg Subtype.val hd) _).symm)
    (fun _ _ hd => (moduleCapEIsoOfEq hL hQ hκ hP hPL hfin hproj i rfl
        (congrArg Subtype.val hd) _ _).symm.hom)
    (fun a M => moduleCapFIsoOfEq_counit hL hQ hκ hP hPL hfin hproj hRq i rfl rfl _ _ M) N
  simp only [pasteIso_hom, unitIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    linearCat_comp_hom_app, linearCat_whiskerLeft_hom_app, linearCat_whiskerRight_hom_app,
    linearCat_leftUnitor_hom_hom_app, linearCat_rightUnitor_inv_hom_app,
    linearCat_associator_hom_hom_app, linearCat_associator_inv_hom_app]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact H

/-! ### The coevaluation functor as generator data between the two Rouquier families -/

section Family

open KL3.Diagram StringDiagrams DoubleDiagram

variable {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hPr : CoverRelsNegligible.{0, 0, 0} Λ C hRq (coverDotCentral Λ C hRq)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)
  {P' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc j hj) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C))) k}
  (hPr' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc j hj) C hRq
    (coverDotCentral (plusLabels Λ Λc j hj) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ + 2)) 0 : I ⊕ Fin (ℓ + 2) → ℤ) P')
  (hwf' : P'.WFDom)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))
  (hν₀ : ∀ i, RD.pair (RD.iY i) (ν₀.map RD.iX).sum = ∑ r : Fin 2, (Λc r i : ℤ))

/-- **The coevaluation functor `𝕂` as generator data of a strong transformation** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22): from Webster's derived action for `λ` (weight
`Λ₀`, `Stendhal.blackRouqFamily`) to that for `λ⁺ = plusLabels Λ Λc j hj` (weight
`Λ₀⁺ = Λ₀ + α_{ν₀}`), with components `coevApp` and the isomorphisms `coevIsoE`, `coevIsoF` of
Proposition 7.21. Route hypotheses (tracked): those of `CupCap.moduleCapEIso` (`hL`, `hQ`, `hκ`,
`hP`, `hPL`, `hfin`, `hproj`), those of `blackRouqFamily` for `λ` and `λ⁺` (`hPr`, `hwf`, `hPr'`,
`hwf'`, `hΛ₀`), and `hν₀ : ⟨h_i, α_{ν₀}⟩ = μ(i) + μ*(i)`, which gives the compatibility of
`Λ₀⁺` with `λ⁺` (`CupCap.pair_plusWeight`). -/
def coevTransData :
    RouqFamily.RouqTransData (blackRouqFamily hPr hwf hQ hΛ₀)
      (blackRouqFamily hPr' hwf' hQ (pair_plusWeight (hj := hj) hΛ₀ hν₀)) where
  app := coevApp hL hQ hκ hP hPL hfin hproj
  isoE i _ _ h := coevIsoE hL hQ hκ hP hPL hfin hproj hRq i h
  isoF i _ _ h := coevIsoF hL hQ hκ hP hPL hfin hproj i h

/-- **`coevTransData` is compatible with the upward dots** (Webster, arXiv:1309.3796v3, proof
of Proposition 7.22, from Proposition 7.21): the field `dot` of
`RouqFamily.RouqTransData.Compat`. Route hypotheses (tracked): those of `coevTransData`. -/
theorem coevTransData_dot (i : I) {x y : X} (h : x + RD.iX i = y) :
    (blackRouqFamily hPr hwf hQ hΛ₀).dot i h ▷
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app y ≫
        ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoE i h).hom =
      ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoE i h).hom ≫
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app x ◁
          (blackRouqFamily hPr' hwf' hQ (pair_plusWeight (hj := hj) hΛ₀ hν₀)).dot i h :=
  coevIsoE_dot hL hQ hκ hP hPL hfin hproj hRq i h

open Categorification.Diagrams.BicatInterp in
/-- **`coevTransData` is compatible with the counits of `𝔉_i ⊣ 𝔈_i`** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22, from Proposition 7.21): the field `counit` of
`RouqFamily.RouqTransData.Compat` (`CupCap.coevIso_counit`). Route hypotheses (tracked): those
of `coevTransData`. -/
theorem coevTransData_counit (i : I) {x y : X} (h : x + RD.iX i = y) :
    ((blackRouqFamily hPr hwf hQ hΛ₀).adj i h).counit ▷
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app y ≫
        (unitIso ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀
          hν₀).app y)).hom =
      (pasteIso ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoF i h)
          ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoE i h)).hom ≫
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app y ◁
          ((blackRouqFamily hPr' hwf' hQ (pair_plusWeight (hj := hj) hΛ₀ hν₀)).adj i h).counit :=
  coevIso_counit hL hQ hκ hP hPL hfin hproj hRq i h

/-- **`coevTransData` is compatible with the downward dots** (Webster, arXiv:1309.3796v3, proof
of Proposition 7.22): the field `dotDn` of `RouqFamily.RouqTransData.Compat`, from the fields
`dot` and `counit` (`RouqFamily.RouqTransData.dotDn_of_dot`). Route hypotheses (tracked): those
of `coevTransData`. -/
theorem coevTransData_dotDn (i : I) {x y : X} (h : x + RD.iX i = y) :
    (blackRouqFamily hPr hwf hQ hΛ₀).dotDn i h ▷
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app x ≫
        ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoF i h).hom =
      ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoF i h).hom ≫
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app y ◁
          (blackRouqFamily hPr' hwf' hQ (pair_plusWeight (hj := hj) hΛ₀ hν₀)).dotDn i h :=
  RouqFamily.RouqTransData.dotDn_of_dot _
    (fun i _ _ h => coevTransData_counit hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀
      i h)
    (fun i _ _ h => coevTransData_dot hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀
      i h) i h

open Categorification.Diagrams.BicatInterp in
/-- **`coevTransData` is compatible with the units of `𝔉_i ⊣ 𝔈_i`** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22): the field `unit` of
`RouqFamily.RouqTransData.Compat`, from the field `counit`
(`RouqFamily.RouqTransData.unit_of_counit`). Route hypotheses (tracked): those of
`coevTransData`. -/
theorem coevTransData_unit (i : I) {x y : X} (h : x + RD.iX i = y) :
    ((blackRouqFamily hPr hwf hQ hΛ₀).adj i h).unit ▷
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app x ≫
        (pasteIso
          ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoE i h)
          ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).isoF i h)).hom =
      (unitIso ((coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀
          hν₀).app x)).hom ≫
        (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app x ◁
          ((blackRouqFamily hPr' hwf' hQ (pair_plusWeight (hj := hj) hΛ₀ hν₀)).adj i h).unit :=
  RouqFamily.RouqTransData.unit_of_counit _
    (fun i _ _ h => coevTransData_counit hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀
      i h) i h

open Categorification.Diagrams.BicatInterp in
/-- **`coevTransData` is compatible with the generating 2-morphisms** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22, from Proposition 7.21):
`RouqFamily.RouqTransData.Compat` for `coevTransData`. The fields `dot`,
`dotDn`, `unit` and `counit` are proved (`coevTransData_dot`, `coevTransData_dotDn`,
`coevTransData_unit`, `coevTransData_counit`); `cross` is assembled from its blockwise form
(`CupCap.coevIsoE_cross`); `unitL` and `counitL` follow from `dot`, the same-colour part
of `cross`, `unit` and `counit` by Brundan's formulas for the left adjunctions
(`RouqFamily.RouqTransData.unitL_of_compat`, `RouqFamily.RouqTransData.counitL_of_compat`), and
`crossDn` from `cross` and `counitL` (`RouqFamily.RouqTransData.crossDn_of_cross`).

Route hypotheses (tracked): those of `coevTransData`. -/
theorem coevTransData_compat (Sc : KL3.Diagram.CL.CLScalars C k) :
    (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).Compat Sc :=
  have hdot := fun i {x y : X} (h : x + RD.iX i = y) =>
    coevTransData_dot hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀ i h
  have hunit := fun i {x y : X} (h : x + RD.iX i = y) =>
    coevTransData_unit hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀ i h
  have hcounit := fun i {x y : X} (h : x + RD.iX i = y) =>
    coevTransData_counit hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀ i h
  have hcross := fun (i i' : I) {a b c d : X} (h₁ : a + RD.iX i' = b) (h₂ : b + RD.iX i = d)
      (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX i' = d) =>
    coevIsoE_cross hL hQ hκ hP hPL hfin hproj hRq i i' h₁ h₂ h₃ h₄
  have hcounitL := fun i {x y : X} (h : x + RD.iX i = y) =>
    RouqFamily.RouqTransData.counitL_of_compat hdot
      (fun i _ _ _ h₁ h₂ => hcross i i h₁ h₂ h₁ h₂) hunit hcounit i h
  { dot := fun i _ _ h => hdot i h
    dotDn := fun i _ _ h =>
      coevTransData_dotDn hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀ i h
    cross := hcross
    crossDn := RouqFamily.RouqTransData.crossDn_of_cross _ Sc hcounitL hcross
    unitL := RouqFamily.RouqTransData.unitL_of_counitL _ hcounitL
    unit := fun i _ _ h => hunit i h
    counitL := hcounitL
    counit := fun i _ _ h => hcounit i h }

end Family

end Blocks

end Categorification.Stendhal.CupCap
