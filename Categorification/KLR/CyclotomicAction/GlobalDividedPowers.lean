/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.TwoRep.BlockSumNilHecke
import Categorification.KLR.CyclotomicAction.GlobalBraid
import Categorification.KLR.CyclotomicAction.GlobalSlides
import Categorification.CategoryTheory.PiAbelian
import Categorification.Sl2Categorification.DividedPowerFunctors
import Categorification.TwoRep.BlockSumExact
import Categorification.KLR.CyclotomicAction.InductionExact
import Categorification.Algebra.InductionAlongDerived

/-!
# Cyclotomic divided powers on all weight-graded modules

The cyclotomic induction and restriction functors on weight spaces (`globalE`, `globalF`)
assemble into endofunctors `totalE i`, `totalF i` of the category `TotalCat` of all
weight-graded cyclotomic modules, the product over `x ∈ X` of the weight spaces
(`TwoRep.shiftSum`, `TwoRep.shiftRes`), with `totalE i ⊣ totalF i`. The dot and minus the
KLR crossing give nilHecke data on `totalE i` (`totalNilHecke`); its relations are those of
`globalCross_sq`, `globalCross_sameBraid` and `globalCross_slide_left_self` /
`globalCross_slide_right_self` (Brundan, arXiv:1501.00350v1, (1.2) and (1.4) for equal
labels). For a field `k`, the divided powers of Chuang–Rouquier (arXiv:math/0407205v2,
§5.2.2) are then endofunctors `totalDivE i n` and `totalDivF i n` with
`totalDivE i n ⊣ totalDivF i n`, both additive and `k`-linear, and Lemma 5.13 gives
`(F_i^{(n)})^{⊕ n!} ≅ (F_i^Λ)ⁿ` and `(E_i^{(n)})^{⊕ n!} ≅ (E_i^Λ)ⁿ`.

Restriction is exact (`globalF_preservesFiniteLimits`, `totalF_preservesFiniteLimits` and the
colimit versions), hence so is `E_i^{(n)}` (the instances of `NilHeckeData.divFunctorRight`).
Exactness of induction, and so of `F_i^{(n)}`, needs the projectivity of the corners of
Kang–Kashiwara, Theorem 4.5, and is not covered here.

Here `F_i^Λ` (induction) is `totalE` and `E_i^Λ` (restriction) is `totalF`, following the
names of `globalE` and `globalF`.

## Main definitions

* `KLR.CyclotomicAction.TotalCat`, `totalE`, `totalF`, `totalAdj`.
* `KLR.CyclotomicAction.totalNilHecke`.
* `KLR.CyclotomicAction.totalDivE`, `totalDivF`, `totalDivAdj`.

## Main results

* `KLR.CyclotomicAction.exists_totalDivE_iso`, `exists_totalDivF_iso`: Chuang–Rouquier,
  Lemma 5.13, on all weight-graded modules.
-/

namespace Categorification.KLR.CyclotomicAction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory TwoRep QuantumGroup

universe u v w u₁

noncomputable section

section CommRing

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X)

/-- Finite biproducts in a weight space (it is abelian). -/
instance (x : X) : HasFiniteBiproducts (weightSpace.{u, v, w} Q a RD Λ x) :=
  Abelian.hasFiniteBiproducts (C := ∀ β : WeightBlocks RD Λ x,
    ModuleCat.{max (max u v) w} (CycKLR k Q a β.1))

/-- **The category of all weight-graded cyclotomic modules**: the product of the weight spaces,
that is of the module categories of all the blocks `R^Λ(β)`. -/
abbrev TotalCat : Type _ := ∀ x : X, (weightSpace.{u, v, w} Q a RD Λ x : Type _)

/-- **Cyclotomic induction `F_i^Λ` as an endofunctor** of the category of all weight-graded
modules. -/
abbrev totalE (i : I) : TotalCat.{u, v, w} Q a RD Λ ⥤ TotalCat.{u, v, w} Q a RD Λ :=
  shiftSum (RD.iX i) fun _ _ h => (globalE Q a RD Λ i h).obj

/-- **Cyclotomic restriction `E_i^Λ` as an endofunctor**. -/
abbrev totalF (i : I) : TotalCat.{u, v, w} Q a RD Λ ⥤ TotalCat.{u, v, w} Q a RD Λ :=
  shiftRes fun _ _ h => (globalF Q a RD Λ i h).obj

/-- **Induction is left adjoint to restriction** on all weight-graded modules. -/
def totalAdj (i : I) : totalE.{u, v, w} Q a RD Λ i ⊣ totalF Q a RD Λ i :=
  shiftSumAdj (RD.iX i) _ fun _ _ h =>
    blockAdjunction (blockSucc RD Λ i h) fun _ _ hβ => indResAdj.{u, v, w} Q a i
      (blockSucc_eq RD Λ i hβ)

/-- Cyclotomic induction on all weight-graded modules is right exact (a left adjoint). -/
instance totalE_preservesFiniteColimits (i : I) :
    PreservesFiniteColimits (totalE.{u, v, w} Q a RD Λ i) :=
  have := (totalAdj.{u, v, w} Q a RD Λ i).isLeftAdjoint
  inferInstance

/-- Cyclotomic restriction on weight spaces is left exact. -/
instance globalF_preservesFiniteLimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteLimits (globalF.{u, v, w} Q a RD Λ i h).obj :=
  haveI : ∀ β : WeightBlocks RD Λ y,
      HasFiniteLimits (ModuleCat.{max (max u v) w} (CycKLR k Q a β.1)) :=
    fun _ => Abelian.hasFiniteLimits
  inferInstanceAs (PreservesFiniteLimits (blockRes (blockSucc RD Λ i h) (resBlock Q a RD Λ i h)))

/-- Cyclotomic restriction on weight spaces is right exact. -/
instance globalF_preservesFiniteColimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteColimits (globalF.{u, v, w} Q a RD Λ i h).obj :=
  haveI : ∀ β : WeightBlocks RD Λ y,
      HasFiniteColimits (ModuleCat.{max (max u v) w} (CycKLR k Q a β.1)) :=
    fun _ => Abelian.hasFiniteColimits
  inferInstanceAs
    (PreservesFiniteColimits (blockRes (blockSucc RD Λ i h) (resBlock Q a RD Λ i h)))

/-- Cyclotomic restriction on all weight-graded modules is left exact. -/
instance totalF_preservesFiniteLimits (i : I) :
    PreservesFiniteLimits (totalF.{u, v, w} Q a RD Λ i) :=
  haveI : ∀ x : X, HasFiniteLimits (weightSpace.{u, v, w} Q a RD Λ x) := fun x =>
    Abelian.hasFiniteLimits (C := ∀ β : WeightBlocks RD Λ x,
      ModuleCat.{max (max u v) w} (CycKLR k Q a β.1))
  inferInstanceAs (PreservesFiniteLimits
    (blockRes (fun x => x + RD.iX i) fun _ _ h => (globalF.{u, v, w} Q a RD Λ i h).obj))

/-- Cyclotomic restriction on all weight-graded modules is right exact. -/
instance totalF_preservesFiniteColimits (i : I) :
    PreservesFiniteColimits (totalF.{u, v, w} Q a RD Λ i) :=
  haveI : ∀ x : X, HasFiniteColimits (weightSpace.{u, v, w} Q a RD Λ x) := fun x =>
    Abelian.hasFiniteColimits (C := ∀ β : WeightBlocks RD Λ x,
      ModuleCat.{max (max u v) w} (CycKLR k Q a β.1))
  inferInstanceAs (PreservesFiniteColimits
    (blockRes (fun x => x + RD.iX i) fun _ _ h => (globalF.{u, v, w} Q a RD Λ i h).obj))

/-- The crossing of the nilHecke action on `F_i^Λ ∘ F_i^Λ`: minus the KLR crossing, the
same-colour convention of `TwoRep.RouqLoc`. -/
abbrev globalNHCross (i : I) {x y z : X} (h₁ : x + RD.iX i = y) (h₂ : y + RD.iX i = z) :
    globalE.{u, v, w} Q a RD Λ i h₁ ≫ globalE Q a RD Λ i h₂ ⟶
      globalE Q a RD Λ i h₁ ≫ globalE Q a RD Λ i h₂ :=
  -globalCross Q a RD Λ i i h₁ h₂ h₁ h₂

/-- `T² = 0` for the nilHecke crossing. -/
theorem globalNHCross_sq (i : I) {x y z : X} (h₁ : x + RD.iX i = y) (h₂ : y + RD.iX i = z) :
    globalNHCross.{u, v, w} Q a RD Λ i h₁ h₂ ≫ globalNHCross Q a RD Λ i h₁ h₂ = 0 := by
  simp [globalCross_sq]

/-- The dot slide `x₀ T - T x₁ = 1` for the nilHecke crossing
(`Sl2.NilHeckeData.x_T_sub`). -/
theorem globalNHCross_slide_left (i : I) {x y z : X} (h₁ : x + RD.iX i = y)
    (h₂ : y + RD.iX i = z) :
    globalNHCross.{u, v, w} Q a RD Λ i h₁ h₂ ≫ globalDot Q a RD Λ i h₁ ▷ globalE Q a RD Λ i h₂ -
      globalE Q a RD Λ i h₁ ◁ globalDot Q a RD Λ i h₂ ≫ globalNHCross Q a RD Λ i h₁ h₂ = 𝟙 _ := by
  rw [← globalCross_slide_left_self.{u, v, w} Q a RD Λ i h₁ h₂]
  simp only [globalNHCross, Preadditive.neg_comp, Preadditive.comp_neg]
  abel

/-- The dot slide `T x₀ - x₁ T = 1` for the nilHecke crossing
(`Sl2.NilHeckeData.T_x_sub`). -/
theorem globalNHCross_slide_right (i : I) {x y z : X} (h₁ : x + RD.iX i = y)
    (h₂ : y + RD.iX i = z) :
    globalDot.{u, v, w} Q a RD Λ i h₁ ▷ globalE Q a RD Λ i h₂ ≫ globalNHCross Q a RD Λ i h₁ h₂ -
      globalNHCross Q a RD Λ i h₁ h₂ ≫ globalE Q a RD Λ i h₁ ◁ globalDot Q a RD Λ i h₂ = 𝟙 _ := by
  rw [← globalCross_slide_right_self.{u, v, w} Q a RD Λ i h₁ h₂]
  simp only [globalNHCross, Preadditive.neg_comp, Preadditive.comp_neg]
  abel

/-- The braid relation for the nilHecke crossing. -/
theorem globalNHCross_braid (i : I) {w₀ w₁ w₂ w₃ : X} (h₁ : w₀ + RD.iX i = w₁)
    (h₂ : w₁ + RD.iX i = w₂) (h₃ : w₂ + RD.iX i = w₃) :
    globalE.{u, v, w} Q a RD Λ i h₁ ◁ globalNHCross Q a RD Λ i h₂ h₃ ≫
      ((α_ (globalE Q a RD Λ i h₁) (globalE Q a RD Λ i h₂) (globalE Q a RD Λ i h₃)).inv ≫
        globalNHCross Q a RD Λ i h₁ h₂ ▷ globalE Q a RD Λ i h₃ ≫
        (α_ (globalE Q a RD Λ i h₁) (globalE Q a RD Λ i h₂) (globalE Q a RD Λ i h₃)).hom) ≫
      globalE Q a RD Λ i h₁ ◁ globalNHCross Q a RD Λ i h₂ h₃ =
    ((α_ (globalE Q a RD Λ i h₁) (globalE Q a RD Λ i h₂) (globalE Q a RD Λ i h₃)).inv ≫
      globalNHCross Q a RD Λ i h₁ h₂ ▷ globalE Q a RD Λ i h₃ ≫
      (α_ (globalE Q a RD Λ i h₁) (globalE Q a RD Λ i h₂) (globalE Q a RD Λ i h₃)).hom) ≫
      globalE Q a RD Λ i h₁ ◁ globalNHCross Q a RD Λ i h₂ h₃ ≫
    ((α_ (globalE Q a RD Λ i h₁) (globalE Q a RD Λ i h₂) (globalE Q a RD Λ i h₃)).inv ≫
      globalNHCross Q a RD Λ i h₁ h₂ ▷ globalE Q a RD Λ i h₃ ≫
      (α_ (globalE Q a RD Λ i h₁) (globalE Q a RD Λ i h₂) (globalE Q a RD Λ i h₃)).hom) := by
  have h := globalCross_sameBraid.{u, v, w} Q a RD Λ i h₁ h₂ h₃
  simp only [globalNHCross, AdditiveWhiskering.whiskerLeft_neg, AdditiveWhiskering.neg_whiskerRight,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
  rw [h]

/-- `globalNHCross_slide_left` on the underlying natural transformations. -/
theorem globalNHCross_slide_left_hom (i : I) {x y z : X} (h₁ : x + RD.iX i = y)
    (h₂ : y + RD.iX i = z) :
    (globalNHCross.{u, v, w} Q a RD Λ i h₁ h₂).hom ≫
        (globalDot Q a RD Λ i h₁ ▷ globalE Q a RD Λ i h₂).hom -
      (globalE Q a RD Λ i h₁ ◁ globalDot Q a RD Λ i h₂).hom ≫
        (globalNHCross Q a RD Λ i h₁ h₂).hom = 𝟙 _ := by
  have h := congrArg (fun φ => φ.hom) (globalNHCross_slide_left.{u, v, w} Q a RD Λ i h₁ h₂)
  exact h

/-- `globalNHCross_slide_right` on the underlying natural transformations. -/
theorem globalNHCross_slide_right_hom (i : I) {x y z : X} (h₁ : x + RD.iX i = y)
    (h₂ : y + RD.iX i = z) :
    (globalDot.{u, v, w} Q a RD Λ i h₁ ▷ globalE Q a RD Λ i h₂).hom ≫
        (globalNHCross Q a RD Λ i h₁ h₂).hom -
      (globalNHCross Q a RD Λ i h₁ h₂).hom ≫
        (globalE Q a RD Λ i h₁ ◁ globalDot Q a RD Λ i h₂).hom = 𝟙 _ := by
  have h := congrArg (fun φ => φ.hom) (globalNHCross_slide_right.{u, v, w} Q a RD Λ i h₁ h₂)
  exact h

/-- **The nilHecke action on cyclotomic induction** `F_i^Λ`, as an endofunctor of all
weight-graded modules: the dot of `ind` and minus the KLR crossing on each block. -/
def totalNilHecke (i : I) : Sl2.NilHeckeData (totalE.{u, v, w} Q a RD Λ i) :=
  shiftNilHecke (RD.iX i) (fun _ _ h => (globalE Q a RD Λ i h).obj)
    (fun _ _ h => (globalDot Q a RD Λ i h).hom)
    (fun _ _ _ h₁ h₂ => (globalNHCross Q a RD Λ i h₁ h₂).hom)
    (fun _ _ _ h₁ h₂ => congrArg (fun φ => φ.hom) (globalNHCross_sq Q a RD Λ i h₁ h₂))
    (fun _ _ _ _ h₁ h₂ h₃ => by
      refine NatTrans.ext (funext fun M => ?_)
      have hM := congrArg (fun φ => φ.hom.app M) (globalNHCross_braid Q a RD Λ i h₁ h₂ h₃)
      exact hM.symm)
    (fun _ _ _ h₁ h₂ => by
      refine NatTrans.ext (funext fun M => ?_)
      have hM := congrArg (fun φ => φ.app M) (globalNHCross_slide_left_hom Q a RD Λ i h₁ h₂)
      simp only [NatTrans.app_sub, NatTrans.comp_app] at hM ⊢
      exact hM)
    (fun _ _ _ h₁ h₂ => by
      refine NatTrans.ext (funext fun M => ?_)
      have hM := congrArg (fun φ => φ.app M) (globalNHCross_slide_right_hom Q a RD Λ i h₁ h₂)
      simp only [NatTrans.app_sub, NatTrans.comp_app] at hM ⊢
      exact hM)

end CommRing

section Field

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X)

/-- The instances below restate those of block sums and restrictions for the preadditive
structure that the abelian structure of `TotalCat` induces. -/
instance totalE_additive (i : I) : (totalE.{u, v, w} Q a RD Λ i).Additive :=
  blockSum_additive (fun x => x + RD.iX i) fun _ _ h => (globalE Q a RD Λ i h).obj

instance totalE_linear (i : I) : (totalE.{u, v, w} Q a RD Λ i).Linear k :=
  blockSum_linear (fun x => x + RD.iX i) (fun _ _ h => (globalE Q a RD Λ i h).obj) k

instance totalF_additive (i : I) : (totalF.{u, v, w} Q a RD Λ i).Additive :=
  blockRes_additive (s := fun x => x + RD.iX i) (R := fun _ _ h => (globalF Q a RD Λ i h).obj)

instance totalF_linear (i : I) : (totalF.{u, v, w} Q a RD Λ i).Linear k :=
  blockRes_linear (s := fun x => x + RD.iX i) k
    (R := fun _ _ h => (globalF Q a RD Λ i h).obj)

variable {Q a} in
/-- **Cyclotomic induction on weight spaces is left exact** (Kang–Kashiwara, arXiv:1102.4677v4,
Theorem 4.5): `Q` symmetric with unit constant leading coefficients and `a_i` monic. -/
theorem globalE_preservesFiniteLimits (hsym : KLRSymm Q)
    (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
    (i : I) (ha : (a i).Monic) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteLimits (globalE.{u, v, w} Q a RD Λ i h).obj :=
  haveI : ∀ β : WeightBlocks RD Λ x,
      HasFiniteLimits (ModuleCat.{max (max u v) w} (CycKLR k Q a β.1)) :=
    fun _ => Abelian.hasFiniteLimits
  blockSum_preservesFiniteLimits (blockSucc RD Λ i h) (indBlock Q a RD Λ i h)
    fun _ _ hβ => ind_preservesFiniteLimits a hsym hQ i ha (blockSucc_eq RD Λ i hβ)

variable {Q a} in
/-- **Cyclotomic induction `F_i^Λ` on all weight-graded modules is left exact**
(Kang–Kashiwara, Theorem 4.5). -/
theorem totalE_preservesFiniteLimits (hsym : KLRSymm Q)
    (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
    (i : I) (ha : (a i).Monic) : PreservesFiniteLimits (totalE.{u, v, w} Q a RD Λ i) :=
  haveI : ∀ x : X, HasFiniteLimits (weightSpace.{u, v, w} Q a RD Λ x) := fun x =>
    Abelian.hasFiniteLimits (C := ∀ β : WeightBlocks RD Λ x,
      ModuleCat.{max (max u v) w} (CycKLR k Q a β.1))
  blockSum_preservesFiniteLimits (fun x => x + RD.iX i)
    (fun _ _ h => (globalE.{u, v, w} Q a RD Λ i h).obj)
    fun _ _ h => globalE_preservesFiniteLimits RD Λ hsym hQ i ha h

/-- **Divided powers `F_i^{(n)}` of cyclotomic induction** on all weight-graded modules
(Chuang–Rouquier, arXiv:math/0407205v2, §5.2.2). -/
abbrev totalDivE (i : I) (n : ℕ) : TotalCat.{u, v, w} Q a RD Λ ⥤ TotalCat.{u, v, w} Q a RD Λ :=
  (totalNilHecke Q a RD Λ i).divFunctor k n

/-- **Divided powers `E_i^{(n)}` of cyclotomic restriction**: the image of the idempotent
mate to the one defining `F_i^{(n)}`. -/
abbrev totalDivF (i : I) (n : ℕ) : TotalCat.{u, v, w} Q a RD Λ ⥤ TotalCat.{u, v, w} Q a RD Λ :=
  (totalNilHecke Q a RD Λ i).divFunctorRight k (totalAdj Q a RD Λ i) n

/-- **`F_i^{(n)} ⊣ E_i^{(n)}`** on all weight-graded modules. -/
def totalDivAdj (i : I) (n : ℕ) : totalDivE.{u, v, w} Q a RD Λ i n ⊣ totalDivF Q a RD Λ i n :=
  (totalNilHecke Q a RD Λ i).divAdjunctionRight k (totalAdj Q a RD Λ i) n

attribute [local instance] Sl2.hasFiniteBiproducts_functor in
/-- **Chuang–Rouquier, Lemma 5.13**, for cyclotomic induction on all weight-graded modules:
`(F_i^{(n)})^{⊕ n!} ≅ (F_i^Λ)ⁿ`. -/
theorem exists_totalDivE_iso (i : I) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n.factorial ∧
      Nonempty ((⨁ fun _ : J => totalDivE.{u, v, w} Q a RD Λ i n) ≅
        Sl2.Epow (totalE Q a RD Λ i) n) :=
  (totalNilHecke Q a RD Λ i).exists_divFunctorIso k n

attribute [local instance] Sl2.hasFiniteBiproducts_functor in
/-- **Chuang–Rouquier, Lemma 5.13**, for cyclotomic restriction on all weight-graded modules:
`(E_i^{(n)})^{⊕ n!} ≅ (E_i^Λ)ⁿ`. -/
theorem exists_totalDivF_iso (i : I) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n.factorial ∧
      Nonempty ((⨁ fun _ : J => totalDivF.{u, v, w} Q a RD Λ i n) ≅
        Sl2.leftPow (totalF Q a RD Λ i) n) :=
  (totalNilHecke Q a RD Λ i).exists_divFunctorRightIso k (totalAdj Q a RD Λ i) n

variable {Q a} in
/-- **`F_i^{(n)}` is exact** on all weight-graded modules (Kang–Kashiwara, Theorem 4.5):
`Q` symmetric with unit constant leading coefficients and `a_i` monic. -/
theorem totalDivE_preservesFiniteLimits (hsym : KLRSymm Q)
    (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
    (i : I) (ha : (a i).Monic) (n : ℕ) :
    PreservesFiniteLimits (totalDivE.{u, v, w} Q a RD Λ i n) :=
  have := totalE_preservesFiniteLimits RD Λ hsym hQ i ha
  inferInstance

variable {Q a} in
/-- `F_i^{(n)}` is right exact on all weight-graded modules (its proof, as an image of an
idempotent on `(F_i^Λ)ⁿ`, uses that `F_i^Λ` is exact). -/
theorem totalDivE_preservesFiniteColimits (hsym : KLRSymm Q)
    (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
    (i : I) (ha : (a i).Monic) (n : ℕ) :
    PreservesFiniteColimits (totalDivE.{u, v, w} Q a RD Λ i n) :=
  have := totalE_preservesFiniteLimits RD Λ hsym hQ i ha
  inferInstance

end Field

end

end Categorification.KLR.CyclotomicAction
