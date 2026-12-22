/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.TwoRep.BlockSumTriple
import Categorification.TwoRep.BlockSumGen
import Categorification.Sl2Categorification.NilHeckeAction

/-!
# The nilHecke action on a shift of weight-indexed categories

Let `𝒞 x` (`x ∈ X`, an additive group) be preadditive categories with finite biproducts and
`E_{x,y} : 𝒞 x ⥤ 𝒞 y` additive functors for `x + c = y`. Their block sum
`shiftSum c E : (∀ x, 𝒞 x) ⥤ (∀ x, 𝒞 x)` is the endofunctor `M ↦ (y ↦ E (M (y - c)))` of the
product category, assembled without transport along `y - c + c = y`; the block restriction
`shiftRes F` of functors `F_{x,y} : 𝒞 y ⥤ 𝒞 x` goes the other way, and blockwise adjunctions
`E ⊣ F` give `shiftSum c E ⊣ shiftRes F` (`shiftSumAdj`).

Blockwise dots `E_{x,y} ⟶ E_{x,y}` and crossings `E_{y,z} ∘ E_{x,y} ⟶ E_{y,z} ∘ E_{x,y}` that
satisfy the nilHecke relations of Chuang–Rouquier (arXiv:math/0407205v2, §5.2.1) blockwise
give nilHecke data on `shiftSum c E` (`shiftNilHecke`). Each relation is checked on the
generators of a composite of block sums (`TwoRep.gen₂_ext`, `TwoRep.gen₃_ext`).

This is how a single-colour Rouquier family on weight spaces, such as the cyclotomic family of
Kang–Kashiwara (arXiv:1102.4677v4, §4.2), gives an `𝔰𝔩₂`-action by endofunctors on the
category of all weight-graded objects.

## Main definitions

* `TwoRep.shiftSum`, `TwoRep.shiftRes`, `TwoRep.shiftSumAdj`: the shift functors and their
  adjunction.
* `TwoRep.shiftNilHecke`: the nilHecke data on `shiftSum c E`.
-/

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Limits Sl2

noncomputable section

universe w u v

variable {X : Type w} [AddCommGroup X] (c : X)

instance shift_subsingleton (d : X) : Subsingleton {a : X // a + c = d} :=
  ⟨fun p q => Subtype.ext (add_right_cancel (p.2.trans q.2.symm))⟩

variable {𝒞 : X → Type u} [∀ x, Category.{v} (𝒞 x)] [∀ x, Preadditive (𝒞 x)]
  [∀ x, HasFiniteBiproducts (𝒞 x)]
  (E : ∀ x y : X, x + c = y → 𝒞 x ⥤ 𝒞 y) [∀ x y h, (E x y h).Additive]

/-- The shift functor `M ↦ (y ↦ E (M x))` for `x + c = y`, as a block sum. -/
abbrev shiftSum : (∀ x, 𝒞 x) ⥤ (∀ x, 𝒞 x) := blockSum (fun x => x + c) E

section Adjunction

variable {c} in
/-- The shift `N ↦ (x ↦ F (N (x + c)))` in the other direction, as a block restriction. -/
abbrev shiftRes (F : ∀ x y : X, x + c = y → 𝒞 y ⥤ 𝒞 x) : (∀ x, 𝒞 x) ⥤ (∀ x, 𝒞 x) :=
  blockRes (fun x => x + c) F

/-- Blockwise adjunctions `E ⊣ F` give `shiftSum c E ⊣ shiftRes F`. -/
def shiftSumAdj {F : ∀ x y : X, x + c = y → 𝒞 y ⥤ 𝒞 x} (adj : ∀ x y h, E x y h ⊣ F x y h) :
    shiftSum c E ⊣ shiftRes F :=
  blockAdjunction (fun x => x + c) adj

end Adjunction

variable (dot : ∀ x y (h : x + c = y), E x y h ⟶ E x y h)
  (cross : ∀ x y z (h₁ : x + c = y) (h₂ : y + c = z),
    E x y h₁ ⋙ E y z h₂ ⟶ E x y h₁ ⋙ E y z h₂)

/-- The crossing on blocks, for any intermediate indices. -/
def shiftCrossBlock (a b b' d : X) (h₁ : a + c = b) (h₂ : b + c = d) (h₁' : a + c = b')
    (h₂' : b' + c = d) : E a b h₁ ⋙ E b d h₂ ⟶ E a b' h₁' ⋙ E b' d h₂' :=
  (show b = b' from h₁.symm.trans h₁') ▸ cross a b d h₁ h₂

omit [∀ x, Preadditive (𝒞 x)] [∀ x, HasFiniteBiproducts (𝒞 x)]
  [∀ x y h, (E x y h).Additive] in
theorem shiftCrossBlock_self (a b d : X) (h₁ : a + c = b) (h₂ : b + c = d) :
    shiftCrossBlock c E cross a b b d h₁ h₂ h₁ h₂ = cross a b d h₁ h₂ := rfl

/-- The crossing of the shift functor. -/
def shiftCross : shiftSum c E ⋙ shiftSum c E ⟶ shiftSum c E ⋙ shiftSum c E :=
  blockCross (fun x => x + c) (fun x => x + c) E E (fun x => x + c) (fun x => x + c) E E
    (fun _ => rfl) (shiftCrossBlock c E cross)

theorem gen₂_shiftCross (M : ∀ x, 𝒞 x) (a : X) {b d : X} (h₁ : a + c = b) (h₂ : b + c = d) :
    gen₂ (fun x => x + c) (fun x => x + c) E E M a h₁ h₂ ≫ (shiftCross c E cross).app M d =
      (cross a b d h₁ h₂).app (M a) ≫ gen₂ (fun x => x + c) (fun x => x + c) E E M a h₁ h₂ :=
  gen₂_blockCross (fun x => x + c) (fun x => x + c) E E (fun x => x + c) (fun x => x + c) E E
    (fun _ => rfl) (shiftCrossBlock c E cross) M a h₁ h₂ h₁ h₂

variable (hsq : ∀ a b d (h₁ : a + c = b) (h₂ : b + c = d),
    cross a b d h₁ h₂ ≫ cross a b d h₁ h₂ = 0)
  (hbraid : ∀ a b d e (h₁ : a + c = b) (h₂ : b + c = d) (h₃ : d + c = e),
    Functor.whiskerRight (cross a b d h₁ h₂) (E d e h₃) ≫
        Functor.whiskerLeft (E a b h₁) (cross b d e h₂ h₃) ≫
          Functor.whiskerRight (cross a b d h₁ h₂) (E d e h₃) =
      Functor.whiskerLeft (E a b h₁) (cross b d e h₂ h₃) ≫
        Functor.whiskerRight (cross a b d h₁ h₂) (E d e h₃) ≫
          Functor.whiskerLeft (E a b h₁) (cross b d e h₂ h₃))
  (hxT : ∀ a b d (h₁ : a + c = b) (h₂ : b + c = d),
    cross a b d h₁ h₂ ≫ Functor.whiskerRight (dot a b h₁) (E b d h₂) -
      Functor.whiskerLeft (E a b h₁) (dot b d h₂) ≫ cross a b d h₁ h₂ = 𝟙 _)
  (hTx : ∀ a b d (h₁ : a + c = b) (h₂ : b + c = d),
    Functor.whiskerRight (dot a b h₁) (E b d h₂) ≫ cross a b d h₁ h₂ -
      cross a b d h₁ h₂ ≫ Functor.whiskerLeft (E a b h₁) (dot b d h₂) = 𝟙 _)

include hsq in
theorem shiftCross_comp_self : shiftCross c E cross ≫ shiftCross c E cross = 0 := by
  refine NatTrans.ext (funext fun M => ?_)
  refine gen₂_ext (fun x => x + c) (fun x => x + c) E E fun a b d h₁ h₂ => ?_
  change _ ≫ ((shiftCross c E cross).app M ≫ (shiftCross c E cross).app M) d = _ ≫ 0
  rw [Pi.comp_apply, ← Category.assoc, gen₂_shiftCross, Category.assoc, gen₂_shiftCross,
    ← Category.assoc, ← NatTrans.comp_app, hsq]
  simp

omit [∀ x y h, (E x y h).Additive] in
/-- The whiskered dot on the inner strand, on generators. -/
theorem gen₂_whiskerRight_dot (M : ∀ x, 𝒞 x) (a : X) {b d : X} (h₁ : a + c = b)
    (h₂ : b + c = d) :
    gen₂ (fun x => x + c) (fun x => x + c) E E M a h₁ h₂ ≫
        (Functor.whiskerRight (blockSumMap (fun x => x + c) dot) (shiftSum c E)).app M d =
      (Functor.whiskerRight (dot a b h₁) (E b d h₂)).app (M a) ≫
        gen₂ (fun x => x + c) (fun x => x + c) E E M a h₁ h₂ :=
  gen₂_whiskerRight (fun x => x + c) (fun x => x + c) E dot M a h₁ h₂

omit [∀ x y h, (E x y h).Additive] in
/-- The whiskered dot on the outer strand, on generators. -/
theorem gen₂_whiskerLeft_dot (M : ∀ x, 𝒞 x) (a : X) {b d : X} (h₁ : a + c = b)
    (h₂ : b + c = d) :
    gen₂ (fun x => x + c) (fun x => x + c) E E M a h₁ h₂ ≫
        (Functor.whiskerLeft (shiftSum c E) (blockSumMap (fun x => x + c) dot)).app M d =
      (Functor.whiskerLeft (E a b h₁) (dot b d h₂)).app (M a) ≫
        gen₂ (fun x => x + c) (fun x => x + c) E E M a h₁ h₂ :=
  gen₂_whiskerLeft (fun x => x + c) (fun x => x + c) E dot M a h₁ h₂

include hxT in
theorem shiftCross_xT :
    shiftCross c E cross ≫
        Functor.whiskerRight (blockSumMap (fun x => x + c) dot) (shiftSum c E) -
      Functor.whiskerLeft (shiftSum c E) (blockSumMap (fun x => x + c) dot) ≫
        shiftCross c E cross = 𝟙 _ := by
  refine NatTrans.ext (funext fun M => ?_)
  refine gen₂_ext (fun x => x + c) (fun x => x + c) E E fun a b d h₁ h₂ => ?_
  rw [NatTrans.app_sub, NatTrans.comp_app, NatTrans.comp_app, Pi.sub_apply, Pi.comp_apply,
    Pi.comp_apply, Preadditive.comp_sub, ← Category.assoc, gen₂_shiftCross, Category.assoc,
    gen₂_whiskerRight_dot, ← Category.assoc (gen₂ _ _ _ _ _ _ _ _), gen₂_whiskerLeft_dot,
    Category.assoc, gen₂_shiftCross, ← Category.assoc, ← Category.assoc, ← Preadditive.sub_comp,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.app_sub, hxT]
  simp

include hTx in
theorem shiftCross_Tx :
    Functor.whiskerRight (blockSumMap (fun x => x + c) dot) (shiftSum c E) ≫
        shiftCross c E cross -
      shiftCross c E cross ≫
        Functor.whiskerLeft (shiftSum c E) (blockSumMap (fun x => x + c) dot) = 𝟙 _ := by
  refine NatTrans.ext (funext fun M => ?_)
  refine gen₂_ext (fun x => x + c) (fun x => x + c) E E fun a b d h₁ h₂ => ?_
  rw [NatTrans.app_sub, NatTrans.comp_app, NatTrans.comp_app, Pi.sub_apply, Pi.comp_apply,
    Pi.comp_apply, Preadditive.comp_sub, ← Category.assoc, gen₂_whiskerRight_dot, Category.assoc,
    gen₂_shiftCross, ← Category.assoc (gen₂ _ _ _ _ _ _ _ _), gen₂_shiftCross,
    Category.assoc, gen₂_whiskerLeft_dot, ← Category.assoc, ← Category.assoc,
    ← Preadditive.sub_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.app_sub, hTx]
  simp

/-- Three successive endomorphisms on a generator. -/
theorem gen_comp_three {𝒟 : Type*} [Category 𝒟] {P G : 𝒟} {g : P ⟶ G} {f₁ f₂ f₃ : G ⟶ G}
    {a₁ a₂ a₃ : P ⟶ P} (h₁ : g ≫ f₁ = a₁ ≫ g) (h₂ : g ≫ f₂ = a₂ ≫ g) (h₃ : g ≫ f₃ = a₃ ≫ g) :
    g ≫ f₁ ≫ f₂ ≫ f₃ = (a₁ ≫ a₂ ≫ a₃) ≫ g := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The crossing on the inner two strands of `E³`, on generators. -/
theorem gen₃_whiskerRight_shiftCross (M : ∀ x, 𝒞 x) (a : X) {b d e : X} (h₁ : a + c = b)
    (h₂ : b + c = d) (h₃ : d + c = e) :
    gen₃ (fun x => x + c) (fun x => x + c) (fun x => x + c) E E E M a h₁ h₂ h₃ ≫
        (Functor.whiskerRight (shiftCross c E cross) (shiftSum c E)).app M e =
      (Functor.whiskerRight (cross a b d h₁ h₂) (E d e h₃)).app (M a) ≫
        gen₃ (fun x => x + c) (fun x => x + c) (fun x => x + c) E E E M a h₁ h₂ h₃ :=
  gen₃_whiskerRight _ _ _ E E E (shiftCross c E cross) M a h₁ h₂ h₁ h₂ h₃ (cross a b d h₁ h₂)
    (gen₂_shiftCross c E cross M a h₁ h₂)

/-- The crossing on the outer two strands of `E³`, on generators. -/
theorem gen₃_whiskerLeft_shiftCross (M : ∀ x, 𝒞 x) (a : X) {b d e : X} (h₁ : a + c = b)
    (h₂ : b + c = d) (h₃ : d + c = e) :
    gen₃ (fun x => x + c) (fun x => x + c) (fun x => x + c) E E E M a h₁ h₂ h₃ ≫
        (Functor.whiskerLeft (shiftSum c E) (shiftCross c E cross)).app M e =
      (Functor.whiskerLeft (E a b h₁) (cross b d e h₂ h₃)).app (M a) ≫
        gen₃ (fun x => x + c) (fun x => x + c) (fun x => x + c) E E E M a h₁ h₂ h₃ :=
  gen₃_whiskerLeft _ _ _ E E E (shiftCross c E cross) M a h₁ h₂ h₃ h₂ h₃ (cross b d e h₂ h₃)
    (gen₂_shiftCross c E cross ((shiftSum c E).obj M) b h₂ h₃)

include hbraid in
theorem shiftCross_braid :
    Functor.whiskerRight (shiftCross c E cross) (shiftSum c E) ≫
        Functor.whiskerLeft (shiftSum c E) (shiftCross c E cross) ≫
          Functor.whiskerRight (shiftCross c E cross) (shiftSum c E) =
      Functor.whiskerLeft (shiftSum c E) (shiftCross c E cross) ≫
        Functor.whiskerRight (shiftCross c E cross) (shiftSum c E) ≫
          Functor.whiskerLeft (shiftSum c E) (shiftCross c E cross) := by
  refine NatTrans.ext (funext fun M => ?_)
  refine gen₃_ext (fun x => x + c) (fun x => x + c) (fun x => x + c) E E E
    fun a b d e h₁ h₂ h₃ => ?_
  simp only [NatTrans.comp_app, Pi.comp_apply]
  rw [gen_comp_three (gen₃_whiskerRight_shiftCross c E cross M a h₁ h₂ h₃)
      (gen₃_whiskerLeft_shiftCross c E cross M a h₁ h₂ h₃)
      (gen₃_whiskerRight_shiftCross c E cross M a h₁ h₂ h₃),
    gen_comp_three (gen₃_whiskerLeft_shiftCross c E cross M a h₁ h₂ h₃)
      (gen₃_whiskerRight_shiftCross c E cross M a h₁ h₂ h₃)
      (gen₃_whiskerLeft_shiftCross c E cross M a h₁ h₂ h₃)]
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app,
    hbraid]

include hsq hbraid hxT hTx in
/-- **The nilHecke action on the shift functor**: blockwise dots and crossings satisfying the
nilHecke relations assemble to nilHecke data on `shiftSum c E`. -/
def shiftNilHecke : NilHeckeData (shiftSum c E) where
  X := blockSumMap (fun x => x + c) dot
  T := shiftCross c E cross
  T_mul_T := shiftCross_comp_self c E cross hsq
  braid := shiftCross_braid c E cross hbraid
  x_T_sub := shiftCross_xT c E dot cross hxT
  T_x_sub := shiftCross_Tx c E dot cross hTx

end

end Categorification.TwoRep
