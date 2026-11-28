/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.BlockSum
import Categorification.TwoRep.LinearCat
import Mathlib.CategoryTheory.Bicategory.Free

set_option backward.isDefEq.respectTransparency false

/-!
# Coherence 2-cells of free bicategories in `LinearCat`, and blocks with one summand

In `LinearCat k` (linear categories, linear functors, natural transformations) the associators
and unitors have identity components. Hence the image of every 2-morphism of a free bicategory
under `FreeBicategory.lift` acts on objects by `eqToHom` (`LinearCat.freeLift_map₂_app`), and
a whiskered 2-morphism conjugated by such images acts by the 2-morphism itself
(`LinearCat.freeLift_conj_app`). This is the bookkeeping that computes the action of a
presented 2-category, whose structure maps are images of free coherence 2-cells, on objects.

For block sums (`TwoRep.blockSum`) whose fibre over `d` has exactly one element, the component
at `d` is the single summand (`biproductUniqueIso`), and `blockSum_map_comp_uniqueIso`,
`blockSumMap_app_comp_uniqueIso` compute maps and transformations through it.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace CategoryTheory

theorem eqToHom_comp_comp_eqToHom_self {C : Type*} [Category C] {X : C}
    (h₁ : X = X) (f : X ⟶ X) (h₂ : X = X) : eqToHom h₁ ≫ f ≫ eqToHom h₂ = f := by
  simp

theorem Limits.biproductUniqueIso_hom_eq {C : Type*} [Category C] [HasZeroMorphisms C]
    {J : Type*} [Unique J] (f : J → C) [HasBiproduct f] :
    (biproductUniqueIso f).hom = biproduct.π f default := by
  apply biproduct.hom_ext'
  intro j
  obtain rfl := Unique.eq_default j
  simp only [biproductUniqueIso, biproduct.uniqueUpToIso, Iso.symm_hom, biproduct.ι_π_self]
  erw [biproduct.ι_desc]
  rfl

end CategoryTheory

namespace Categorification.TwoRep

namespace LinearCat

universe w v u u₀ v₀

variable {k : Type w} [CommRing k] {B : Type u₀} [Quiver.{v₀} B]
  (F : Prefunctor B (LinearCat.{w, v, u} k))

omit [Quiver.{v₀} B] in
theorem vcomp_hom_app {C D : LinearCat.{w, v, u} k} {f g h : C ⟶ D} (α : f ⟶ g) (β : g ⟶ h)
    (X : C.carrier) : (α ≫ β).hom.app X = α.hom.app X ≫ β.hom.app X :=
  rfl

theorem freeLiftHom₂_app_eqToHom : ∀ {a b : FreeBicategory B} {f g : a ⟶ b}
    (η : FreeBicategory.Hom₂ f g) (X : (F.obj a).carrier),
    ∃ h, (FreeBicategory.liftHom₂ F η).hom.app X = eqToHom h
  | _, _, _, _, .id _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .associator _ _ _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .associator_inv _ _ _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .left_unitor _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .left_unitor_inv _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .right_unitor _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .right_unitor_inv _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .vcomp η θ, X => by
    obtain ⟨h₁, e₁⟩ := freeLiftHom₂_app_eqToHom η X
    obtain ⟨h₂, e₂⟩ := freeLiftHom₂_app_eqToHom θ X
    refine ⟨h₁.trans h₂, ?_⟩
    change (FreeBicategory.liftHom₂ F η).hom.app X ≫ (FreeBicategory.liftHom₂ F θ).hom.app X = _
    rw [e₁, e₂, eqToHom_trans]
  | _, _, _, _, .whisker_left f η, X => by
    obtain ⟨h₁, e₁⟩ := freeLiftHom₂_app_eqToHom η ((FreeBicategory.liftHom F f).obj.obj X)
    exact ⟨h₁, e₁⟩
  | _, _, _, _, .whisker_right h η, X => by
    obtain ⟨h₁, e₁⟩ := freeLiftHom₂_app_eqToHom η X
    refine ⟨congrArg (FreeBicategory.liftHom F h).obj.obj h₁, ?_⟩
    change (FreeBicategory.liftHom F h).obj.map ((FreeBicategory.liftHom₂ F η).hom.app X) = _
    rw [e₁, eqToHom_map]

theorem freeLift_map₂_app_eqToHom {a b : FreeBicategory B} {f g : a ⟶ b} (η : f ⟶ g)
    (X : (F.obj a).carrier) :
    ∃ h, ((FreeBicategory.lift F).map₂ η).hom.app X = eqToHom h := by
  induction η using Quot.ind with
  | mk η => exact freeLiftHom₂_app_eqToHom F η X

/-- The objects related by the image of a free 2-morphism. -/
theorem freeLift_obj_eq {a b : FreeBicategory B} {f g : a ⟶ b} (η : f ⟶ g)
    (X : (F.obj a).carrier) :
    ((FreeBicategory.lift F).map f).obj.obj X = ((FreeBicategory.lift F).map g).obj.obj X := by
  obtain ⟨h, -⟩ := freeLift_map₂_app_eqToHom F η X
  exact h

/-- **Coherence 2-cells of a free bicategory act by identities in `LinearCat`**: the image of
any 2-morphism of the free bicategory acts on an object by an `eqToHom`. -/
theorem freeLift_map₂_app {a b : FreeBicategory B} {f g : a ⟶ b} (η : f ⟶ g)
    (X : (F.obj a).carrier) :
    ((FreeBicategory.lift F).map₂ η).hom.app X = eqToHom (freeLift_obj_eq F η X) := by
  obtain ⟨h, e⟩ := freeLift_map₂_app_eqToHom F η X
  exact e

/-- A 2-morphism conjugated by images of free 2-morphisms acts by itself, up to `eqToHom`. -/
theorem freeLift_conj_app {a b : FreeBicategory B} {f g g' f' : a ⟶ b} (A : f ⟶ g)
    (K : (FreeBicategory.lift F).map g ⟶ (FreeBicategory.lift F).map g') (B' : g' ⟶ f')
    (X : (F.obj a).carrier) :
    ((FreeBicategory.lift F).map₂ A ≫ K ≫ (FreeBicategory.lift F).map₂ B').hom.app X =
      eqToHom (freeLift_obj_eq F A X) ≫ K.hom.app X ≫ eqToHom (freeLift_obj_eq F B' X) := by
  rw [vcomp_hom_app, vcomp_hom_app, freeLift_map₂_app, freeLift_map₂_app]

end LinearCat

section BlockSum

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {A : Type w₁} {Dd : Type w₂} (s : A → Dd)
  {C : A → Type u₁} [∀ a, Category.{v₁} (C a)] {D : Dd → Type u₂} [∀ d, Category.{v₂} (D d)]
  [∀ d, Finite {a // s a = d}] [∀ d, Preadditive (D d)] [∀ d, HasFiniteBiproducts (D d)]

/-- On a block with one summand, the block sum maps through the summand. -/
theorem blockSum_map_comp_uniqueIso (L : ∀ (a : A) (d : Dd), s a = d → C a ⥤ D d)
    {M M' : ∀ a, C a} (f : M ⟶ M') (d : Dd) [Unique {a // s a = d}] :
    (blockSum s L).map f d ≫
        (biproductUniqueIso fun p : {a // s a = d} => (L p.1 d p.2).obj (M' p.1)).hom =
      (biproductUniqueIso fun p : {a // s a = d} => (L p.1 d p.2).obj (M p.1)).hom ≫
        (L (default : {a // s a = d}).1 d (default : {a // s a = d}).2).map
          (f (default : {a // s a = d}).1) := by
  simp only [biproductUniqueIso_hom_eq]
  exact biproduct.map_π _ _

/-- On a block with one summand, a blockwise transformation acts through the summand. -/
theorem blockSumMap_app_comp_uniqueIso {L L' : ∀ (a : A) (d : Dd), s a = d → C a ⥤ D d}
    (α : ∀ (a : A) (d : Dd) (h : s a = d), L a d h ⟶ L' a d h) (M : ∀ a, C a) (d : Dd)
    [Unique {a // s a = d}] :
    (blockSumMap s α).app M d ≫
        (biproductUniqueIso fun p : {a // s a = d} => (L' p.1 d p.2).obj (M p.1)).hom =
      (biproductUniqueIso fun p : {a // s a = d} => (L p.1 d p.2).obj (M p.1)).hom ≫
        (α (default : {a // s a = d}).1 d (default : {a // s a = d}).2).app
          (M (default : {a // s a = d}).1) := by
  simp only [biproductUniqueIso_hom_eq]
  exact biproduct.map_π (fun p : {a // s a = d} => (α p.1 d p.2).app (M p.1)) default

end BlockSum

end Categorification.TwoRep
