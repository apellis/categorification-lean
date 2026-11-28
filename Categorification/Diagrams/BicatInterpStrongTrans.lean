/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Diagrams.BicatInterpAdmissiblePseudo
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Strong transformations out of a presented 2-category from generator data

Let `M`, `M'` be two models of an even signature `S` in a bicategory `C`, with generator images
`G`, `G'` that respect the relations of a presentation `P`, and let `F`, `F'` be the
pseudofunctors `RevBicat P.Bicat ⥤ᵖ C` they define (`admissiblePseudofunctor`). A strong
transformation `F ⟶ F'` is determined by generator data, and every such datum extends:

* components `app x : M.obj x ⟶ M'.obj x` for every region;
* for every strand `c` (a colour between two regions), an invertible 2-morphism
  `M(c) ≫ app y ≅ app x ≫ M'(c)` (`ModelTrans.strand`);
* for every generator, the compatibility of its two images with these isomorphisms
  (`ModelTrans.IsNat` of `G.gen` and `G'.gen`).

The isomorphisms on strands extend to every word by pasting (`ModelTrans.nat`), first for the
free bicategory on the quiver of regions, where every free 2-morphism is compatible
(`ModelTrans.isNat_lift_map₂`), and then to every diagram, layer by layer
(`ModelTrans.isNat_admissibleChain`), and by linearity to the presented category
(`ModelTrans.isNat_admissibleMap`).

This is the standard fact that a strong transformation out of a presented 2-category is given
on generators (cf. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, proof of Proposition 7.22, where a functor commuting with the generating
1-morphisms and 2-morphisms of `Ũ` is strongly equivariant).

## Main definitions

* `ModelTrans`: the generator data; `ModelTrans.nat` its extension to free 1-morphisms.
* `ModelTrans.IsNat`: compatibility of a pair of 2-morphisms with the extended isomorphisms.
* `ModelTrans.strongTrans`: the strong transformation `admissiblePseudofunctor G hrel ⟶
  admissiblePseudofunctor G' hrel'`, given `IsNat` on every generator.
-/

noncomputable section

namespace Categorification.Diagrams.BicatInterp

open CategoryTheory Bicategory StringDiagrams PresPseudo

universe w₁ w₂ u₀ u₁ u₂ v₂

variable {S : Signature.{u₀, u₁, u₂}} {C : Type w₁} [Bicategory.{w₂, v₂} C]

/-- **Generator data of a strong transformation between two models**: a component for every
region and, for every strand, an invertible 2-morphism comparing its two images. -/
structure ModelTrans (M M' : Model S C) where
  /-- The component at a region. -/
  app : (x : S.Region) → M.obj x ⟶ M'.obj x
  /-- The naturality isomorphism at a strand. -/
  strand : ∀ {x y : RQ S} (c : x ⟶ y), M.pre.map c ≫ app y ≅ app x ≫ M'.pre.map c

/-! ### Pasting in a bicategory -/

section Paste

variable {X Y Z W X' Y' Z' W' X'' Y'' Z'' : C}

/-- The pasting of two naturality squares. -/
def pasteIso {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X' ⟶ Y'} {G' : Y' ⟶ Z'} {aX : X ⟶ X'}
    {aY : Y ⟶ Y'} {aZ : Z ⟶ Z'} (νF : F ≫ aY ≅ aX ≫ F') (νG : G ≫ aZ ≅ aY ≫ G') :
    (F ≫ G) ≫ aZ ≅ aX ≫ (F' ≫ G') :=
  α_ _ _ _ ≪≫ whiskerLeftIso F νG ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso νF G' ≪≫ α_ _ _ _

/-- The naturality square of an identity. -/
def unitIso (aX : X ⟶ X') : 𝟙 X ≫ aX ≅ aX ≫ 𝟙 X' := λ_ aX ≪≫ (ρ_ aX).symm

theorem pasteIso_hom {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X' ⟶ Y'} {G' : Y' ⟶ Z'} {aX : X ⟶ X'}
    {aY : Y ⟶ Y'} {aZ : Z ⟶ Z'} (νF : F ≫ aY ≅ aX ≫ F') (νG : G ≫ aZ ≅ aY ≫ G') :
    (pasteIso νF νG).hom =
      (α_ _ _ _).hom ≫ F ◁ νG.hom ≫ (α_ _ _ _).inv ≫ νF.hom ▷ G' ≫ (α_ _ _ _).hom := by
  simp [pasteIso]

theorem paste_whiskerLeft {F : X ⟶ Y} {G H : Y ⟶ Z} {F' : X' ⟶ Y'}
    {G' H' : Y' ⟶ Z'} {aX : X ⟶ X'} {aY : Y ⟶ Y'} {aZ : Z ⟶ Z'}
    (νF : F ≫ aY ≅ aX ≫ F') (νG : G ≫ aZ ≅ aY ≫ G') (νH : H ≫ aZ ≅ aY ≫ H')
    {φ : G ⟶ H} {φ' : G' ⟶ H'} (hφ : φ ▷ aZ ≫ νH.hom = νG.hom ≫ aY ◁ φ') :
    (F ◁ φ) ▷ aZ ≫ (pasteIso νF νH).hom = (pasteIso νF νG).hom ≫ aX ◁ (F' ◁ φ') := by
  simp only [pasteIso_hom, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hφ, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

theorem paste_whiskerRight {F G : X ⟶ Y} {H : Y ⟶ Z} {F' G' : X' ⟶ Y'}
    {H' : Y' ⟶ Z'} {aX : X ⟶ X'} {aY : Y ⟶ Y'} {aZ : Z ⟶ Z'}
    (νF : F ≫ aY ≅ aX ≫ F') (νG : G ≫ aY ≅ aX ≫ G') (νH : H ≫ aZ ≅ aY ≫ H')
    {φ : F ⟶ G} {φ' : F' ⟶ G'} (hφ : φ ▷ aY ≫ νG.hom = νF.hom ≫ aX ◁ φ') :
    (φ ▷ H) ▷ aZ ≫ (pasteIso νG νH).hom = (pasteIso νF νH).hom ≫ aX ◁ (φ' ▷ H') := by
  simp only [pasteIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hφ,
    comp_whiskerRight_assoc, associator_naturality_middle]

theorem paste_associator {F : X ⟶ Y} {G : Y ⟶ Z} {H : Z ⟶ W} {F' : X' ⟶ Y'} {G' : Y' ⟶ Z'}
    {H' : Z' ⟶ W'} {aX : X ⟶ X'} {aY : Y ⟶ Y'} {aZ : Z ⟶ Z'} {aW : W ⟶ W'}
    (νF : F ≫ aY ≅ aX ≫ F') (νG : G ≫ aZ ≅ aY ≫ G') (νH : H ≫ aW ≅ aZ ≫ H') :
    (α_ F G H).hom ▷ aW ≫ (pasteIso νF (pasteIso νG νH)).hom =
      (pasteIso (pasteIso νF νG) νH).hom ≫ aX ◁ (α_ F' G' H').hom := by
  simp only [pasteIso_hom]
  bicategory

theorem paste_associator_inv {F : X ⟶ Y} {G : Y ⟶ Z} {H : Z ⟶ W} {F' : X' ⟶ Y'}
    {G' : Y' ⟶ Z'} {H' : Z' ⟶ W'} {aX : X ⟶ X'} {aY : Y ⟶ Y'} {aZ : Z ⟶ Z'} {aW : W ⟶ W'}
    (νF : F ≫ aY ≅ aX ≫ F') (νG : G ≫ aZ ≅ aY ≫ G') (νH : H ≫ aW ≅ aZ ≫ H') :
    (α_ F G H).inv ▷ aW ≫ (pasteIso (pasteIso νF νG) νH).hom =
      (pasteIso νF (pasteIso νG νH)).hom ≫ aX ◁ (α_ F' G' H').inv := by
  simp only [pasteIso_hom]
  bicategory

theorem paste_rightUnitor {F : X ⟶ Y} {F' : X' ⟶ Y'} {aX : X ⟶ X'} {aY : Y ⟶ Y'}
    (νF : F ≫ aY ≅ aX ≫ F') :
    (ρ_ F).hom ▷ aY ≫ νF.hom = (pasteIso νF (unitIso aY)).hom ≫ aX ◁ (ρ_ F').hom := by
  simp only [pasteIso_hom, unitIso, Iso.trans_hom, Iso.symm_hom]
  rw [whiskerRight_id]
  bicategory

theorem paste_rightUnitor_inv {F : X ⟶ Y} {F' : X' ⟶ Y'} {aX : X ⟶ X'} {aY : Y ⟶ Y'}
    (νF : F ≫ aY ≅ aX ≫ F') :
    (ρ_ F).inv ▷ aY ≫ (pasteIso νF (unitIso aY)).hom = νF.hom ≫ aX ◁ (ρ_ F').inv := by
  simp only [pasteIso_hom, unitIso, Iso.trans_hom, Iso.symm_hom]
  rw [whiskerRight_id]
  bicategory

theorem paste_leftUnitor {F : X ⟶ Y} {F' : X' ⟶ Y'} {aX : X ⟶ X'} {aY : Y ⟶ Y'}
    (νF : F ≫ aY ≅ aX ≫ F') :
    (λ_ F).hom ▷ aY ≫ νF.hom = (pasteIso (unitIso aX) νF).hom ≫ aX ◁ (λ_ F').hom := by
  simp only [pasteIso_hom, unitIso, Iso.trans_hom, Iso.symm_hom]
  rw [id_whiskerLeft]
  bicategory

theorem paste_leftUnitor_inv {F : X ⟶ Y} {F' : X' ⟶ Y'} {aX : X ⟶ X'} {aY : Y ⟶ Y'}
    (νF : F ≫ aY ≅ aX ≫ F') :
    (λ_ F).inv ▷ aY ≫ (pasteIso (unitIso aX) νF).hom = νF.hom ≫ aX ◁ (λ_ F').inv := by
  simp only [pasteIso_hom, unitIso, Iso.trans_hom, Iso.symm_hom]
  rw [id_whiskerLeft]
  bicategory

/-- The vertical composite of two naturality squares (components `a₁ ≫ a₂`). -/
def vcompIso {F : X ⟶ Y} {F' : X' ⟶ Y'} {F'' : X'' ⟶ Y''} {a₁X : X ⟶ X'} {a₁Y : Y ⟶ Y'}
    {a₂X : X' ⟶ X''} {a₂Y : Y' ⟶ Y''} (ν₁ : F ≫ a₁Y ≅ a₁X ≫ F') (ν₂ : F' ≫ a₂Y ≅ a₂X ≫ F'') :
    F ≫ (a₁Y ≫ a₂Y) ≅ (a₁X ≫ a₂X) ≫ F'' :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ν₁ a₂Y ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso a₁X ν₂ ≪≫
    (α_ _ _ _).symm

theorem vcompIso_hom {F : X ⟶ Y} {F' : X' ⟶ Y'} {F'' : X'' ⟶ Y''} {a₁X : X ⟶ X'}
    {a₁Y : Y ⟶ Y'} {a₂X : X' ⟶ X''} {a₂Y : Y' ⟶ Y''} (ν₁ : F ≫ a₁Y ≅ a₁X ≫ F')
    (ν₂ : F' ≫ a₂Y ≅ a₂X ≫ F'') :
    (vcompIso ν₁ ν₂).hom =
      (α_ _ _ _).inv ≫ ν₁.hom ▷ a₂Y ≫ (α_ _ _ _).hom ≫ a₁X ◁ ν₂.hom ≫ (α_ _ _ _).inv := by
  simp [vcompIso]

/-- **Compatibility is stable under vertical composition** of naturality squares. -/
theorem nat_vcomp {F G : X ⟶ Y} {F' G' : X' ⟶ Y'} {F'' G'' : X'' ⟶ Y''} {a₁X : X ⟶ X'}
    {a₁Y : Y ⟶ Y'} {a₂X : X' ⟶ X''} {a₂Y : Y' ⟶ Y''} {ν₁F : F ≫ a₁Y ≅ a₁X ≫ F'}
    {ν₁G : G ≫ a₁Y ≅ a₁X ≫ G'} {ν₂F : F' ≫ a₂Y ≅ a₂X ≫ F''} {ν₂G : G' ≫ a₂Y ≅ a₂X ≫ G''}
    {φ : F ⟶ G} {φ' : F' ⟶ G'} {φ'' : F'' ⟶ G''}
    (h₁ : φ ▷ a₁Y ≫ ν₁G.hom = ν₁F.hom ≫ a₁X ◁ φ')
    (h₂ : φ' ▷ a₂Y ≫ ν₂G.hom = ν₂F.hom ≫ a₂X ◁ φ'') :
    φ ▷ (a₁Y ≫ a₂Y) ≫ (vcompIso ν₁G ν₂G).hom =
      (vcompIso ν₁F ν₂F).hom ≫ (a₁X ≫ a₂X) ◁ φ'' := by
  simp only [vcompIso_hom]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h₂,
    whiskerLeft_comp_assoc, associator_inv_naturality_right]
  simp only [Category.assoc]

theorem pasteIso_vcomp {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X' ⟶ Y'} {G' : Y' ⟶ Z'}
    {F'' : X'' ⟶ Y''} {G'' : Y'' ⟶ Z''} {a₁X : X ⟶ X'} {a₁Y : Y ⟶ Y'} {a₁Z : Z ⟶ Z'}
    {a₂X : X' ⟶ X''} {a₂Y : Y' ⟶ Y''} {a₂Z : Z' ⟶ Z''} (ν₁F : F ≫ a₁Y ≅ a₁X ≫ F')
    (ν₁G : G ≫ a₁Z ≅ a₁Y ≫ G') (ν₂F : F' ≫ a₂Y ≅ a₂X ≫ F'') (ν₂G : G' ≫ a₂Z ≅ a₂Y ≫ G'') :
    pasteIso (vcompIso ν₁F ν₂F) (vcompIso ν₁G ν₂G) =
      vcompIso (pasteIso ν₁F ν₁G) (pasteIso ν₂F ν₂G) := by
  ext
  simp only [pasteIso_hom, vcompIso_hom]
  calc _ = 𝟙 ((F ≫ G) ≫ (a₁Z ≫ a₂Z)) ⊗≫ F ◁ ν₁G.hom ▷ a₂Z ⊗≫
        ((F ≫ a₁Y) ◁ ν₂G.hom ≫ ν₁F.hom ▷ (a₂Y ≫ G'')) ⊗≫
        a₁X ◁ ν₂F.hom ▷ G'' ⊗≫ 𝟙 ((a₁X ≫ a₂X) ≫ (F'' ≫ G'')) := by bicategory
    _ = 𝟙 ((F ≫ G) ≫ (a₁Z ≫ a₂Z)) ⊗≫ F ◁ ν₁G.hom ▷ a₂Z ⊗≫
        (ν₁F.hom ▷ (G' ≫ a₂Z) ≫ (a₁X ≫ F') ◁ ν₂G.hom) ⊗≫
        a₁X ◁ ν₂F.hom ▷ G'' ⊗≫ 𝟙 ((a₁X ≫ a₂X) ≫ (F'' ≫ G'')) := by
          rw [whisker_exchange]
    _ = _ := by bicategory

theorem unitIso_vcomp (a₁ : X ⟶ X') (a₂ : X' ⟶ X'') :
    unitIso (a₁ ≫ a₂) = vcompIso (unitIso a₁) (unitIso a₂) := by
  ext
  simp only [unitIso, vcompIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  bicategory

end Paste

namespace ModelTrans

variable {M M' : Model S C} (τ : ModelTrans M M')

/-- The component at an object of the free bicategory on the quiver of regions. -/
abbrev appF (a : FB S) : M.lift.obj a ⟶ M'.lift.obj a := τ.app a

/-- **The naturality isomorphism on a free 1-morphism**, by pasting the isomorphisms of its
strands. -/
def nat : ∀ {a b : FB S} (p : a ⟶ b),
    M.lift.map p ≫ τ.appF b ≅ τ.appF a ≫ M'.lift.map p
  | _, _, FreeBicategory.Hom.of c => τ.strand c
  | _, _, FreeBicategory.Hom.id a => unitIso (τ.appF a)
  | _, _, FreeBicategory.Hom.comp f g => pasteIso (nat f) (nat g)

theorem nat_id (a : FB S) : τ.nat (𝟙 a) = unitIso (τ.appF a) := rfl

theorem nat_comp {a b c : FB S} (f : a ⟶ b) (g : b ⟶ c) :
    τ.nat (f ≫ g) = pasteIso (τ.nat f) (τ.nat g) := rfl

theorem nat_fw_nil (s : S.Region) (h : S.ok s []) :
    τ.nat (fw s [] s h rfl) = unitIso (τ.appF (fo s)) := rfl

theorem nat_fw_single (s : S.Region) (c : S.Colour) (t : S.Region) (h : S.ok s [c])
    (e : S.endR s [c] = t) :
    τ.nat (fw s [c] t h e) = τ.strand (show rq t ⟶ rq s from ⟨c, e, h.1⟩) := rfl

theorem nat_fw_pair (s : S.Region) (c c' : S.Colour) (t : S.Region) (h : S.ok s [c, c'])
    (e : S.endR s [c, c'] = t) :
    τ.nat (fw s [c, c'] t h e) =
      pasteIso (τ.strand (show rq t ⟶ rq (S.colourTgt c) from ⟨c', e, h.2.1⟩))
        (τ.strand (show rq (S.colourTgt c) ⟶ rq s from ⟨c, rfl, h.1⟩)) := rfl

/-- **Compatibility of a pair of 2-morphisms** `φ` (between images under `M`) and `φ'` (between
the corresponding images under `M'`) with the naturality isomorphisms. -/
def IsNat {a b : FB S} {p q : a ⟶ b} (φ : M.lift.map p ⟶ M.lift.map q)
    (φ' : M'.lift.map p ⟶ M'.lift.map q) : Prop :=
  φ ▷ τ.appF b ≫ (τ.nat q).hom = (τ.nat p).hom ≫ τ.appF a ◁ φ'

variable {τ}

theorem IsNat.id {a b : FB S} (p : a ⟶ b) : τ.IsNat (𝟙 (M.lift.map p)) (𝟙 (M'.lift.map p)) := by
  unfold IsNat
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem IsNat.comp {a b : FB S} {p q r : a ⟶ b} {φ : M.lift.map p ⟶ M.lift.map q}
    {φ' : M'.lift.map p ⟶ M'.lift.map q} {ψ : M.lift.map q ⟶ M.lift.map r}
    {ψ' : M'.lift.map q ⟶ M'.lift.map r} (h₁ : τ.IsNat φ φ') (h₂ : τ.IsNat ψ ψ') :
    τ.IsNat (φ ≫ ψ) (φ' ≫ ψ') := by
  unfold IsNat at *
  rw [comp_whiskerRight, Category.assoc, h₂, reassoc_of% h₁, whiskerLeft_comp]

theorem IsNat.whiskerLeft {a b c : FB S} (f : a ⟶ b) {g h : b ⟶ c}
    {φ : M.lift.map g ⟶ M.lift.map h} {φ' : M'.lift.map g ⟶ M'.lift.map h}
    (hφ : τ.IsNat φ φ') :
    τ.IsNat (p := f ≫ g) (q := f ≫ h) (M.lift.map f ◁ φ) (M'.lift.map f ◁ φ') :=
  paste_whiskerLeft (τ.nat f) (τ.nat g) (τ.nat h) hφ

theorem IsNat.whiskerRight {a b c : FB S} {f g : a ⟶ b} (h : b ⟶ c)
    {φ : M.lift.map f ⟶ M.lift.map g} {φ' : M'.lift.map f ⟶ M'.lift.map g}
    (hφ : τ.IsNat φ φ') :
    τ.IsNat (p := f ≫ h) (q := g ≫ h) (φ ▷ M.lift.map h) (φ' ▷ M'.lift.map h) :=
  paste_whiskerRight (τ.nat f) (τ.nat g) (τ.nat h) hφ

theorem IsNat.midK {a b c d : FB S} (p : a ⟶ b) (q : c ⟶ d) {x y : b ⟶ c}
    {g : M.lift.map x ⟶ M.lift.map y} {g' : M'.lift.map x ⟶ M'.lift.map y}
    (h : τ.IsNat g g') :
    τ.IsNat (p := p ≫ (x ≫ q)) (q := p ≫ (y ≫ q)) (midK M p q g) (midK M' p q g') :=
  IsNat.whiskerLeft p (IsNat.whiskerRight q h)

/-- **Every free 2-morphism is compatible** with the naturality isomorphisms. -/
theorem isNat_lift_map₂ {a b : FB S} {p q : a ⟶ b} (η : p ⟶ q) :
    τ.IsNat (M.lift.map₂ η) (M'.lift.map₂ η) := by
  induction η using Quot.ind with
  | mk h =>
    induction h with
    | id p => exact IsNat.id p
    | vcomp η θ h₁ h₂ => exact IsNat.comp h₁ h₂
    | whisker_left f η h => exact IsNat.whiskerLeft f h
    | whisker_right h η hη => exact IsNat.whiskerRight h hη
    | associator f g h => exact paste_associator (τ.nat f) (τ.nat g) (τ.nat h)
    | associator_inv f g h => exact paste_associator_inv (τ.nat f) (τ.nat g) (τ.nat h)
    | right_unitor f => exact paste_rightUnitor (τ.nat f)
    | right_unitor_inv f => exact paste_rightUnitor_inv (τ.nat f)
    | left_unitor f => exact paste_leftUnitor (τ.nat f)
    | left_unitor_inv f => exact paste_leftUnitor_inv (τ.nat f)


/-! ### Layers and chains -/

section Layers

variable (G : GenImg M) (G' : GenImg M')

variable (τ) in
/-- **Compatibility on generators**: for every generator, read between any regions, its images
under `G` and `G'` are compatible with the naturality isomorphisms. -/
def GenNat : Prop :=
  ∀ (g : S.Gen) (a b : S.Region) (ha : S.left g = a) (hb : S.right g = b)
    (hd : S.ok a (S.dom g)) (hde : S.endR a (S.dom g) = b) (hc : S.ok a (S.cod g))
    (hce : S.endR a (S.cod g) = b),
    τ.IsNat (p := fw a (S.dom g) b hd hde) (q := fw a (S.cod g) b hc hce)
      (G.gen g a b ha hb hd hde hc hce) (G'.gen g a b ha hb hd hde hc hce)

variable {G G'} (hG : τ.GenNat G G')
include hG

/-- The image of a layer is compatible with the naturality isomorphisms. -/
theorem isNat_coreC {s₀ t₀ : S.Region} {L : Layer S} (hv : L.Valid) (h : Cond s₀ t₀ L.dom) :
    τ.IsNat (p := fw s₀ L.dom.word t₀ h.1 h.2.1)
      (q := fw s₀ L.cod.word t₀ (h.cod hv).1 (h.cod hv).2.1) (coreC G hv h) (coreC G' hv h) := by
  unfold coreC core
  refine (isNat_lift_map₂ _).comp (IsNat.comp ?_ (isNat_lift_map₂ _))
  exact IsNat.midK _ _ (hG _ _ _ _ _ _ _ _ _)

/-- The image of a chain of layers is compatible with the naturality isomorphisms. -/
theorem isNat_admissibleChain {s t : S.Region} :
    ∀ (a : Obj S) (ls : List (Layer S)) (b : Obj S) (h : Chain a ls b) (ha : Cond s t a)
      (hb : Cond s t b),
      τ.IsNat (p := fw s a.word t ha.1 ha.2.1) (q := fw s b.word t hb.1 hb.2.1)
        (admissibleChain G a ls b h ha hb) (admissibleChain G' a ls b h ha hb)
  | _, [], _, h, ha, hb => by
    cases h
    exact IsNat.id _
  | _, L :: ls, b, h, ha, hb => by
    rcases h with ⟨hv, rfl, hc⟩
    exact (IsNat.id _).comp ((τ.isNat_coreC hG hv ha).comp
      (isNat_admissibleChain L.cod ls b hc (ha.cod hv) hb))

end Layers

/-! ### Linear combinations -/

section Linear

variable {G : GenImg M} {G' : GenImg M'}
variable {k : Type*} [CommRing k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)]
  [∀ (a b c : C) (f : a ⟶ b), (precomp c f).Additive]
  [∀ (a b c : C) (g : b ⟶ c), (postcomp a g).Additive]
  [∀ (a b c : C) (f : a ⟶ b), (precomp c f).Linear k]
  [∀ (a b c : C) (g : b ⟶ c), (postcomp a g).Linear k]

theorem IsNat.zero {a b : FB S} {p q : a ⟶ b} :
    τ.IsNat (0 : M.lift.map p ⟶ M.lift.map q) (0 : M'.lift.map p ⟶ M'.lift.map q) := by
  unfold IsNat
  rw [show (0 : M.lift.map p ⟶ M.lift.map q) ▷ τ.appF b = 0 from
      (postcomp _ (τ.appF b)).map_zero _ _,
    show τ.appF a ◁ (0 : M'.lift.map p ⟶ M'.lift.map q) = 0 from
      (precomp _ (τ.appF a)).map_zero _ _, Limits.zero_comp, Limits.comp_zero]

theorem IsNat.add {a b : FB S} {p q : a ⟶ b} {φ ψ : M.lift.map p ⟶ M.lift.map q}
    {φ' ψ' : M'.lift.map p ⟶ M'.lift.map q} (h₁ : τ.IsNat φ φ') (h₂ : τ.IsNat ψ ψ') :
    τ.IsNat (φ + ψ) (φ' + ψ') := by
  unfold IsNat at *
  rw [show (φ + ψ) ▷ τ.appF b = φ ▷ τ.appF b + ψ ▷ τ.appF b from
      (postcomp _ (τ.appF b)).map_add,
    show τ.appF a ◁ (φ' + ψ') = τ.appF a ◁ φ' + τ.appF a ◁ ψ' from
      (precomp _ (τ.appF a)).map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]

omit [∀ (a b c : C) (f : a ⟶ b), (precomp c f).Additive]
  [∀ (a b c : C) (g : b ⟶ c), (postcomp a g).Additive] in
theorem IsNat.smul {a b : FB S} {p q : a ⟶ b} (r : k) {φ : M.lift.map p ⟶ M.lift.map q}
    {φ' : M'.lift.map p ⟶ M'.lift.map q} (h : τ.IsNat φ φ') :
    τ.IsNat (r • φ) (r • φ') := by
  unfold IsNat at *
  rw [show (r • φ) ▷ τ.appF b = r • (φ ▷ τ.appF b) from
      (postcomp _ (τ.appF b)).map_smul _ _,
    show τ.appF a ◁ (r • φ') = r • (τ.appF a ◁ φ') from
      (precomp _ (τ.appF a)).map_smul _ _, Linear.smul_comp, Linear.comp_smul, h]

variable (hG : τ.GenNat G G')
include hG

/-- The image of a linear combination of diagrams is compatible with the naturality
isomorphisms. -/
theorem isNat_admissibleMap {s t : S.Region} {a b : Obj S} (ha : Cond s t a)
    (hb : Cond s t b) (f : LinDiagram k a b) :
    τ.IsNat (p := fw s a.word t ha.1 ha.2.1) (q := fw s b.word t hb.1 hb.2.1)
      (admissibleMap G ha hb f) (admissibleMap G' ha hb f) := by
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact IsNat.zero
  | add f g hf hg => rw [map_add, map_add]; exact hf.add hg
  | single d r =>
    dsimp only [admissibleMap]
    erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact (τ.isNat_admissibleChain hG a _ b _ ha hb).smul r

end Linear

/-! ### The strong transformation of presented pseudofunctors -/

section Presented

variable {G : GenImg M} {G' : GenImg M'}
variable {k : Type*} [CommRing k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)]
  [∀ (a b c : C) (f : a ⟶ b), (precomp c f).Additive]
  [∀ (a b c : C) (g : b ⟶ c), (postcomp a g).Additive]
  [∀ (a b c : C) (f : a ⟶ b), (precomp c f).Linear k]
  [∀ (a b c : C) (g : b ⟶ c), (postcomp a g).Linear k]
  {P : Presentation S k} [S.IsEven]
  (hrel : ∀ (i : P.Rel) {s t : S.Region} (ha : Cond s t (P.dom i))
    (hb : Cond s t (P.cod i)), admissibleMap G ha hb (P.rel i) = 0)
  (hrel' : ∀ (i : P.Rel) {s t : S.Region} (ha : Cond s t (P.dom i))
    (hb : Cond s t (P.cod i)), admissibleMap G' ha hb (P.rel i) = 0)

variable (τ) in
/-- **A strong transformation out of a presented 2-category from generator data**: components
`τ.app` at the regions, the pasted strand isomorphisms `τ.nat` on words, and naturality in every
2-morphism from its compatibility on generators (`hG`). -/
def strongTrans (hG : τ.GenNat G G') :
    Pseudofunctor.StrongTrans (admissiblePseudofunctor G hrel) (admissiblePseudofunctor G' hrel')
    where
  app a := τ.app a.as.region
  naturality f := τ.nat (fwR f)
  naturality_naturality {a b} {x y} η := by
    obtain ⟨f, rfl⟩ := P.lin_surjective η
    exact τ.isNat_admissibleMap hG (condW x) (condW y) f
  naturality_id a := by
    change ((λ_ (τ.app a.as.region)).hom ≫ (ρ_ (τ.app a.as.region)).inv) ≫
        τ.app a.as.region ◁ 𝟙 (𝟙 (M'.obj a.as.region)) =
      𝟙 (𝟙 (M.obj a.as.region)) ▷ τ.app a.as.region ≫ (λ_ (τ.app a.as.region)).hom ≫
        (ρ_ (τ.app a.as.region)).inv
    rw [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  naturality_comp {a b c} f g := by
    have h := τ.isNat_lift_map₂ (splitR f g).hom
    unfold IsNat at h
    rw [nat_comp, pasteIso_hom] at h
    exact h.symm

@[simp] theorem strongTrans_app (hG : τ.GenNat G G') (a : RevBicat P.Bicat) :
    (τ.strongTrans hrel hrel' hG).app a = τ.app a.as.region := rfl

theorem strongTrans_naturality (hG : τ.GenNat G G') {a b : RevBicat P.Bicat} (f : a ⟶ b) :
    (τ.strongTrans hrel hrel' hG).naturality f = τ.nat (fwR f) := rfl

end Presented

end ModelTrans

end Categorification.Diagrams.BicatInterp
