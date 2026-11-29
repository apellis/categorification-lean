/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.RouqFullCL
import Categorification.Diagrams.BicatInterpStrongTrans

/-!
# Strong transformations between Cautis–Lauda actions from generator data

For two Rouquier families `S`, `S'` (Brundan, arXiv:1501.00350v1, Definition 1.1) acting through
the normalized Cautis–Lauda presentation (`RouqFamily.presCLPseudofunctor`), a strong
transformation between the two actions is given by:

* components `app x : S(x) ⟶ S'(x)` at the weights;
* isomorphisms `E_i ≫ app ≅ app ≫ E_i'` and `F_i ≫ app ≅ app ≫ F_i'` (`RouqTransData`);
* the compatibility of these isomorphisms with the images of the generating 2-morphisms (dots,
  crossings, cups and caps), `ModelTrans.GenNat`.

This is the form in which the proof of B. Webster, *Knot invariants and higher representation
theory*, arXiv:1309.3796v3, Proposition 7.22, uses strong equivariance of the functors `T`, `K`
of Proposition 7.21: a functor commuting with `E_i`, `F_i` compatibly with the generating
2-morphisms is strongly equivariant for the action of `Ũ`.

## Main definitions

* `RouqFamily.RouqTransData`, `RouqTransData.toModelTrans`.
* `RouqFamily.presCLStrongTrans`.
-/

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Bicategory
open QuantumGroup UDot KL3.Diagram StringDiagrams Diagrams.BicatInterp

universe w v u u₁

variable {k : Type*} [CommRing k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {I : Type*} {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {RD : WeightDatum C X Y}

namespace RouqFamily

/-- **Generator data of a strong transformation between two Rouquier families**: a component at
every weight and isomorphisms comparing the two images of `E_i` and of `F_i`. -/
structure RouqTransData (S S' : RouqFamily (B := B) RD) where
  /-- The component at a weight. -/
  app : (x : X) → S.obj x ⟶ S'.obj x
  /-- The isomorphism for `E_i : x → y`. -/
  isoE : ∀ (i : I) {x y : X} (h : x + RD.iX i = y), S.E i h ≫ app y ≅ app x ≫ S'.E i h
  /-- The isomorphism for `F_i : y → x`. -/
  isoF : ∀ (i : I) {x y : X} (h : x + RD.iX i = y), S.F i h ≫ app x ≅ app y ≫ S'.F i h

variable {S S' : RouqFamily (B := B) RD}

/-- The strand isomorphisms of a strong transformation between the two models. -/
def RouqTransData.strand (D : RouqTransData S S') :
    ∀ {x y : RQ (psig RD)} (c : x ⟶ y),
      S.model.pre.map c ≫ D.app y ≅ D.app x ≫ S'.model.pre.map c
  | _, _, ⟨⟨(true, i), _⟩, hx, hy⟩ => D.isoE i (up_reg i hx hy)
  | _, _, ⟨⟨(false, i), _⟩, hx, hy⟩ => D.isoF i (dn_reg i hx hy)

/-- The generator data as data of a strong transformation between the two models. -/
def RouqTransData.toModelTrans (D : RouqTransData S S') : ModelTrans S.model S'.model where
  app := D.app
  strand := D.strand

variable [AdditiveWhiskering B]
  [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Linear k]
  [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Linear k]
  (Sc : CL.CLScalars C k)

variable (D : RouqTransData S S')

/-- **Compatibility of the generator data with the generating 2-morphisms**: upward and
downward dots, upward and downward crossings, and the units and counits of the two adjunctions
`F_i ⊣ E_i` (`adjL`) and `E_i ⊣ F_i` (`adj`), at all weights. -/
structure RouqTransData.Compat : Prop where
  dot : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    S.dot i h ▷ D.app y ≫ (D.isoE i h).hom = (D.isoE i h).hom ≫ D.app x ◁ S'.dot i h
  dotDn : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    S.dotDn i h ▷ D.app x ≫ (D.isoF i h).hom = (D.isoF i h).hom ≫ D.app y ◁ S'.dotDn i h
  cross : ∀ (i j : I) {a b c d : X} (h₁ : a + RD.iX j = b) (h₂ : b + RD.iX i = d)
    (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX j = d),
    S.cross i j h₁ h₂ h₃ h₄ ▷ D.app d ≫ (pasteIso (D.isoE i h₃) (D.isoE j h₄)).hom =
      (pasteIso (D.isoE j h₁) (D.isoE i h₂)).hom ≫ D.app a ◁ S'.cross i j h₁ h₂ h₃ h₄
  crossDn : ∀ (i j : I) {a n n' b : X} (hj : n' + RD.iX j = b) (hi : a + RD.iX i = n')
    (hi' : n + RD.iX i = b) (hj' : a + RD.iX j = n),
    S.crossDn Sc i j hj hi hi' hj' ▷ D.app a ≫ (pasteIso (D.isoF i hi') (D.isoF j hj')).hom =
      (pasteIso (D.isoF j hj) (D.isoF i hi)).hom ≫ D.app b ◁ S'.crossDn Sc i j hj hi hi' hj'
  unitL : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    (S.adjL i h).unit ▷ D.app y ≫ (pasteIso (D.isoF i h) (D.isoE i h)).hom =
      (unitIso (D.app y)).hom ≫ D.app y ◁ (S'.adjL i h).unit
  unit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    (S.adj i h).unit ▷ D.app x ≫ (pasteIso (D.isoE i h) (D.isoF i h)).hom =
      (unitIso (D.app x)).hom ≫ D.app x ◁ (S'.adj i h).unit
  counitL : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    (S.adjL i h).counit ▷ D.app x ≫ (unitIso (D.app x)).hom =
      (pasteIso (D.isoE i h) (D.isoF i h)).hom ≫ D.app x ◁ (S'.adjL i h).counit
  counit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    (S.adj i h).counit ▷ D.app y ≫ (unitIso (D.app y)).hom =
      (pasteIso (D.isoF i h) (D.isoE i h)).hom ≫ D.app y ◁ (S'.adj i h).counit

omit [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Linear k]
  [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Linear k] in
variable {D Sc} in
/-- The compatibilities on the eight kinds of generators give `ModelTrans.GenNat`. -/
theorem RouqTransData.Compat.genNat (hD : D.Compat Sc) :
    D.toModelTrans.GenNat (S.genImg Sc) (S'.genImg Sc) := by
  intro g a b ha hb hd hde hc hce
  rcases g with ((⟨⟨⟨_ | _, i⟩, r⟩⟩ | ⟨_ | _, i, j, ν⟩) | ⟨⟨_ | _, i⟩, r⟩ | ⟨⟨_ | _, i⟩, r⟩)
  all_goals unfold ModelTrans.IsNat
  · erw [ModelTrans.nat_fw_single]
    exact hD.dotDn i _
  · erw [ModelTrans.nat_fw_single]
    exact hD.dot i _
  · obtain rfl : ν = b := hde
    erw [ModelTrans.nat_fw_pair, ModelTrans.nat_fw_pair]
    exact hD.crossDn i j _ _ _ _
  · obtain rfl : ν = b := hde
    erw [ModelTrans.nat_fw_pair, ModelTrans.nat_fw_pair]
    exact hD.cross i j _ _ _ _
  · subst hde
    erw [ModelTrans.nat_fw_nil, ModelTrans.nat_fw_pair]
    exact hD.unit i _
  · subst hde
    erw [ModelTrans.nat_fw_nil, ModelTrans.nat_fw_pair]
    exact hD.unitL i _
  · subst hce
    erw [ModelTrans.nat_fw_nil, ModelTrans.nat_fw_pair]
    exact hD.counit i _
  · subst hce
    erw [ModelTrans.nat_fw_nil, ModelTrans.nat_fw_pair]
    exact hD.counitL i _

/-- **A strong transformation between two Cautis–Lauda actions from generator data**: the
components and the isomorphisms for `E_i`, `F_i` (`D`), compatible with the images of every
generating 2-morphism (`hG`: dots, crossings, cups and caps, at all weights). -/
def presCLStrongTrans (H : BrundanUpKLR S Sc) (M : BrundanMixedInversion S)
    (H' : BrundanUpKLR S' Sc) (M' : BrundanMixedInversion S') (hr : ∀ i, Sc.r i = 1)
    (hq : ∀ i j p q, p < C.dij i j → q < C.dij j i →
      C.dot i i * p + C.dot j j * q ≠ -2 * C.dot i j → Sc.s i j p q = 0)
    (D : RouqTransData S S') (hG : D.toModelTrans.GenNat (S.genImg Sc) (S'.genImg Sc)) :
    Pseudofunctor.StrongTrans (S.presCLPseudofunctor Sc H M hr hq)
      (S'.presCLPseudofunctor Sc H' M' hr hq) :=
  D.toModelTrans.strongTrans _ _ hG

@[simp] theorem presCLStrongTrans_app (H : BrundanUpKLR S Sc) (M : BrundanMixedInversion S)
    (H' : BrundanUpKLR S' Sc) (M' : BrundanMixedInversion S') (hr : ∀ i, Sc.r i = 1)
    (hq : ∀ i j p q, p < C.dij i j → q < C.dij j i →
      C.dot i i * p + C.dot j j * q ≠ -2 * C.dot i j → Sc.s i j p q = 0)
    (D : RouqTransData S S') (hG : D.toModelTrans.GenNat (S.genImg Sc) (S'.genImg Sc))
    (a : RevBicat (CL.presCL RD k Sc).Bicat) :
    (presCLStrongTrans Sc H M H' M' hr hq D hG).app a = D.app a.as.region := rfl

section Comp

variable {S₂ : RouqFamily (B := B) RD}

/-- **The composite of generator data** `S → S₂ → S'`: components `D₁.app x ≫ D₂.app x`, with
the vertically composed isomorphisms. -/
def RouqTransData.comp (D₁ : RouqTransData S S₂) (D₂ : RouqTransData S₂ S') :
    RouqTransData S S' where
  app x := D₁.app x ≫ D₂.app x
  isoE i _ _ h := vcompIso (D₁.isoE i h) (D₂.isoE i h)
  isoF i _ _ h := vcompIso (D₁.isoF i h) (D₂.isoF i h)

omit [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Linear k]
  [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Linear k] in
variable {Sc} in
/-- **The generator compatibilities compose.** -/
theorem RouqTransData.Compat.comp {D₁ : RouqTransData S S₂} {D₂ : RouqTransData S₂ S'}
    (h₁ : D₁.Compat Sc) (h₂ : D₂.Compat Sc) : (D₁.comp D₂).Compat Sc where
  dot i _ _ h := nat_vcomp (h₁.dot i h) (h₂.dot i h)
  dotDn i _ _ h := nat_vcomp (h₁.dotDn i h) (h₂.dotDn i h)
  cross i j _ _ _ _ h₁' h₂' h₃' h₄' := by
    change _ ≫ (pasteIso (vcompIso _ _) (vcompIso _ _)).hom =
      (pasteIso (vcompIso _ _) (vcompIso _ _)).hom ≫ _
    rw [pasteIso_vcomp, pasteIso_vcomp]
    exact nat_vcomp (h₁.cross i j h₁' h₂' h₃' h₄') (h₂.cross i j h₁' h₂' h₃' h₄')
  crossDn i j _ _ _ _ hj hi hi' hj' := by
    change _ ≫ (pasteIso (vcompIso _ _) (vcompIso _ _)).hom =
      (pasteIso (vcompIso _ _) (vcompIso _ _)).hom ≫ _
    rw [pasteIso_vcomp, pasteIso_vcomp]
    exact nat_vcomp (h₁.crossDn i j hj hi hi' hj') (h₂.crossDn i j hj hi hi' hj')
  unitL i _ _ h := by
    change _ ≫ (pasteIso (vcompIso _ _) (vcompIso _ _)).hom = (unitIso (_ ≫ _)).hom ≫ _
    rw [pasteIso_vcomp, unitIso_vcomp]
    exact nat_vcomp (h₁.unitL i h) (h₂.unitL i h)
  unit i _ _ h := by
    change _ ≫ (pasteIso (vcompIso _ _) (vcompIso _ _)).hom = (unitIso (_ ≫ _)).hom ≫ _
    rw [pasteIso_vcomp, unitIso_vcomp]
    exact nat_vcomp (h₁.unit i h) (h₂.unit i h)
  counitL i _ _ h := by
    change _ ≫ (unitIso (_ ≫ _)).hom = (pasteIso (vcompIso _ _) (vcompIso _ _)).hom ≫ _
    rw [pasteIso_vcomp, unitIso_vcomp]
    exact nat_vcomp (h₁.counitL i h) (h₂.counitL i h)
  counit i _ _ h := by
    change _ ≫ (unitIso (_ ≫ _)).hom = (pasteIso (vcompIso _ _) (vcompIso _ _)).hom ≫ _
    rw [pasteIso_vcomp, unitIso_vcomp]
    exact nat_vcomp (h₁.counit i h) (h₂.counit i h)

end Comp

end RouqFamily

end Categorification.TwoRep
