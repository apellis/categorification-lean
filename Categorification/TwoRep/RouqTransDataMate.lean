/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.RouqPresCLStrongTrans

/-!
# Mates of generator data compatible with a counit

For adjunctions `l ⊣ r` and `l' ⊣ r'` and components `g`, `h` of a transformation, with
isomorphisms `νl : l ≫ h ≅ g ≫ l'` and `νr : r ≫ g ≅ h ≫ r'` compatible with the counits, `νr` is
the mate of `νl⁻¹` (`Bicategory.mateEquiv_inv_eq_of_counit`). Hence a 2-morphism on `l`
compatible with `νl` has a conjugate on `r` compatible with `νr`
(`Bicategory.conjugateEquiv_nat_of_counit`).

For generator data of a strong transformation between two Rouquier families
(`RouqFamily.RouqTransData`), the downward dot is the conjugate of the dot along `E_i ⊣ F_i`
(`RouqFamily.dotDn_eq_rightMate`), so the compatibility with the downward dots follows from
those with the upward dots and with the counits (`RouqFamily.RouqTransData.dotDn_of_dot`). In the
proof of B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 7.22, this reduces the field `dotDn` of `RouqTransData.Compat` for the functors
`T`, `K` of Proposition 7.21 to the fields `dot` and `counit`.

## Main results

* `Bicategory.mateEquiv_inv_eq_of_counit`, `Bicategory.conjugateEquiv_nat_of_counit`.
* `RouqFamily.RouqTransData.dotDn_of_dot`.
-/

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Bicategory Diagrams.BicatInterp

section Mate

variable {B : Type*} [Bicategory B] {x y x' y' : B} {l : x ⟶ y} {r : y ⟶ x} {l' : x' ⟶ y'}
  {r' : y' ⟶ x'} (adj : Bicategory.Adjunction l r) (adj' : Bicategory.Adjunction l' r')
  {g : x ⟶ x'} {h : y ⟶ y'} (νl : l ≫ h ≅ g ≫ l') (νr : r ≫ g ≅ h ≫ r')

/-- **`νr` is the mate of `νl⁻¹`** when the two are compatible with the counits. -/
theorem mateEquiv_inv_eq_of_counit
    (hc : adj.counit ▷ h ≫ (unitIso h).hom = (pasteIso νr νl).hom ≫ h ◁ adj'.counit) :
    mateEquiv adj adj' νl.inv = νr.hom := by
  have hc' : adj.counit ▷ h = (α_ _ _ _).hom ≫ r ◁ νl.hom ≫ (α_ _ _ _).inv ≫ νr.hom ▷ l' ≫
      (α_ _ _ _).hom ≫ h ◁ adj'.counit ≫ (ρ_ h).hom ≫ (λ_ h).inv := by
    calc adj.counit ▷ h = (adj.counit ▷ h ≫ (unitIso h).hom) ≫ (ρ_ h).hom ≫ (λ_ h).inv := by
          simp [unitIso]
      _ = ((pasteIso νr νl).hom ≫ h ◁ adj'.counit) ≫ (ρ_ h).hom ≫ (λ_ h).inv := by rw [hc]
      _ = _ := by rw [pasteIso_hom]; simp only [Category.assoc]
  rw [mateEquiv_apply']
  calc _ = 𝟙 _ ⊗≫ r ◁ g ◁ adj'.unit ⊗≫ r ◁ νl.inv ▷ r' ⊗≫
        ((α_ _ _ _).hom ≫ r ◁ νl.hom ≫ (α_ _ _ _).inv ≫ νr.hom ▷ l' ≫
          (α_ _ _ _).hom ≫ h ◁ adj'.counit ≫ (ρ_ h).hom ≫ (λ_ h).inv) ▷ r' ⊗≫ 𝟙 _ := by
        rw [← hc']
    _ = 𝟙 _ ⊗≫ r ◁ g ◁ adj'.unit ⊗≫ r ◁ (νl.inv ≫ νl.hom) ▷ r' ⊗≫ νr.hom ▷ l' ▷ r' ⊗≫
        h ◁ adj'.counit ▷ r' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((r ≫ g) ◁ adj'.unit ≫ νr.hom ▷ (l' ≫ r')) ⊗≫ h ◁ adj'.counit ▷ r' ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (νr.hom ▷ 𝟙 _ ≫ (h ≫ r') ◁ adj'.unit) ⊗≫ h ◁ adj'.counit ▷ r' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = νr.hom ⊗≫ h ◁ rightZigzag adj'.unit adj'.counit ⊗≫ 𝟙 _ := by
        bicategory
    _ = νr.hom := by
        rw [adj'.right_triangle]
        bicategory

/-- **Compatibility with the units from compatibility with the counits**: if `νl`, `νr` are
compatible with the counits of `l ⊣ r` and `l' ⊣ r'`, they are compatible with the units. -/
theorem unit_paste_of_counit
    (hc : adj.counit ▷ h ≫ (unitIso h).hom = (pasteIso νr νl).hom ≫ h ◁ adj'.counit) :
    adj.unit ▷ g ≫ (pasteIso νl νr).hom = (unitIso g).hom ≫ g ◁ adj'.unit := by
  have hm := mateEquiv_inv_eq_of_counit adj adj' νl νr hc
  rw [mateEquiv_apply'] at hm
  rw [pasteIso_hom, ← hm]
  calc _ = 𝟙 _ ⊗≫ (adj.unit ▷ g ≫ (l ≫ r) ◁ ((ρ_ g).inv ≫ g ◁ adj'.unit)) ⊗≫
        l ◁ r ◁ νl.inv ▷ r' ⊗≫ l ◁ adj.counit ▷ h ▷ r' ⊗≫ νl.hom ▷ r' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ g ◁ adj'.unit ⊗≫
        (adj.unit ▷ (g ≫ l' ≫ r') ≫ (l ≫ r) ◁ ((α_ g l' r').inv ≫ νl.inv ▷ r')) ⊗≫
        l ◁ adj.counit ▷ h ▷ r' ⊗≫ νl.hom ▷ r' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ g ◁ adj'.unit ⊗≫ νl.inv ▷ r' ⊗≫
        (leftZigzag adj.unit adj.counit) ▷ h ▷ r' ⊗≫ νl.hom ▷ r' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ g ◁ adj'.unit ⊗≫ (νl.inv ≫ νl.hom) ▷ r' ⊗≫ 𝟙 _ := by
        rw [adj.left_triangle]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [unitIso, Iso.trans_hom, Iso.symm_hom]
        bicategory

/-- **Conjugates along compatible adjunctions are compatible**: if `θ` on `l` and `θ'` on `l'`
are compatible with `νl`, and `νl`, `νr` are compatible with the counits, then the conjugates
of `θ`, `θ'` on `r`, `r'` are compatible with `νr`. -/
theorem conjugateEquiv_nat_of_counit
    (hc : adj.counit ▷ h ≫ (unitIso h).hom = (pasteIso νr νl).hom ≫ h ◁ adj'.counit)
    {θ : l ⟶ l} {θ' : l' ⟶ l'} (hθ : θ ▷ h ≫ νl.hom = νl.hom ≫ g ◁ θ') :
    conjugateEquiv adj adj θ ▷ g ≫ νr.hom = νr.hom ≫ h ◁ conjugateEquiv adj' adj' θ' := by
  have hθ' : g ◁ θ' ≫ νl.inv = νl.inv ≫ θ ▷ h := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ]
  have h1 := mateEquiv_conjugateEquiv_vcomp adj adj' adj' νl.inv θ'
  have h2 := conjugateEquiv_mateEquiv_vcomp adj adj adj' θ νl.inv
  simp only [leftAdjointSquareConjugate.vcomp, rightAdjointSquareConjugate.vcomp,
    leftAdjointConjugateSquare.vcomp, rightAdjointConjugateSquare.vcomp,
    mateEquiv_inv_eq_of_counit adj adj' νl νr hc] at h1 h2
  rw [← h1, ← h2, hθ']

end Mate

section Conj

variable {B : Type*} [Bicategory B] {x y x' y' : B} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x}
  {l₁' l₂' : x' ⟶ y'} {r₁' r₂' : y' ⟶ x'} (adj₁ : Bicategory.Adjunction l₁ r₁)
  (adj₂ : Bicategory.Adjunction l₂ r₂) (adj₁' : Bicategory.Adjunction l₁' r₁')
  (adj₂' : Bicategory.Adjunction l₂' r₂') {g : x ⟶ x'} {h : y ⟶ y'}
  (ν₁l : l₁ ≫ h ≅ g ≫ l₁') (ν₁r : r₁ ≫ g ≅ h ≫ r₁') (ν₂l : l₂ ≫ h ≅ g ≫ l₂')
  (ν₂r : r₂ ≫ g ≅ h ≫ r₂')

/-- **Inverse conjugates along compatible adjunctions are compatible**: if `νr` is the mate of
`νl⁻¹` for both pairs of adjunctions, and `θ`, `θ'` on the right adjoints are compatible with
`ν₁r`, `ν₂r`, then their inverse conjugates on the left adjoints are compatible with `ν₁l`,
`ν₂l`. -/
theorem conjugateEquiv_symm_nat_of_mate (hm₁ : mateEquiv adj₁ adj₁' ν₁l.inv = ν₁r.hom)
    (hm₂ : mateEquiv adj₂ adj₂' ν₂l.inv = ν₂r.hom) {θ : r₁ ⟶ r₂} {θ' : r₁' ⟶ r₂'}
    (hθ : θ ▷ g ≫ ν₂r.hom = ν₁r.hom ≫ h ◁ θ') :
    (conjugateEquiv adj₁ adj₂).symm θ ▷ h ≫ ν₁l.hom =
      ν₂l.hom ≫ g ◁ (conjugateEquiv adj₁' adj₂').symm θ' := by
  have h1 := mateEquiv_conjugateEquiv_vcomp adj₁ adj₁' adj₂' ν₁l.inv
    ((conjugateEquiv adj₁' adj₂').symm θ')
  have h2 := conjugateEquiv_mateEquiv_vcomp adj₁ adj₂ adj₂'
    ((conjugateEquiv adj₁ adj₂).symm θ) ν₂l.inv
  rw [hm₁, Equiv.apply_symm_apply] at h1
  rw [hm₂, Equiv.apply_symm_apply] at h2
  have key : leftAdjointSquareConjugate.vcomp ν₁l.inv ((conjugateEquiv adj₁' adj₂').symm θ') =
      leftAdjointConjugateSquare.vcomp ((conjugateEquiv adj₁ adj₂).symm θ) ν₂l.inv := by
    apply (mateEquiv adj₁ adj₂').injective
    rw [h1, h2]
    exact hθ.symm
  simp only [leftAdjointSquareConjugate.vcomp, leftAdjointConjugateSquare.vcomp] at key
  calc _ = ν₂l.hom ≫ (ν₂l.inv ≫ (conjugateEquiv adj₁ adj₂).symm θ ▷ h) ≫ ν₁l.hom := by simp
    _ = _ := by rw [← key]; simp

end Conj

section Comp

variable {B : Type*} [Bicategory B] {a b c a' b' c' : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
  {l₂ : b ⟶ c} {r₂ : c ⟶ b} {l₁' : a' ⟶ b'} {r₁' : b' ⟶ a'} {l₂' : b' ⟶ c'} {r₂' : c' ⟶ b'}
  (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂)
  (adj₁' : Bicategory.Adjunction l₁' r₁') (adj₂' : Bicategory.Adjunction l₂' r₂')
  {ga : a ⟶ a'} {gb : b ⟶ b'} {gc : c ⟶ c'}
  (ν₁l : l₁ ≫ gb ≅ ga ≫ l₁') (ν₁r : r₁ ≫ ga ≅ gb ≫ r₁') (ν₂l : l₂ ≫ gc ≅ gb ≫ l₂')
  (ν₂r : r₂ ≫ gb ≅ gc ≫ r₂')

/-- **Mates of pasted squares along composite adjunctions**: if `νr` is the mate of `νl⁻¹` for
both adjunctions, the same holds for the pasted squares along the composite adjunctions. -/
theorem mateEquiv_pasteIso_inv (hm₁ : mateEquiv adj₁ adj₁' ν₁l.inv = ν₁r.hom)
    (hm₂ : mateEquiv adj₂ adj₂' ν₂l.inv = ν₂r.hom) :
    mateEquiv (adj₁.comp adj₂) (adj₁'.comp adj₂') (pasteIso ν₁l ν₂l).inv =
      (pasteIso ν₂r ν₁r).hom := by
  have H := mateEquiv_hcomp adj₁ adj₁' adj₂ adj₂' ν₁l.inv ν₂l.inv
  rw [hm₁, hm₂] at H
  have e1 : (pasteIso ν₁l ν₂l).inv = leftAdjointSquare.hcomp ν₁l.inv ν₂l.inv := by
    simp [pasteIso, leftAdjointSquare.hcomp]
  have e2 : (pasteIso ν₂r ν₁r).hom = rightAdjointSquare.hcomp ν₁r.hom ν₂r.hom := by
    simp [pasteIso_hom, rightAdjointSquare.hcomp]
  rw [e1, e2]
  exact H

end Comp


namespace RouqFamily

universe w v u u₁

variable {k : Type*} [CommRing k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {I : Type*} {C : QuantumGroup.CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {RD : QuantumGroup.UDot.WeightDatum C X Y} {S S' : RouqFamily (B := B) RD}
  [AdditiveWhiskering B] (D : RouqTransData S S')

/-- **The downward dots from the upward dots and the counits**: the field `dotDn` of
`RouqTransData.Compat` follows from the fields `dot` and `counit`. -/
theorem RouqTransData.dotDn_of_dot
    (hcounit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (S.adj i h).counit ▷ D.app y ≫ (unitIso (D.app y)).hom =
        (pasteIso (D.isoF i h) (D.isoE i h)).hom ≫ D.app y ◁ (S'.adj i h).counit)
    (hdot : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      S.dot i h ▷ D.app y ≫ (D.isoE i h).hom = (D.isoE i h).hom ≫ D.app x ◁ S'.dot i h)
    (i : I) {x y : X} (h : x + RD.iX i = y) :
    S.dotDn i h ▷ D.app x ≫ (D.isoF i h).hom = (D.isoF i h).hom ≫ D.app y ◁ S'.dotDn i h := by
  rw [S.dotDn_eq_rightMate, S'.dotDn_eq_rightMate]
  exact conjugateEquiv_nat_of_counit (S.adj i h) (S'.adj i h) (D.isoE i h) (D.isoF i h)
    (hcounit i h) (hdot i h)

omit [AdditiveWhiskering B] in
/-- **The units from the counits**: the field `unit` of `RouqTransData.Compat` follows from the
field `counit`. -/
theorem RouqTransData.unit_of_counit
    (hcounit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (S.adj i h).counit ▷ D.app y ≫ (unitIso (D.app y)).hom =
        (pasteIso (D.isoF i h) (D.isoE i h)).hom ≫ D.app y ◁ (S'.adj i h).counit)
    (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S.adj i h).unit ▷ D.app x ≫ (pasteIso (D.isoE i h) (D.isoF i h)).hom =
      (unitIso (D.app x)).hom ≫ D.app x ◁ (S'.adj i h).unit :=
  unit_paste_of_counit (S.adj i h) (S'.adj i h) (D.isoE i h) (D.isoF i h) (hcounit i h)

/-- **The units of `F_i ⊣ E_i` from the counits**: the field `unitL` of `RouqTransData.Compat`
follows from the field `counitL`. -/
theorem RouqTransData.unitL_of_counitL
    (hcounitL : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (S.adjL i h).counit ▷ D.app x ≫ (unitIso (D.app x)).hom =
        (pasteIso (D.isoE i h) (D.isoF i h)).hom ≫ D.app x ◁ (S'.adjL i h).counit)
    (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S.adjL i h).unit ▷ D.app y ≫ (pasteIso (D.isoF i h) (D.isoE i h)).hom =
      (unitIso (D.app y)).hom ≫ D.app y ◁ (S'.adjL i h).unit :=
  unit_paste_of_counit (S.adjL i h) (S'.adjL i h) (D.isoF i h) (D.isoE i h) (hcounitL i h)

/-- **The downward crossings from the upward crossings and the counits of `F_i ⊣ E_i`**: the
field `crossDn` of `RouqTransData.Compat` follows from the fields `cross` and `counitL`. -/
theorem RouqTransData.crossDn_of_cross
    [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Linear k]
    [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Linear k] (Sc : KL3.Diagram.CL.CLScalars C k)
    (hcounitL : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (S.adjL i h).counit ▷ D.app x ≫ (unitIso (D.app x)).hom =
        (pasteIso (D.isoE i h) (D.isoF i h)).hom ≫ D.app x ◁ (S'.adjL i h).counit)
    (hcross : ∀ (i j : I) {a b c d : X} (h₁ : a + RD.iX j = b) (h₂ : b + RD.iX i = d)
      (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX j = d),
      S.cross i j h₁ h₂ h₃ h₄ ▷ D.app d ≫ (pasteIso (D.isoE i h₃) (D.isoE j h₄)).hom =
        (pasteIso (D.isoE j h₁) (D.isoE i h₂)).hom ≫ D.app a ◁ S'.cross i j h₁ h₂ h₃ h₄)
    (i j : I) {a n n' b : X} (hj : n' + RD.iX j = b) (hi : a + RD.iX i = n')
    (hi' : n + RD.iX i = b) (hj' : a + RD.iX j = n) :
    S.crossDn Sc i j hj hi hi' hj' ▷ D.app a ≫ (pasteIso (D.isoF i hi') (D.isoF j hj')).hom =
      (pasteIso (D.isoF j hj) (D.isoF i hi)).hom ≫ D.app b ◁ S'.crossDn Sc i j hj hi hi' hj' := by
  have hm : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      mateEquiv (S.adjL i h) (S'.adjL i h) (D.isoF i h).inv = (D.isoE i h).hom := fun i _ _ h =>
    mateEquiv_inv_eq_of_counit (S.adjL i h) (S'.adjL i h) (D.isoF i h) (D.isoE i h)
      (hcounitL i h)
  have H := conjugateEquiv_symm_nat_of_mate ((S.adjL i hi').comp (S.adjL j hj'))
    ((S.adjL j hj).comp (S.adjL i hi)) ((S'.adjL i hi').comp (S'.adjL j hj'))
    ((S'.adjL j hj).comp (S'.adjL i hi)) (pasteIso (D.isoF i hi') (D.isoF j hj'))
    (pasteIso (D.isoE j hj') (D.isoE i hi')) (pasteIso (D.isoF j hj) (D.isoF i hi))
    (pasteIso (D.isoE i hi) (D.isoE j hj))
    (mateEquiv_pasteIso_inv _ _ _ _ _ _ _ _ (hm i hi') (hm j hj'))
    (mateEquiv_pasteIso_inv _ _ _ _ _ _ _ _ (hm j hj) (hm i hi)) (hcross i j hj' hi' hi hj)
  have hr : ∀ {p q r : B} (c : k) {f f' : p ⟶ q} (θ : f ⟶ f') (g : q ⟶ r),
      (c • θ) ▷ g = c • θ ▷ g := fun c _ _ θ g => (postcomp _ g).map_smul c θ
  have hl : ∀ {p q r : B} (c : k) (f : p ⟶ q) {g g' : q ⟶ r} (θ : g ⟶ g'),
      f ◁ (c • θ) = c • f ◁ θ := fun c f _ _ θ => (precomp _ f).map_smul c θ
  simp only [RouqFamily.crossDn]
  rw [hr, hl, Linear.smul_comp, Linear.comp_smul, H]

end RouqFamily

end Categorification.TwoRep
