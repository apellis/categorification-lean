/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.RouqTransDataMate

/-!
# Generator data of the right adjoint of a strong transformation

Let `D` be generator data of a strong transformation between two Rouquier families `S → S'`
(`RouqFamily.RouqTransData`) whose components have right adjoints `D.app x ⊣ R x`. Taking
conjugates of the isomorphisms of `D` along the composite adjunctions gives generator data
`S' → S` with components `R x` (`RouqFamily.RouqTransData.rightAdjoint`): the isomorphism for
`E_i` is the conjugate of that of `D` for `F_i` along `F_i ⊣ E_i` (`adjL`), and the isomorphism
for `F_i` is the conjugate of that of `D` for `E_i` along `E_i ⊣ F_i` (`adj`). If `D` is
compatible with the generating 2-morphisms, so is its right adjoint
(`RouqFamily.RouqTransData.Compat.rightAdjoint`): the upward dots and crossings of the right
adjoint correspond to the downward dots and to the conjugate crossings of `D`, and the counits of
`E_i ⊣ F_i` and `F_i ⊣ E_i` to the units of the other adjunction.

In the proof of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, Proposition 7.22, this gives the generator data of the quantum trace `𝕋`
(the right adjoint `RHom(K, -)` of the coevaluation functor `𝕂`) from that of `𝕂`. This is how
the isomorphisms `𝔈_i 𝕋 ≅ 𝕋 𝔈_i` and `𝔉_i 𝕋 ≅ 𝕋 𝔉_i` of Proposition 7.21 are constructed
(by taking adjoints of those for `𝕂`).

## Main definitions

* `TwoRep.rightAdjointSquareIso`: the conjugate `r' ≫ R_a ≅ R_b ≫ r` of a square
  `l ≫ K_b ≅ K_a ≫ l'` along `K ⊣ R`, `l ⊣ r`, `l' ⊣ r'`.
* `RouqFamily.RouqTransData.rightAdjoint`.

## Main results

* `TwoRep.rightAdjointSquareIso_nat`, `TwoRep.rightAdjointSquareIso_pasteIso`,
  `TwoRep.rightAdjointSquareIso_unitIso`, `TwoRep.conjugateEquiv_comp_unit`.
* `RouqFamily.RouqTransData.Compat.rightAdjoint`.
-/

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Bicategory Diagrams.BicatInterp

section Square

variable {B : Type*} [Bicategory B]

/-- **The conjugate of a square along right adjoints**: for `ka : K_a ⊣ R_a`, `kb : K_b ⊣ R_b`,
`al : l ⊣ r`, `al' : l' ⊣ r'` and `ν : l ≫ K_b ≅ K_a ≫ l'`, the isomorphism
`r' ≫ R_a ≅ R_b ≫ r`, the conjugate of `ν` along the composite adjunctions. -/
def rightAdjointSquareIso {a b a' b' : B} {Ka : a ⟶ a'} {Ra : a' ⟶ a} {Kb : b ⟶ b'}
    {Rb : b' ⟶ b} (ka : Bicategory.Adjunction Ka Ra) (kb : Bicategory.Adjunction Kb Rb)
    {l : a ⟶ b} {r : b ⟶ a} {l' : a' ⟶ b'} {r' : b' ⟶ a'} (al : Bicategory.Adjunction l r)
    (al' : Bicategory.Adjunction l' r') (ν : l ≫ Kb ≅ Ka ≫ l') : r' ≫ Ra ≅ Rb ≫ r :=
  conjugateIsoEquiv (ka.comp al') (al.comp kb) ν

theorem rightAdjointSquareIso_hom {a b a' b' : B} {Ka : a ⟶ a'} {Ra : a' ⟶ a} {Kb : b ⟶ b'}
    {Rb : b' ⟶ b} (ka : Bicategory.Adjunction Ka Ra) (kb : Bicategory.Adjunction Kb Rb)
    {l : a ⟶ b} {r : b ⟶ a} {l' : a' ⟶ b'} {r' : b' ⟶ a'} (al : Bicategory.Adjunction l r)
    (al' : Bicategory.Adjunction l' r') (ν : l ≫ Kb ≅ Ka ≫ l') :
    (rightAdjointSquareIso ka kb al al' ν).hom =
      mateEquiv al' al (mateEquiv ka kb ν.hom) :=
  (Bicategory.iterated_mateEquiv_conjugateEquiv ka kb al al' ν.hom).symm

/-- **Conjugate squares are natural**: a 2-morphism `θ` between left adjoints compatible with
two squares gives conjugates compatible with the conjugate squares. -/
theorem rightAdjointSquareIso_nat {a b a' b' : B} {Ka : a ⟶ a'} {Ra : a' ⟶ a} {Kb : b ⟶ b'}
    {Rb : b' ⟶ b} (ka : Bicategory.Adjunction Ka Ra) (kb : Bicategory.Adjunction Kb Rb)
    {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} {l₁' l₂' : a' ⟶ b'} {r₁' r₂' : b' ⟶ a'}
    (al₁ : Bicategory.Adjunction l₁ r₁) (al₂ : Bicategory.Adjunction l₂ r₂)
    (al₁' : Bicategory.Adjunction l₁' r₁') (al₂' : Bicategory.Adjunction l₂' r₂')
    (ν₁ : l₁ ≫ Kb ≅ Ka ≫ l₁') (ν₂ : l₂ ≫ Kb ≅ Ka ≫ l₂') {θ : l₁ ⟶ l₂} {θ' : l₁' ⟶ l₂'}
    (hθ : θ ▷ Kb ≫ ν₂.hom = ν₁.hom ≫ Ka ◁ θ') :
    conjugateEquiv al₂' al₁' θ' ▷ Ra ≫ (rightAdjointSquareIso ka kb al₁ al₁' ν₁).hom =
      (rightAdjointSquareIso ka kb al₂ al₂' ν₂).hom ≫ Rb ◁ conjugateEquiv al₂ al₁ θ := by
  simp only [rightAdjointSquareIso, Bicategory.conjugateIsoEquiv_apply_hom]
  rw [← Bicategory.conjugateEquiv_whiskerLeft ka al₂' al₁' θ',
    ← Bicategory.conjugateEquiv_whiskerRight al₂ al₁ kb θ,
    Bicategory.conjugateEquiv_comp, Bicategory.conjugateEquiv_comp,
    hθ]

/-- **Conjugates of pasted squares are pasted conjugates.** -/
theorem rightAdjointSquareIso_pasteIso {a b c a' b' c' : B} {Ka : a ⟶ a'} {Ra : a' ⟶ a}
    {Kb : b ⟶ b'} {Rb : b' ⟶ b} {Kc : c ⟶ c'} {Rc : c' ⟶ c}
    (ka : Bicategory.Adjunction Ka Ra) (kb : Bicategory.Adjunction Kb Rb)
    (kc : Bicategory.Adjunction Kc Rc) {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : b ⟶ c} {r₂ : c ⟶ b}
    {l₁' : a' ⟶ b'} {r₁' : b' ⟶ a'} {l₂' : b' ⟶ c'} {r₂' : c' ⟶ b'}
    (al₁ : Bicategory.Adjunction l₁ r₁) (al₂ : Bicategory.Adjunction l₂ r₂)
    (al₁' : Bicategory.Adjunction l₁' r₁') (al₂' : Bicategory.Adjunction l₂' r₂')
    (ν₁ : l₁ ≫ Kb ≅ Ka ≫ l₁') (ν₂ : l₂ ≫ Kc ≅ Kb ≫ l₂') :
    rightAdjointSquareIso ka kc (al₁.comp al₂) (al₁'.comp al₂') (pasteIso ν₁ ν₂) =
      pasteIso (rightAdjointSquareIso kb kc al₂ al₂' ν₂)
        (rightAdjointSquareIso ka kb al₁ al₁' ν₁) := by
  ext
  have h₁ : (pasteIso ν₁ ν₂).hom = leftAdjointSquare.vcomp ν₁.hom ν₂.hom := by
    rw [pasteIso_hom]; rfl
  rw [rightAdjointSquareIso_hom, h₁, Bicategory.mateEquiv_vcomp, pasteIso_hom,
    rightAdjointSquareIso_hom, rightAdjointSquareIso_hom]
  exact Bicategory.mateEquiv_hcomp al₁' al₁ al₂' al₂ (mateEquiv ka kb ν₁.hom)
    (mateEquiv kb kc ν₂.hom)

/-- **The conjugate of the naturality square of an identity** is the naturality square of an
identity. -/
theorem rightAdjointSquareIso_unitIso {a a' : B} {K : a ⟶ a'} {R : a' ⟶ a}
    (ka : Bicategory.Adjunction K R) :
    rightAdjointSquareIso ka ka (Bicategory.Adjunction.id a) (Bicategory.Adjunction.id a')
      (unitIso K) = unitIso R := by
  ext
  rw [rightAdjointSquareIso_hom]
  have h : (unitIso K).hom = (λ_ K).hom ≫ (ρ_ K).inv := by simp [unitIso]
  rw [h, Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv]
  simp only [Bicategory.mateEquiv_apply', Bicategory.Adjunction.id, unitIso, Iso.trans_hom,
    Iso.symm_hom]
  bicategory

/-- **The conjugate of the unit of `f ⊣ g` along `(f ⊣ g) ∘ (g ⊣ f)` is the counit of
`g ⊣ f`.** -/
theorem conjugateEquiv_comp_unit {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction g f) :
    conjugateEquiv (adj₁.comp adj₂) (Bicategory.Adjunction.id a) adj₁.unit = adj₂.counit := by
  rw [Bicategory.conjugateEquiv_adjunction_id]
  dsimp [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
  calc _ = 𝟙 _ ⊗≫ f ◁ rightZigzag adj₁.unit adj₁.counit ⊗≫ adj₂.counit := by
        bicategory
    _ = adj₂.counit := by
        rw [adj₁.right_triangle]
        bicategory

end Square

namespace RouqFamily

universe w v u u₁

variable {k : Type*} [CommRing k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {I : Type*} {C : QuantumGroup.CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {RD : QuantumGroup.UDot.WeightDatum C X Y} {S S' : RouqFamily (B := B) RD}
  [AdditiveWhiskering B] (D : RouqTransData S S') {R : ∀ x : X, S'.obj x ⟶ S.obj x}
  (adjR : ∀ x : X, Bicategory.Adjunction (D.app x) (R x))

/-- **The right adjoint of generator data** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22): for components `D.app x ⊣ R x`, the generator data `S' → S` with components
`R x`, whose isomorphism for `E_i` is the conjugate of `D.isoF` along `F_i ⊣ E_i` and whose
isomorphism for `F_i` is the conjugate of `D.isoE` along `E_i ⊣ F_i`. -/
def RouqTransData.rightAdjoint : RouqTransData S' S where
  app := R
  isoE i _ _ h := rightAdjointSquareIso (adjR _) (adjR _) (S.adjL i h) (S'.adjL i h) (D.isoF i h)
  isoF i _ _ h := rightAdjointSquareIso (adjR _) (adjR _) (S.adj i h) (S'.adj i h) (D.isoE i h)

variable {D}

/-- The right adjoint of `D` is compatible with the upward dots, from the compatibility of `D`
with the downward dots. -/
theorem RouqTransData.rightAdjoint_dot
    (hdotDn : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      S.dotDn i h ▷ D.app x ≫ (D.isoF i h).hom = (D.isoF i h).hom ≫ D.app y ◁ S'.dotDn i h)
    (i : I) {x y : X} (h : x + RD.iX i = y) :
    S'.dot i h ▷ R y ≫ ((D.rightAdjoint adjR).isoE i h).hom =
      ((D.rightAdjoint adjR).isoE i h).hom ≫ R x ◁ S.dot i h := by
  have H := rightAdjointSquareIso_nat (adjR y) (adjR x) (S.adjL i h) (S.adjL i h) (S'.adjL i h)
    (S'.adjL i h) (D.isoF i h) (D.isoF i h) (hdotDn i h)
  simp only [RouqFamily.dotDn, Equiv.apply_symm_apply] at H
  exact H

/-- The right adjoint of `D` is compatible with the upward crossings, from the compatibility
of `D` with the upward crossings and with the counits of `F_i ⊣ E_i`. -/
theorem RouqTransData.rightAdjoint_cross
    (hcounitL : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (S.adjL i h).counit ▷ D.app x ≫ (unitIso (D.app x)).hom =
        (pasteIso (D.isoE i h) (D.isoF i h)).hom ≫ D.app x ◁ (S'.adjL i h).counit)
    (hcross : ∀ (i j : I) {a b c d : X} (h₁ : a + RD.iX j = b) (h₂ : b + RD.iX i = d)
      (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX j = d),
      S.cross i j h₁ h₂ h₃ h₄ ▷ D.app d ≫ (pasteIso (D.isoE i h₃) (D.isoE j h₄)).hom =
        (pasteIso (D.isoE j h₁) (D.isoE i h₂)).hom ≫ D.app a ◁ S'.cross i j h₁ h₂ h₃ h₄)
    (i j : I) {a b c d : X} (h₁ : a + RD.iX j = b) (h₂ : b + RD.iX i = d)
    (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX j = d) :
    S'.cross i j h₁ h₂ h₃ h₄ ▷ R d ≫
        (pasteIso ((D.rightAdjoint adjR).isoE i h₃) ((D.rightAdjoint adjR).isoE j h₄)).hom =
      (pasteIso ((D.rightAdjoint adjR).isoE j h₁) ((D.rightAdjoint adjR).isoE i h₂)).hom ≫
        R a ◁ S.cross i j h₁ h₂ h₃ h₄ := by
  have hm : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      mateEquiv (S.adjL i h) (S'.adjL i h) (D.isoF i h).inv = (D.isoE i h).hom := fun i _ _ h =>
    mateEquiv_inv_eq_of_counit (S.adjL i h) (S'.adjL i h) (D.isoF i h) (D.isoE i h)
      (hcounitL i h)
  have Hθ := conjugateEquiv_symm_nat_of_mate ((S.adjL i h₂).comp (S.adjL j h₁))
    ((S.adjL j h₄).comp (S.adjL i h₃)) ((S'.adjL i h₂).comp (S'.adjL j h₁))
    ((S'.adjL j h₄).comp (S'.adjL i h₃)) (pasteIso (D.isoF i h₂) (D.isoF j h₁))
    (pasteIso (D.isoE j h₁) (D.isoE i h₂)) (pasteIso (D.isoF j h₄) (D.isoF i h₃))
    (pasteIso (D.isoE i h₃) (D.isoE j h₄))
    (mateEquiv_pasteIso_inv _ _ _ _ _ _ _ _ (hm i h₂) (hm j h₁))
    (mateEquiv_pasteIso_inv _ _ _ _ _ _ _ _ (hm j h₄) (hm i h₃)) (hcross i j h₁ h₂ h₃ h₄)
  have H := rightAdjointSquareIso_nat (adjR d) (adjR a) ((S.adjL j h₄).comp (S.adjL i h₃))
    ((S.adjL i h₂).comp (S.adjL j h₁)) ((S'.adjL j h₄).comp (S'.adjL i h₃))
    ((S'.adjL i h₂).comp (S'.adjL j h₁)) (pasteIso (D.isoF j h₄) (D.isoF i h₃))
    (pasteIso (D.isoF i h₂) (D.isoF j h₁)) Hθ
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    rightAdjointSquareIso_pasteIso (adjR d) (adjR c) (adjR a),
    rightAdjointSquareIso_pasteIso (adjR d) (adjR b) (adjR a)] at H
  exact H

/-- The right adjoint of `D` is compatible with the counits of `E_i ⊣ F_i`, from the
compatibility of `D` with the units of `F_i ⊣ E_i`. -/
theorem RouqTransData.rightAdjoint_counit
    (hunitL : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (S.adjL i h).unit ▷ D.app y ≫ (pasteIso (D.isoF i h) (D.isoE i h)).hom =
        (unitIso (D.app y)).hom ≫ D.app y ◁ (S'.adjL i h).unit)
    (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S'.adj i h).counit ▷ R y ≫ (unitIso (R y)).hom =
      (pasteIso ((D.rightAdjoint adjR).isoF i h) ((D.rightAdjoint adjR).isoE i h)).hom ≫
        R y ◁ (S.adj i h).counit := by
  have H := rightAdjointSquareIso_nat (adjR y) (adjR y) (Bicategory.Adjunction.id _)
    ((S.adjL i h).comp (S.adj i h)) (Bicategory.Adjunction.id _)
    ((S'.adjL i h).comp (S'.adj i h)) (unitIso (D.app y)) (pasteIso (D.isoF i h) (D.isoE i h))
    (hunitL i h)
  rw [conjugateEquiv_comp_unit, conjugateEquiv_comp_unit, rightAdjointSquareIso_unitIso,
    rightAdjointSquareIso_pasteIso (adjR y) (adjR x) (adjR y)] at H
  exact H

/-- The right adjoint of `D` is compatible with the counits of `F_i ⊣ E_i`, from the
compatibility of `D` with the units of `E_i ⊣ F_i`. -/
theorem RouqTransData.rightAdjoint_counitL
    (hunit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (S.adj i h).unit ▷ D.app x ≫ (pasteIso (D.isoE i h) (D.isoF i h)).hom =
        (unitIso (D.app x)).hom ≫ D.app x ◁ (S'.adj i h).unit)
    (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S'.adjL i h).counit ▷ R x ≫ (unitIso (R x)).hom =
      (pasteIso ((D.rightAdjoint adjR).isoE i h) ((D.rightAdjoint adjR).isoF i h)).hom ≫
        R x ◁ (S.adjL i h).counit := by
  have H := rightAdjointSquareIso_nat (adjR x) (adjR x) (Bicategory.Adjunction.id _)
    ((S.adj i h).comp (S.adjL i h)) (Bicategory.Adjunction.id _)
    ((S'.adj i h).comp (S'.adjL i h)) (unitIso (D.app x)) (pasteIso (D.isoE i h) (D.isoF i h))
    (hunit i h)
  rw [conjugateEquiv_comp_unit, conjugateEquiv_comp_unit, rightAdjointSquareIso_unitIso,
    rightAdjointSquareIso_pasteIso (adjR x) (adjR y) (adjR x)] at H
  exact H

variable [∀ (a b c : B) (f : a ⟶ b), (precomp c f).Linear k]
  [∀ (a b c : B) (g : b ⟶ c), (postcomp a g).Linear k] {Sc : KL3.Diagram.CL.CLScalars C k}

/-- **The right adjoint of compatible generator data is compatible** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22): `dot` from `D.dotDn`, `cross` from `D.cross`
and `D.counitL`, `counit` from `D.unitL`, `counitL` from `D.unit`; the remaining fields by
`RouqTransData.dotDn_of_dot`, `RouqTransData.unit_of_counit`, `RouqTransData.unitL_of_counitL`
and `RouqTransData.crossDn_of_cross`. -/
theorem RouqTransData.Compat.rightAdjoint (hD : D.Compat Sc) :
    (D.rightAdjoint adjR).Compat Sc :=
  have hcounit := fun i {x y : X} (h : x + RD.iX i = y) =>
    RouqTransData.rightAdjoint_counit adjR hD.unitL i h
  have hcounitL := fun i {x y : X} (h : x + RD.iX i = y) =>
    RouqTransData.rightAdjoint_counitL adjR hD.unit i h
  have hdot := fun i {x y : X} (h : x + RD.iX i = y) =>
    RouqTransData.rightAdjoint_dot adjR hD.dotDn i h
  have hcross := RouqTransData.rightAdjoint_cross adjR hD.counitL hD.cross
  { dot := fun i _ _ h => hdot i h
    dotDn := RouqTransData.dotDn_of_dot _ hcounit hdot
    cross := hcross
    crossDn := RouqTransData.crossDn_of_cross _ Sc hcounitL hcross
    unitL := RouqTransData.unitL_of_counitL _ hcounitL
    unit := RouqTransData.unit_of_counit _ hcounit
    counitL := fun i _ _ h => hcounitL i h
    counit := fun i _ _ h => hcounit i h }

end RouqFamily

end Categorification.TwoRep
