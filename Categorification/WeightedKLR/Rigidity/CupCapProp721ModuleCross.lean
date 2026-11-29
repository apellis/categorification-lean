/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721ModuleDot
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendCapFDerivedDGCases

/-!
# Proposition 7.21 on Mathlib's derived categories: compatibility with the crossings

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Proposition 7.21. The pasting of two transported squares (`CupCap.transportSquareIso`) is the
transport of the pasted square (`CupCap.transportSquareIso_squarePaste`). With the crossings on
the dg derived functors being the conjugates of the derived crossings along the pasted comparison
isomorphisms, the compatibility of the pasted `CupCap.capFDerivedIso` with the same-colour
crossing (`CupCap.capFDerivedIso_cross`) passes to the pasted `CupCap.moduleCapFIso`
(`CupCap.moduleCapFIso_cross`), with the derived crossings `derivedIndCrossOfEq` of the
weight-space functors of `blackRouqData` for `λ` and `λ⁺`. For crossings of different colours
`a ≠ b`, the second square of one pasting is `CupCap.moduleCapFIso` along the content equality
`mixedSwap`; along any content equality `CupCap.moduleCapFIso` is the transport of
`CupCap.capFDerivedIsoOfData'` (`CupCap.moduleCapFIso_eq_transportMid`,
`CupCap.moduleCapFIso_eq_transportTop`), so `CupCap.capFDerivedIsoPaste'Mid_mixedCross` and
`CupCap.capFDerivedIsoPaste'Top_mixedCross` pass to `CupCap.moduleCapFIso_mixedCross`.

## Main results

* `CupCap.transportSquareIso_squarePaste`.
* `CupCap.transportSquareIso_paste_whisker`, `CupCap.transportSquareIso_paste_whisker_two`:
  transport of a 2-morphism identity for pasted squares (`CupCap.transportSquareIso_whisker_two`
  for two different squares).
* `CupCap.moduleCapFIso_cross`, `CupCap.moduleCapFIso_mixedCross`.
* `CupCap.moduleCapFIso_eq_transportMid`, `CupCap.moduleCapFIso_eq_transportTop`.

Route hypotheses (tracked): those of `CupCap.moduleCapFIso`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra MulOpposite InductionAlong DG.DegreeZero

section Transport

variable {𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ 𝒟₅ 𝒟₆ D₁ D₂ D₃ D₄ D₅ D₆ : Type*} [Category* 𝒟₁] [Category* 𝒟₂]
  [Category* 𝒟₃] [Category* 𝒟₄] [Category* 𝒟₅] [Category* 𝒟₆] [Category* D₁] [Category* D₂]
  [Category* D₃] [Category* D₄] [Category* D₅] [Category* D₆]
  (E₁ : 𝒟₁ ≌ D₁) (E₂ : 𝒟₂ ≌ D₂) (E₃ : 𝒟₃ ≌ D₃) (E₄ : 𝒟₄ ≌ D₄) (E₅ : 𝒟₅ ≌ D₅) (E₆ : 𝒟₆ ≌ D₆)
  {A : 𝒟₁ ⥤ 𝒟₂} {B : 𝒟₂ ⥤ 𝒟₃} {C : 𝒟₁ ⥤ 𝒟₄} {D : 𝒟₄ ⥤ 𝒟₃} {B' : 𝒟₃ ⥤ 𝒟₅}
  {C' : 𝒟₄ ⥤ 𝒟₆} {D' : 𝒟₆ ⥤ 𝒟₅}
  {Ah : D₁ ⥤ D₂} {Bh : D₂ ⥤ D₃} {Ch : D₁ ⥤ D₄} {Dh : D₄ ⥤ D₃} {Bh' : D₃ ⥤ D₅}
  {Ch' : D₄ ⥤ D₆} {Dh' : D₆ ⥤ D₅}
  (cA : A ⋙ E₂.functor ≅ E₁.functor ⋙ Ah) (cB : B ⋙ E₃.functor ≅ E₂.functor ⋙ Bh)
  (cC : C ⋙ E₄.functor ≅ E₁.functor ⋙ Ch) (cD : D ⋙ E₃.functor ≅ E₄.functor ⋙ Dh)
  (cB' : B' ⋙ E₅.functor ≅ E₃.functor ⋙ Bh') (cC' : C' ⋙ E₆.functor ≅ E₄.functor ⋙ Ch')
  (cD' : D' ⋙ E₅.functor ≅ E₆.functor ⋙ Dh')
  (e : A ⋙ B ≅ C ⋙ D) (e' : D ⋙ B' ≅ C' ⋙ D')

/-- **The pasting of two transported squares is the transport of the pasted square**, along
the pasted comparison isomorphisms. -/
theorem transportSquareIso_squarePaste :
    (squarePaste (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').symm
        (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).symm).symm =
      transportSquareIso E₁ E₂ E₅ E₆ cA (squarePaste cB' cB) (squarePaste cC' cC) cD'
        (squarePaste e'.symm e.symm).symm := by
  ext1
  apply (E₁.symm.congrLeft (E := D₅)).functor.map_injective
  ext x
  change (squarePaste (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').symm
        (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).symm).inv.app (E₁.functor.obj x) =
    (transportSquareIso E₁ E₂ E₅ E₆ cA (squarePaste cB' cB) (squarePaste cC' cC) cD'
        (squarePaste e'.symm e.symm).symm).hom.app (E₁.functor.obj x)
  rw [squarePaste_inv_app, transportSquareIso_hom_app_functor]
  simp only [Iso.symm_inv]
  have hT' := (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').hom.naturality (cC.inv.app x)
  simp only [Functor.comp_map] at hT'
  have hT'' : (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').hom.app
      (Ch.obj (E₁.functor.obj x)) =
      Bh'.map (Dh.map (cC.inv.app x)) ≫
        (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').hom.app (E₄.functor.obj (C.obj x)) ≫
          Dh'.map (Ch'.map (cC.hom.app x)) := by
    rw [reassoc_of% hT', ← Dh'.map_comp, ← Ch'.map_comp]
    simp
  rw [hT'', transportSquareIso_hom_app_functor, transportSquareIso_hom_app_functor]
  simp only [squarePaste_inv_app, squarePaste_hom_app, Functor.comp_map,
    Functor.map_comp, Category.assoc]
  have hB := cB'.inv.naturality (e.hom.app x)
  simp only [Functor.comp_map] at hB
  have h₁ : Bh'.map (Dh.map (cC.hom.app x)) ≫ Bh'.map (Dh.map (cC.inv.app x)) = 𝟙 _ := by
    rw [← Bh'.map_comp, ← Dh.map_comp, Iso.hom_inv_id_app]; simp
  have h₂ : Bh'.map (cD.hom.app (C.obj x)) ≫ Bh'.map (cD.inv.app (C.obj x)) = 𝟙 _ := by
    rw [← Bh'.map_comp, Iso.hom_inv_id_app]; simp
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% hB,
    Iso.symm_hom, squarePaste_inv_app]
  simp

/-- **A 2-morphism identity passes along pasted transported squares**: if the pasting of `e`
and `e'` carries `β` on `B ⋙ B'` to `α` on `C ⋙ C'`, and `βh`, `αh` are conjugate to `β`, `α`
along the pasted comparisons, then the pasting of the transported squares carries `βh` to
`αh`. -/
theorem transportSquareIso_paste_whisker {β : B ⋙ B' ⟶ B ⋙ B'} {α : C ⋙ C' ⟶ C ⋙ C'}
    {βh : Bh ⋙ Bh' ⟶ Bh ⋙ Bh'} {αh : Ch ⋙ Ch' ⟶ Ch ⋙ Ch'}
    (hβ : IsComparisonConj (Φ₁ := E₂.functor) (Φ₂ := E₅.functor) (squarePaste cB' cB)
      (squarePaste cB' cB) βh β)
    (hα : IsComparisonConj (Φ₁ := E₁.functor) (Φ₂ := E₆.functor) (squarePaste cC' cC)
      (squarePaste cC' cC) αh α)
    (he : Functor.whiskerLeft A β ≫ (squarePaste e'.symm e.symm).symm.hom =
      (squarePaste e'.symm e.symm).symm.hom ≫ Functor.whiskerRight α D') :
    Functor.whiskerLeft Ah βh ≫
        (squarePaste (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').symm
          (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).symm).symm.hom =
      (squarePaste (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').symm
          (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).symm).symm.hom ≫
        Functor.whiskerRight αh Dh' := by
  rw [transportSquareIso_squarePaste]
  exact transportSquareIso_whisker _ _ _ _ _ _ _ _ _ hβ hα he

end Transport

section TwoSides

variable {𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ D₁ D₂ D₃ D₄ : Type*} [Category* 𝒟₁] [Category* 𝒟₂] [Category* 𝒟₃]
  [Category* 𝒟₄] [Category* D₁] [Category* D₂] [Category* D₃] [Category* D₄]
  (E₁ : 𝒟₁ ≌ D₁) (E₂ : 𝒟₂ ≌ D₂) (E₃ : 𝒟₃ ≌ D₃) (E₄ : 𝒟₄ ≌ D₄)
  {A : 𝒟₁ ⥤ 𝒟₂} {B B₂ : 𝒟₂ ⥤ 𝒟₃} {C C₂ : 𝒟₁ ⥤ 𝒟₄} {D : 𝒟₄ ⥤ 𝒟₃} {Ah : D₁ ⥤ D₂}
  {Bh Bh₂ : D₂ ⥤ D₃} {Ch Ch₂ : D₁ ⥤ D₄} {Dh : D₄ ⥤ D₃} (cA : A ⋙ E₂.functor ≅ E₁.functor ⋙ Ah)
  (cB : B ⋙ E₃.functor ≅ E₂.functor ⋙ Bh) (cB₂ : B₂ ⋙ E₃.functor ≅ E₂.functor ⋙ Bh₂)
  (cC : C ⋙ E₄.functor ≅ E₁.functor ⋙ Ch) (cC₂ : C₂ ⋙ E₄.functor ≅ E₁.functor ⋙ Ch₂)
  (cD : D ⋙ E₃.functor ≅ E₄.functor ⋙ Dh) (e : A ⋙ B ≅ C ⋙ D) (e₂ : A ⋙ B₂ ≅ C₂ ⋙ D)

/-- **A 2-morphism identity between two squares passes along `CupCap.transportSquareIso`**:
the form of `CupCap.transportSquareIso_whisker` with different functors `B ⟶ B₂`, `C ⟶ C₂` on
the two sides. -/
theorem transportSquareIso_whisker_two {β : B ⟶ B₂} {α : C ⟶ C₂} {βh : Bh ⟶ Bh₂}
    {αh : Ch ⟶ Ch₂}
    (hβ : IsComparisonConj (Φ₁ := E₂.functor) (Φ₂ := E₃.functor) cB cB₂ βh β)
    (hα : IsComparisonConj (Φ₁ := E₁.functor) (Φ₂ := E₄.functor) cC cC₂ αh α)
    (he : Functor.whiskerLeft A β ≫ e₂.hom = e.hom ≫ Functor.whiskerRight α D) :
    Functor.whiskerLeft Ah βh ≫ (transportSquareIso E₁ E₂ E₃ E₄ cA cB₂ cC₂ cD e₂).hom =
      (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).hom ≫ Functor.whiskerRight αh Dh := by
  apply (E₁.symm.congrLeft (E := D₃)).functor.map_injective
  ext x
  change βh.app (Ah.obj (E₁.functor.obj x)) ≫
      (transportSquareIso E₁ E₂ E₃ E₄ cA cB₂ cC₂ cD e₂).hom.app (E₁.functor.obj x) =
    (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).hom.app (E₁.functor.obj x) ≫
      Dh.map (αh.app (E₁.functor.obj x))
  rw [transportSquareIso_hom_app_functor, transportSquareIso_hom_app_functor]
  simp only [Category.assoc]
  have he' := congrArg (fun t => NatTrans.app t x) he
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at he'
  have hβ' : βh.app (E₂.functor.obj (A.obj x)) ≫ cB₂.inv.app (A.obj x) =
      cB.inv.app (A.obj x) ≫ E₃.functor.map (β.app (A.obj x)) := by
    rw [hβ (A.obj x)]; simp
  have hα' : E₄.functor.map (α.app x) ≫ cC₂.hom.app x =
      cC.hom.app x ≫ αh.app (E₁.functor.obj x) := by
    rw [hα x]; simp
  have hcD := cD.hom.naturality (α.app x)
  simp only [Functor.comp_map] at hcD
  rw [← Category.assoc, ← βh.naturality, Category.assoc]
  erw [reassoc_of% hβ']
  rw [← E₃.functor.map_comp_assoc, he', E₃.functor.map_comp, Category.assoc,
    reassoc_of% hcD, ← Dh.map_comp, hα', Dh.map_comp]

end TwoSides

section TwoPastes

variable {𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ 𝒟₃' 𝒟₄' 𝒟₅ 𝒟₆ D₁ D₂ D₃ D₄ D₃' D₄' D₅ D₆ : Type*} [Category* 𝒟₁]
  [Category* 𝒟₂] [Category* 𝒟₃] [Category* 𝒟₄] [Category* 𝒟₃'] [Category* 𝒟₄'] [Category* 𝒟₅]
  [Category* 𝒟₆] [Category* D₁] [Category* D₂] [Category* D₃] [Category* D₄] [Category* D₃']
  [Category* D₄'] [Category* D₅] [Category* D₆]
  (E₁ : 𝒟₁ ≌ D₁) (E₂ : 𝒟₂ ≌ D₂) (E₃ : 𝒟₃ ≌ D₃) (E₄ : 𝒟₄ ≌ D₄) (E₃' : 𝒟₃' ≌ D₃')
  (E₄' : 𝒟₄' ≌ D₄') (E₅ : 𝒟₅ ≌ D₅) (E₆ : 𝒟₆ ≌ D₆)
  {A : 𝒟₁ ⥤ 𝒟₂} {B : 𝒟₂ ⥤ 𝒟₃} {C : 𝒟₁ ⥤ 𝒟₄} {D : 𝒟₄ ⥤ 𝒟₃} {B' : 𝒟₃ ⥤ 𝒟₅}
  {C' : 𝒟₄ ⥤ 𝒟₆} {D' : 𝒟₆ ⥤ 𝒟₅}
  {B₂ : 𝒟₂ ⥤ 𝒟₃'} {C₂ : 𝒟₁ ⥤ 𝒟₄'} {DA₂ : 𝒟₄' ⥤ 𝒟₃'} {B₂' : 𝒟₃' ⥤ 𝒟₅} {C₂' : 𝒟₄' ⥤ 𝒟₆}
  {Ah : D₁ ⥤ D₂} {Bh : D₂ ⥤ D₃} {Ch : D₁ ⥤ D₄} {Dh : D₄ ⥤ D₃} {Bh' : D₃ ⥤ D₅}
  {Ch' : D₄ ⥤ D₆} {Dh' : D₆ ⥤ D₅}
  {Bh₂ : D₂ ⥤ D₃'} {Ch₂ : D₁ ⥤ D₄'} {Dh₂ : D₄' ⥤ D₃'} {Bh₂' : D₃' ⥤ D₅} {Ch₂' : D₄' ⥤ D₆}
  (cA : A ⋙ E₂.functor ≅ E₁.functor ⋙ Ah) (cB : B ⋙ E₃.functor ≅ E₂.functor ⋙ Bh)
  (cC : C ⋙ E₄.functor ≅ E₁.functor ⋙ Ch) (cD : D ⋙ E₃.functor ≅ E₄.functor ⋙ Dh)
  (cB' : B' ⋙ E₅.functor ≅ E₃.functor ⋙ Bh') (cC' : C' ⋙ E₆.functor ≅ E₄.functor ⋙ Ch')
  (cD' : D' ⋙ E₅.functor ≅ E₆.functor ⋙ Dh')
  (cB₂ : B₂ ⋙ E₃'.functor ≅ E₂.functor ⋙ Bh₂) (cC₂ : C₂ ⋙ E₄'.functor ≅ E₁.functor ⋙ Ch₂)
  (cD₂ : DA₂ ⋙ E₃'.functor ≅ E₄'.functor ⋙ Dh₂)
  (cB₂' : B₂' ⋙ E₅.functor ≅ E₃'.functor ⋙ Bh₂') (cC₂' : C₂' ⋙ E₆.functor ≅ E₄'.functor ⋙ Ch₂')
  (e : A ⋙ B ≅ C ⋙ D) (e' : D ⋙ B' ≅ C' ⋙ D') (e₂ : A ⋙ B₂ ≅ C₂ ⋙ DA₂)
  (e₂' : DA₂ ⋙ B₂' ≅ C₂' ⋙ D')

/-- **A 2-morphism identity between two pastings passes along transported squares**: if the
pasting of `e`, `e'` and that of `e₂`, `e₂'` are related by `β : B ⋙ B' ⟶ B₂ ⋙ B₂'` and
`α : C ⋙ C' ⟶ C₂ ⋙ C₂'`, with `βh`, `αh` conjugate to `β`, `α` along the pasted comparisons,
then so are the pastings of the transported squares. -/
theorem transportSquareIso_paste_whisker_two {β : B ⋙ B' ⟶ B₂ ⋙ B₂'}
    {α : C ⋙ C' ⟶ C₂ ⋙ C₂'} {βh : Bh ⋙ Bh' ⟶ Bh₂ ⋙ Bh₂'} {αh : Ch ⋙ Ch' ⟶ Ch₂ ⋙ Ch₂'}
    (hβ : IsComparisonConj (Φ₁ := E₂.functor) (Φ₂ := E₅.functor) (squarePaste cB' cB)
      (squarePaste cB₂' cB₂) βh β)
    (hα : IsComparisonConj (Φ₁ := E₁.functor) (Φ₂ := E₆.functor) (squarePaste cC' cC)
      (squarePaste cC₂' cC₂) αh α)
    (he : Functor.whiskerLeft A β ≫ (squarePaste e₂'.symm e₂.symm).symm.hom =
      (squarePaste e'.symm e.symm).symm.hom ≫ Functor.whiskerRight α D') :
    Functor.whiskerLeft Ah βh ≫
        (squarePaste (transportSquareIso E₄' E₃' E₅ E₆ cD₂ cB₂' cC₂' cD' e₂').symm
          (transportSquareIso E₁ E₂ E₃' E₄' cA cB₂ cC₂ cD₂ e₂).symm).symm.hom =
      (squarePaste (transportSquareIso E₄ E₃ E₅ E₆ cD cB' cC' cD' e').symm
          (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).symm).symm.hom ≫
        Functor.whiskerRight αh Dh' := by
  rw [transportSquareIso_squarePaste, transportSquareIso_squarePaste]
  exact transportSquareIso_whisker_two _ _ _ _ _ _ _ _ _ _ _ _ hβ hα he

end TwoPastes

/-! ### The same-colour crossing -/

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hP : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  {C : QuantumGroup.CartanDatum I} (hRq : IsRouquierQ C Q)
  {ν β δ : Multiset I} {i : I}

/-- **The pasting of two copies of `CupCap.moduleCapFIso` carries the crossing to the crossing**
(Webster, arXiv:1309.3796v3, Proposition 7.21): with the derived crossings
`derivedIndCrossOfEq` on `𝔉⁺_i²` and `𝔉_i²`, the transport of `CupCap.capFDerivedIso_cross`.
Route hypotheses (tracked): those of `CupCap.moduleCapFIso`. -/
theorem moduleCapFIso_cross (h : ({i} : Multiset I) + ν = β) (h' : ({i} : Multiset I) + β = δ)
    (hp : ({i} : Multiset I) + (ν + ν₀) = β + ν₀)
    (hp' : ({i} : Multiset I) + (β + ν₀) = δ + ν₀) :
    Functor.whiskerLeft (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L ν)
        (derivedIndCrossOfEq (plusLabels Λ Λc j hj) hRq hQ i i hp hp' hp hp') ≫
        (squarePaste (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h' hp').symm
          (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp).symm).symm.hom =
      (squarePaste (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h' hp').symm
          (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp).symm).symm.hom ≫
        Functor.whiskerRight (derivedIndCrossOfEq Λ hRq hQ i i h h' h h')
          (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L δ) := by
  subst h h'
  unfold moduleCapFIso
  refine transportSquareIso_paste_whisker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    (capFDerivedIso_cross ν i hL hQ hκ hP hPL hfin hproj C hRq)
  · unfold dgPlusFCross
    exact isComparisonConj_comparisonConj _ _ _ _
  · unfold dgBlackFCross
    exact isComparisonConj_comparisonConj _ _ _ _

/-! ### Crossings of different colours -/

set_option hygiene false in
local notation "EA" μ:max =>
  derivedComparisonEquivalence.{0, 0} (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ
set_option hygiene false in
local notation "EP" μ:max =>
  derivedComparisonEquivalence.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (μ + ν₀))ᵐᵒᵖ

/-- **`CupCap.moduleCapFIso` along any content equality, for `j < ℓ`**, is the transport of
`CupCap.capFDerivedIsoOfData'` for the cap data `CupCap.capFDataMid`. -/
theorem moduleCapFIso_eq_transportMid (hjℓ : j < ℓ) (h : ({i} : Multiset I) + ν = β)
    (hp : ({i} : Multiset I) + (ν + ν₀) = β + ν₀) :
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ i h C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ i h C hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q (plusLabels Λ Λc j hj) i hp C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q (plusLabels Λ Λc j hj) i hp C
      hRq
    letI := projective_midCapBimodule (j := j) (hj := hj) (Λ := Λ) (ν := ν) hL hQ hκ hP hPL
      hfin hproj
    letI := projective_midCapBimodule (j := j) (hj := hj) (Λ := Λ) (ν := β) hL hQ hκ hP hPL
      hfin hproj
    moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp =
      transportSquareIso (EA ν) (EP ν) (EP β) (EA β)
        (moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L ν)
        (derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ h C hRq hp)
        (derivedBlackFOfEqComparisonIso.{0, 0} Q Λ h C hRq)
        (moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L β)
        (capFDerivedIsoOfData'.{0, 0} h C hRq (capFDataMid (hL := hL) (ν := ν) (i := i)
          (midKLRRel hκ hP hPL) (midKLRRel hκ hP hPL) hP hPL hκ hjℓ)) := by
  subst h
  unfold moduleCapFIso
  simp only [capFDerivedIso, dite_eq_left hjℓ]
  rfl

/-- **`CupCap.moduleCapFIso` along any content equality, for `j = ℓ`**, is the transport of
`CupCap.capFDerivedIsoOfData'` for the cap data `CupCap.capFDataTop`. -/
theorem moduleCapFIso_eq_transportTop (hjℓ : ¬ j < ℓ) (h : ({i} : Multiset I) + ν = β)
    (hp : ({i} : Multiset I) + (ν + ν₀) = β + ν₀) :
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q Λ i h C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q Λ i h C hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q (plusLabels Λ Λc j hj) i hp C hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q (plusLabels Λ Λc j hj) i hp C
      hRq
    letI := projective_midCapBimodule (j := j) (hj := hj) (Λ := Λ) (ν := ν) hL hQ hκ hP hPL
      hfin hproj
    letI := projective_midCapBimodule (j := j) (hj := hj) (Λ := Λ) (ν := β) hL hQ hκ hP hPL
      hfin hproj
    moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp =
      transportSquareIso (EA ν) (EP ν) (EP β) (EA β)
        (moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L ν)
        (derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ h C hRq hp)
        (derivedBlackFOfEqComparisonIso.{0, 0} Q Λ h C hRq)
        (moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L β)
        (capFDerivedIsoOfData'.{0, 0} h C hRq (capFDataTop (hL := hL) (ν := ν) (i := i)
          (midKLRRel hκ hP hPL) (midKLRRel hκ hP hPL) hP hPL hκ hjℓ)) := by
  subst h
  unfold moduleCapFIso
  simp only [capFDerivedIso, dite_eq_right hjℓ]
  rfl

section Mixed

variable {a b : I}

set_option hygiene false in
local notation "νa" => ((Singleton.singleton a : Multiset I) + ν)
set_option hygiene false in
local notation "νb" => ((Singleton.singleton b : Multiset I) + ν)
set_option hygiene false in
local notation "νab" =>
  ((Singleton.singleton a : Multiset I) + ((Singleton.singleton b : Multiset I) + ν))

/-- **The pastings of `CupCap.moduleCapFIso` carry the crossing of different colours to the
crossing** (Webster, arXiv:1309.3796v3, Proposition 7.21): with the derived crossings
`derivedIndCrossOfEq` on `𝔉⁺_b 𝔉⁺_a ⟶ 𝔉⁺_a 𝔉⁺_b` and `𝔉_b 𝔉_a ⟶ 𝔉_a 𝔉_b`, the transport of
`CupCap.capFDerivedIsoPaste'Mid_mixedCross` (`j < ℓ`) and
`CupCap.capFDerivedIsoPaste'Top_mixedCross` (`j = ℓ`). Route hypotheses (tracked): those of
`CupCap.moduleCapFIso`. -/
theorem moduleCapFIso_mixedCross (hab : a ≠ b)
    (hp₁ : ({b} : Multiset I) + (ν + ν₀) = νb + ν₀)
    (hp₂ : ({a} : Multiset I) + (νb + ν₀) = νab + ν₀)
    (hp₃ : ({a} : Multiset I) + (ν + ν₀) = νa + ν₀)
    (hp₄ : ({b} : Multiset I) + (νa + ν₀) = νab + ν₀) :
    Functor.whiskerLeft (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L ν)
        (derivedIndCrossOfEq (plusLabels Λ Λc j hj) hRq hQ a b hp₁ hp₂ hp₃ hp₄) ≫
        (squarePaste (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq (mixedSwap ν a b) hp₄).symm
          (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq (rfl : _ = νa) hp₃).symm).symm.hom =
      (squarePaste (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq (rfl : _ = νab) hp₂).symm
          (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq (rfl : _ = νb) hp₁).symm).symm.hom ≫
        Functor.whiskerRight (derivedIndCrossOfEq Λ hRq hQ a b rfl rfl rfl (mixedSwap ν a b))
          (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L νab) := by
  by_cases hjℓ : j < ℓ
  · rw [moduleCapFIso_eq_transportMid hL hQ hκ hP hPL hfin hproj hRq hjℓ (mixedSwap ν a b) hp₄,
      moduleCapFIso_eq_transportMid hL hQ hκ hP hPL hfin hproj hRq hjℓ (rfl : _ = νa) hp₃,
      moduleCapFIso_eq_transportMid hL hQ hκ hP hPL hfin hproj hRq hjℓ (rfl : _ = νab) hp₂,
      moduleCapFIso_eq_transportMid hL hQ hκ hP hPL hfin hproj hRq hjℓ (rfl : _ = νb) hp₁]
    refine transportSquareIso_paste_whisker_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ?_ ?_ (capFDerivedIsoPaste'Mid_mixedCross.{0, 0} hL hQ hκ hP hPL hfin hproj C hRq ν a b hjℓ
        hab)
    · unfold dgPlusFMixedCross
      exact isComparisonConj_comparisonConj _ _ _ _
    · unfold dgBlackFMixedCross
      exact isComparisonConj_comparisonConj _ _ _ _
  · rw [moduleCapFIso_eq_transportTop hL hQ hκ hP hPL hfin hproj hRq hjℓ (mixedSwap ν a b) hp₄,
      moduleCapFIso_eq_transportTop hL hQ hκ hP hPL hfin hproj hRq hjℓ (rfl : _ = νa) hp₃,
      moduleCapFIso_eq_transportTop hL hQ hκ hP hPL hfin hproj hRq hjℓ (rfl : _ = νab) hp₂,
      moduleCapFIso_eq_transportTop hL hQ hκ hP hPL hfin hproj hRq hjℓ (rfl : _ = νb) hp₁]
    refine transportSquareIso_paste_whisker_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ?_ ?_ (capFDerivedIsoPaste'Top_mixedCross.{0, 0} hL hQ hκ hP hPL hfin hproj C hRq ν a b hjℓ
        hab)
    · unfold dgPlusFMixedCross
      exact isComparisonConj_comparisonConj _ _ _ _
    · unfold dgBlackFMixedCross
      exact isComparisonConj_comparisonConj _ _ _ _

end Mixed

end Categorification.Stendhal.CupCap

