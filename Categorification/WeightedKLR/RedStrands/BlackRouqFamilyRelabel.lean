/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackRouqLocQ
import Categorification.TwoRep.RouqTransDataBrundan
import Categorification.TwoRep.RouqTransDataMate

/-!
# Webster's derived action along equal labels and weights

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6, §5.1,
Theorem 4.31, used in the proof of Proposition 7.22. The Rouquier family
`Stendhal.blackRouqFamily` of Webster's derived action depends on the red labels `Λ`, the weight
`Λ₀`, the chosen derived categories and a presentation `P` with the hypotheses of Theorem 4.30.
Two such families with equal labels and weights (for example the labels `λ⁺` reached from `λ` by
two different cups, as in the S-move) are related by the identity on weight spaces:
`Stendhal.blackRouqFamilyRelabel`, with its compatibility with the generating 2-morphisms
`Stendhal.blackRouqFamilyRelabel_compat`. The presentations need not agree: Rouquier's local
data, which is where they enter, is matched by Brundan's formulas
(`RouqFamily.RouqTransData.unitL_of_compat`, `RouqFamily.RouqTransData.counitL_of_compat`).

## Main definitions

* `Stendhal.blackRouqFamilyIdData`, `Stendhal.blackRouqFamilyRelabel`.

## Main results

* `Stendhal.blackRouqFamilyIdData_compat`, `Stendhal.blackRouqFamilyRelabel_compat`.
-/

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Bicategory QuantumGroup KLR TwoRep CyclotomicAction
  KL3.Diagram StringDiagrams DoubleDiagram
open Categorification.Diagrams.BicatInterp

universe u w u₁

/-! ### Identity squares -/

section Unitors

variable {B : Type*} [Bicategory B] {a b c : B}

/-- **The identity squares are natural**: `η ▷ 𝟙 ≫ (unitIso g)⁻¹ = (unitIso f)⁻¹ ≫ 𝟙 ◁ η`. -/
theorem unitIso_symm_hom_naturality {f g : a ⟶ b} (η : f ⟶ g) :
    η ▷ 𝟙 b ≫ (unitIso g).symm.hom = (unitIso f).symm.hom ≫ 𝟙 a ◁ η := by
  simp only [unitIso, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  bicategory

/-- **Pasting identity squares** gives the identity square of the composite. -/
theorem pasteIso_unitIso_symm (f : a ⟶ b) (g : b ⟶ c) :
    pasteIso (unitIso f).symm (unitIso g).symm = (unitIso (f ≫ g)).symm := by
  ext
  simp only [pasteIso_hom, unitIso, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The identity square of `𝟙` read in both directions. -/
theorem unitIso_id_hom : (unitIso (𝟙 a)).hom = (unitIso (𝟙 a)).symm.hom := by
  simp only [unitIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

end Unitors

/-! ### The identity between two presentations of the same derived action -/

section Relabel

open scoped Classical

variable {I : Type} {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {C : CartanDatum I} {hQ : IsRouquierQ C Q}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y}
  {m : ℕ} (hsym : KLRSymm Q)

section Same

variable {Λ : Fin m → I →₀ ℕ}
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  {Λ₀ : X}
  {P₁ : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP₁ : CoverRelsNegligible.{0, 0, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := m)) 0 :
      I ⊕ Fin m → ℤ) P₁)
  (hwf₁ : P₁.WFDom)
  (hΛ₀₁ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin m, (Λ r i : ℤ))
  {P₂ : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP₂ : CoverRelsNegligible.{0, 0, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := m)) 0 :
      I ⊕ Fin m → ℤ) P₂)
  (hwf₂ : P₂.WFDom)
  (hΛ₀₂ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin m, (Λ r i : ℤ))

/-- **The identity of Webster's derived action as generator data** between the Rouquier
families built from two presentations `P₁`, `P₂` (both with the hypotheses of Theorem 4.30):
the identity on each weight space, with the identity squares. -/
def blackRouqFamilyIdData :
    RouqFamily.RouqTransData (blackRouqFamily hP₁ hwf₁ hsym hΛ₀₁)
      (blackRouqFamily hP₂ hwf₂ hsym hΛ₀₂) where
  app _ := 𝟙 _
  isoE i _ _ h := (unitIso (blackRouqE Λ hQ RD Λ₀ i h)).symm
  isoF i _ _ h := (unitIso (blackRouqF Q Λ RD Λ₀ i h)).symm

/-- **The identity of Webster's derived action is compatible with the generating 2-morphisms**
(`RouqFamily.RouqTransData.Compat`). The dots, crossings, units and counits of the two families
agree, and the fields for the left adjunctions, which depend on the presentations through
Rouquier's local data, follow by Brundan's formulas. -/
theorem blackRouqFamilyIdData_compat (Sc : CL.CLScalars C k) :
    (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).Compat Sc := by
  have hdot : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      (blackRouqFamily hP₁ hwf₁ hsym hΛ₀₁).dot i h ▷
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app y ≫
          ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE i h).hom =
        ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE i h).hom ≫
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app x ◁
            (blackRouqFamily hP₂ hwf₂ hsym hΛ₀₂).dot i h := fun i _ _ h =>
    unitIso_symm_hom_naturality _
  have hcross : ∀ (i j : I) {a b c d : X} (h₁ : a + RD.iX j = b) (h₂ : b + RD.iX i = d)
      (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX j = d),
      (blackRouqFamily hP₁ hwf₁ hsym hΛ₀₁).cross i j h₁ h₂ h₃ h₄ ▷
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app d ≫
          (pasteIso ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE i h₃)
            ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE j h₄)).hom =
        (pasteIso ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE j h₁)
            ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE i h₂)).hom ≫
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app a ◁
            (blackRouqFamily hP₂ hwf₂ hsym hΛ₀₂).cross i j h₁ h₂ h₃ h₄ := by
    intro i j _ _ _ _ h₁ h₂ h₃ h₄
    change _ ≫ (pasteIso (unitIso _).symm (unitIso _).symm).hom =
      (pasteIso (unitIso _).symm (unitIso _).symm).hom ≫ _
    rw [pasteIso_unitIso_symm, pasteIso_unitIso_symm]
    exact unitIso_symm_hom_naturality _
  have hunit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      ((blackRouqFamily hP₁ hwf₁ hsym hΛ₀₁).adj i h).unit ▷
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app x ≫
          (pasteIso ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE i h)
            ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoF i h)).hom =
        (unitIso ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app x)).hom ≫
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app x ◁
            ((blackRouqFamily hP₂ hwf₂ hsym hΛ₀₂).adj i h).unit := by
    intro i _ _ h
    change _ ≫ (pasteIso (unitIso _).symm (unitIso _).symm).hom = _
    erw [pasteIso_unitIso_symm, unitIso_id_hom]
    exact unitIso_symm_hom_naturality _
  have hcounit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
      ((blackRouqFamily hP₁ hwf₁ hsym hΛ₀₁).adj i h).counit ▷
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app y ≫
          (unitIso ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app y)).hom =
        (pasteIso ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoF i h)
            ((blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).isoE i h)).hom ≫
          (blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂).app y ◁
            ((blackRouqFamily hP₂ hwf₂ hsym hΛ₀₂).adj i h).counit := by
    intro i _ _ h
    change _ = (pasteIso (unitIso _).symm (unitIso _).symm).hom ≫ _
    erw [pasteIso_unitIso_symm, unitIso_id_hom]
    exact unitIso_symm_hom_naturality _
  have hcounitL := fun i {x y : X} (h : x + RD.iX i = y) =>
    RouqFamily.RouqTransData.counitL_of_compat hdot
      (fun i _ _ _ h₁ h₂ => hcross i i h₁ h₂ h₁ h₂) hunit hcounit i h
  exact
    { dot := fun i _ _ h => hdot i h
      dotDn := RouqFamily.RouqTransData.dotDn_of_dot _ (fun i _ _ h => hcounit i h)
        (fun i _ _ h => hdot i h)
      cross := hcross
      crossDn := RouqFamily.RouqTransData.crossDn_of_cross _ Sc hcounitL hcross
      unitL := RouqFamily.RouqTransData.unitL_of_counitL _ hcounitL
      unit := fun i _ _ h => hunit i h
      counitL := hcounitL
      counit := fun i _ _ h => hcounit i h }

end Same

variable {Λ₁ Λ₂ : Fin m → I →₀ ℕ}
  [inst₁ : ∀ β : Multiset I,
    HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ₁ β)ᵐᵒᵖ)]
  [inst₂ : ∀ β : Multiset I,
    HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ₂ β)ᵐᵒᵖ)]
  {Λ₀₁ Λ₀₂ : X}
  {P₁ : Presentation.{0, 0}
    (signature (coordinateDatum Λ₁ C) (redWeight (cyclotomicCoverWeightDatum Λ₁ C))) k}
  (hP₁ : CoverRelsNegligible.{0, 0, w} Λ₁ C hQ (coverDotCentral Λ₁ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ₁ C) (cyclotomicCoverHighest (I := I) (ℓ := m)) 0 :
      I ⊕ Fin m → ℤ) P₁)
  (hwf₁ : P₁.WFDom)
  (hΛ₀₁ : ∀ i, RD.pair (RD.iY i) Λ₀₁ = ∑ r : Fin m, (Λ₁ r i : ℤ))
  {P₂ : Presentation.{0, 0}
    (signature (coordinateDatum Λ₂ C) (redWeight (cyclotomicCoverWeightDatum Λ₂ C))) k}
  (hP₂ : CoverRelsNegligible.{0, 0, w} Λ₂ C hQ (coverDotCentral Λ₂ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ₂ C) (cyclotomicCoverHighest (I := I) (ℓ := m)) 0 :
      I ⊕ Fin m → ℤ) P₂)
  (hwf₂ : P₂.WFDom)
  (hΛ₀₂ : ∀ i, RD.pair (RD.iY i) Λ₀₂ = ∑ r : Fin m, (Λ₂ r i : ℤ))

/-- **Webster's derived action along equal labels and weights, as generator data**: for
`Λ₁ = Λ₂`, `Λ₀₁ = Λ₀₂` and matching derived categories (`hinst`), the identity between the
Rouquier families `blackRouqFamily` of the two sets of data (`blackRouqFamilyIdData` after
substitution). Used for the S-move, where the labels `λ⁺` reached from `λ` by the two cups agree
only propositionally. -/
def blackRouqFamilyRelabel (hΛ : Λ₁ = Λ₂) (hw : Λ₀₁ = Λ₀₂) (hinst : HEq inst₁ inst₂) :
    RouqFamily.RouqTransData (blackRouqFamily hP₁ hwf₁ hsym hΛ₀₁)
      (blackRouqFamily hP₂ hwf₂ hsym hΛ₀₂) := by
  subst hΛ hw
  cases hinst
  exact blackRouqFamilyIdData hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂

/-- **`blackRouqFamilyRelabel` is compatible with the generating 2-morphisms**
(`RouqFamily.RouqTransData.Compat`, from `blackRouqFamilyIdData_compat`). -/
theorem blackRouqFamilyRelabel_compat (hΛ : Λ₁ = Λ₂) (hw : Λ₀₁ = Λ₀₂)
    (hinst : HEq inst₁ inst₂) (Sc : CL.CLScalars C k) :
    (blackRouqFamilyRelabel hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂ hΛ hw hinst).Compat Sc := by
  subst hΛ hw
  cases hinst
  exact blackRouqFamilyIdData_compat hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂ Sc

end Relabel

end Categorification.Stendhal
