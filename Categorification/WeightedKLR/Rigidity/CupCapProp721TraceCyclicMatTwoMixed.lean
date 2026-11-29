/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721TraceCyclicMatTwo
import Categorification.WeightedKLR.Rigidity.CupCapProp721TraceCyclicTwoMixed

/-!
# The two-step traces of two composite matrix maps against a 2-morphism between them

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31,
as used in §7.3, proof of Proposition 7.21, for the crossing of two strands of different colours
on `𝔉_a 𝔉_b`. Let `G, G' : C ⥤ D` be additive functors with matrix maps along injections
`e`, `e'` into the same family `Y`, and `θ : G ⟶ G'`. The **rectangular matrix of `θ`**
(`KLR.Diagram.MatEnd.natEmbMixed`) is the corner element of `G'` whose columns are the columns
of the corner generator of `G` followed by `θ`; under the completion it is the corner generator
of `G` followed by the completed `θ` (`KLR.Diagram.MatEnd.karoubiCorner_natEmbMixed`). For
`G = G'` it is the right multiple of the generator by the diagonal matrix of `θ`
(cf. `KLR.Diagram.MatEnd.natEmb`).

For two composites `F₁ ⋙ F₂` and `F₁' ⋙ F₂'` with completed adjunctions, and
`θ, θ'' : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂'` such that the conjugate of the completed `θ` along the composite
adjunctions `F' ⊣ E`, conjugated back along the composite adjunctions `E ⊣ F'`, is the completed
`θ''`, the two-step traces satisfy `τ^φ₁₂(c w) = τ^ψ₁₂(w φ₂(φ₁(1)) c'' ψ₂(ψ₁(1)))` for the
rectangular matrices `c`, `c''` of `θ`, `θ''` (`KLR.Diagram.MatEnd.resIndTrace₂_twisted`). This is
the hypothesis of `CupCap.conjugateEquiv_twisted_eq_of_trace`.

## Main definitions

* `KLR.Diagram.MatEnd.natEmbMixed`.

## Main results

* `CupCap.unit_map_counit_twisted`: closing past a 2-morphism with a double conjugate.
* `KLR.Diagram.MatEnd.karoubiCorner_natEmbMixed`, `KLR.Diagram.MatEnd.karoubiMatrixOpY_natEmbMixed`.
* `KLR.Diagram.MatEnd.resIndTrace₂_twisted`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MulOpposite Categorification.InductionAlong

namespace Categorification.Stendhal.CupCap

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] {L L' : C ⥤ D}
  {R R' : D ⥤ C} (A : L ⊣ R) (A' : L' ⊣ R') (B : R ⊣ L) (B' : R' ⊣ L')

/-- **Closing past a 2-morphism with a double conjugate**: if the conjugate of `θ : L ⟶ L'` along
`L' ⊣ R'`, `L ⊣ R`, conjugated back along `R ⊣ L`, `R' ⊣ L'`, is `θ''`, then closing `θ ≫ D`
with `L ⊣ R`, `R ⊣ L` is closing `D ≫ θ''` with `L' ⊣ R'`, `R' ⊣ L'`, for `D : L' X ⟶ L X`. -/
theorem unit_map_counit_twisted (θ θ'' : L ⟶ L')
    (hθ : conjugateEquiv B B' (conjugateEquiv A' A θ) = θ'') (X : C) (V : L'.obj X ⟶ L.obj X) :
    A.unit.app X ≫ R.map (θ.app X ≫ V) ≫ B.counit.app X =
      A'.unit.app X ≫ R'.map (V ≫ θ''.app X) ≫ B'.counit.app X := by
  have hu := unit_conjugateEquiv A' A θ X
  have hc := conjugateEquiv_counit B B' (conjugateEquiv A' A θ) X
  rw [hθ] at hc
  have hn := (conjugateEquiv A' A θ).naturality V
  rw [R.map_comp, R'.map_comp]
  simp only [Category.assoc]
  rw [hc, ← reassoc_of% hu, reassoc_of% hn]

end Categorification.Stendhal.CupCap

namespace Categorification.KLR.Diagram.MatEnd

open Categorification.Stendhal.CupCap

attribute [local instance] HomTensor.bimodule

section Rect

universe v w

variable {C : Type*} [Category.{v} C] [Preadditive C] {D : Type*} [Category.{v} D]
  [Preadditive D] {ι κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : ι → C} {Y : κ → D} (G G' : C ⥤ D) [G.Additive] [G'.Additive] {e e' : ι → κ}
  (he : Function.Injective e) (h : ∀ i, G.obj (X i) = Y (e i))
  (he' : Function.Injective e') (h' : ∀ i, G'.obj (X i) = Y (e' i))

/-- **The rectangular matrix of a 2-morphism `θ : G ⟶ G'`**: the corner element of `G'` whose
column at `i` is the column of the corner generator of `G` at `i` followed by `θ`. -/
def natEmbMixed (θ : G ⟶ G') : Corner (mapEmbOp G' he' h') :=
  (cornerEquiv G' he' h').symm
    (fun a i => cornerEquiv G he h (unitGen (mapEmbOp G he h)) a i ≫ θ.app (X i))

omit [DecidableEq κ] in
theorem matNatTrans_familySum_mixed (θ : G ⟶ G') :
    ((matNatTrans θ).app (familySum X) ≫ G'.mapMat_.map (𝟙 (familySum X)) :
      familySum (fun i => G.obj (X i)) ⟶ familySum (fun i => G'.obj (X i))) =
      toFamilyHom (fun i => G.obj (X i)) (fun i => G'.obj (X i))
        (fun i j => G.map ((1 : MatEnd X) i j) ≫ θ.app (X j)) := by
  rw [G'.mapMat_.map_id]
  refine (Category.comp_id _).trans ?_
  funext (a : Fin (Fintype.card ι)) (b : Fin (Fintype.card ι))
  change G.map ((𝟙 (familySum X) : familySum X ⟶ familySum X) a b) ≫
      θ.app (X ((Fintype.equivFin ι).symm b)) =
    G.map ((1 : MatEnd X) ((Fintype.equivFin ι).symm a) ((Fintype.equivFin ι).symm b)) ≫
      θ.app (X ((Fintype.equivFin ι).symm b))
  congr 2
  exact (congrFun (congrFun (map_one (familyMatrixEquiv X)) a) b).symm

/-- **The rectangular matrix of `θ` is the corner generator of `G` followed by the completed
`θ`.** -/
theorem karoubiCorner_natEmbMixed (θ : G ⟶ G') :
    karoubiCorner G' he' h' (natEmbMixed G G' he h he' h' θ) =
      karoubiGen G he h ≫ (completionMap₂ θ).app ((toKaroubi _).obj (familySum X)) := by
  apply Karoubi.hom_ext
  change toFamilyHom Y _ (cornerEquiv G' he' h' (natEmbMixed G G' he h he' h' θ)) =
    toFamilyHom Y _ (cornerEquiv G he h (unitGen (mapEmbOp G he h))) ≫
      ((matNatTrans θ).app (familySum X) ≫ G'.mapMat_.map (𝟙 (familySum X)) :
        familySum (fun i => G.obj (X i)) ⟶ familySum (fun i => G'.obj (X i)))
  rw [matNatTrans_familySum_mixed, toFamilyHom_comp, natEmbMixed, AddEquiv.apply_symm_apply]
  congr 1
  funext a j
  rw [Finset.sum_eq_single j]
  · rw [one_apply_self, G.map_id, Category.id_comp]
  · intro l _ hl
    rw [one_apply_of_ne hl, G.map_zero, Limits.zero_comp, Limits.comp_zero]
  · simp

/-- **The rectangular matrix of `θ` followed by the generator of `G'`** is the generator of `G`
followed by the completed `θ`. -/
theorem karoubiMatrixOpY_natEmbMixed (θ : G ⟶ G') :
    (karoubiMatrixOpY Y (natEmbMixed G G' he h he' h' θ).1).unop ≫ karoubiGen G' he' h' =
      karoubiGen G he h ≫ (completionMap₂ θ).app ((toKaroubi _).obj (familySum X)) := by
  rw [← karoubiCorner_natEmbMixed, ← karoubiCorner_smul]
  exact congrArg _ (Subtype.ext (natEmbMixed G G' he h he' h' θ).2)

/-- The rectangular matrix of `θ` as a morphism of completed sums: generator of `G`, completed
`θ`, section of `G'`. -/
theorem karoubiMatrixOpY_natEmbMixed_eq (θ : G ⟶ G') :
    (karoubiMatrixOpY Y (natEmbMixed G G' he h he' h' θ).1).unop =
      karoubiGen G he h ≫ (completionMap₂ θ).app ((toKaroubi _).obj (familySum X)) ≫
        karoubiSect G' h' := by
  have hfix : (natEmbMixed G G' he h he' h' θ).1 * mapEmbOp G' he' h' 1 =
      (natEmbMixed G G' he h he' h' θ).1 := (natEmbMixed G G' he h he' h' θ).2
  conv_lhs => rw [← hfix]
  rw [map_mul, unop_mul, End.mul_def, ← karoubiGen_sect G' he' h', ← Category.assoc,
    karoubiMatrixOpY_natEmbMixed, Category.assoc]

/-- The rectangular matrix of `θ` is fixed on the left by `G(1)`. -/
theorem mapEmbOp_one_mul_natEmbMixed (θ : G ⟶ G') :
    mapEmbOp G he h 1 * (natEmbMixed G G' he h he' h' θ).1 =
      (natEmbMixed G G' he h he' h' θ).1 := by
  apply (karoubiMatrixOpY Y).injective
  apply unop_injective
  rw [map_mul, unop_mul, End.mul_def, karoubiMatrixOpY_natEmbMixed_eq, ← Category.assoc,
    karoubiMatrixOpY_gen]

end Rect

section Two

variable {C₀ C₁ C₁' C₂ : Type} [Category.{0} C₀] [Preadditive C₀] [Category.{0} C₁]
  [Preadditive C₁] [Category.{0} C₁'] [Preadditive C₁'] [Category.{0} C₂] [Preadditive C₂]
  {τ₀ τ₁ τ₁' τ₂ : Type} [Fintype τ₀] [DecidableEq τ₀] [Fintype τ₁] [DecidableEq τ₁]
  [Fintype τ₁'] [DecidableEq τ₁'] [Fintype τ₂] [DecidableEq τ₂] {X₀ : τ₀ → C₀} {X₁ : τ₁ → C₁}
  {X₁' : τ₁' → C₁'} {X₂ : τ₂ → C₂}
  (F₁ : C₀ ⥤ C₁) (F₂ : C₁ ⥤ C₂) (F₁' : C₀ ⥤ C₁') (F₂' : C₁' ⥤ C₂) [F₁.Additive] [F₂.Additive]
  [F₁'.Additive] [F₂'.Additive] {e₁ : τ₀ → τ₁} {e₂ : τ₁ → τ₂} {e₁' : τ₀ → τ₁'} {e₂' : τ₁' → τ₂}
  (he₁ : Function.Injective e₁) (h₁ : ∀ i, F₁.obj (X₀ i) = X₁ (e₁ i))
  (he₂ : Function.Injective e₂) (h₂ : ∀ j, F₂.obj (X₁ j) = X₂ (e₂ j))
  (he₁' : Function.Injective e₁') (h₁' : ∀ i, F₁'.obj (X₀ i) = X₁' (e₁' i))
  (he₂' : Function.Injective e₂') (h₂' : ∀ j, F₂'.obj (X₁' j) = X₂ (e₂' j))
  {E₁ : Karoubi (Mat_ C₁) ⥤ Karoubi (Mat_ C₀)} [E₁.Additive]
  (a₁ : mapKaroubi F₁.mapMat_ ⊣ E₁) (a₁r : E₁ ⊣ mapKaroubi F₁.mapMat_)
  {J₁ : Type} [Fintype J₁]
  (π₁ : J₁ → (E₁.obj ((toKaroubi _).obj (familySum X₁)) ⟶ (toKaroubi _).obj (familySum X₀)))
  (ι₁ : J₁ → ((toKaroubi _).obj (familySum X₀) ⟶ E₁.obj ((toKaroubi _).obj (familySum X₁))))
  (hπ₁ : ∑ j, π₁ j ≫ ι₁ j = 𝟙 _)
  {E₂ : Karoubi (Mat_ C₂) ⥤ Karoubi (Mat_ C₁)} [E₂.Additive]
  (a₂ : mapKaroubi F₂.mapMat_ ⊣ E₂) (a₂r : E₂ ⊣ mapKaroubi F₂.mapMat_)
  {J₂ : Type} [Fintype J₂]
  (π₂ : J₂ → (E₂.obj ((toKaroubi _).obj (familySum X₂)) ⟶ (toKaroubi _).obj (familySum X₁)))
  (ι₂ : J₂ → ((toKaroubi _).obj (familySum X₁) ⟶ E₂.obj ((toKaroubi _).obj (familySum X₂))))
  (hπ₂ : ∑ j, π₂ j ≫ ι₂ j = 𝟙 _)
  {E₁' : Karoubi (Mat_ C₁') ⥤ Karoubi (Mat_ C₀)} [E₁'.Additive]
  (b₁ : mapKaroubi F₁'.mapMat_ ⊣ E₁') (b₁r : E₁' ⊣ mapKaroubi F₁'.mapMat_)
  {K₁ : Type} [Fintype K₁]
  (ρ₁ : K₁ → (E₁'.obj ((toKaroubi _).obj (familySum X₁')) ⟶ (toKaroubi _).obj (familySum X₀)))
  (κ₁ : K₁ → ((toKaroubi _).obj (familySum X₀) ⟶ E₁'.obj ((toKaroubi _).obj (familySum X₁'))))
  (hρ₁ : ∑ j, ρ₁ j ≫ κ₁ j = 𝟙 _)
  {E₂' : Karoubi (Mat_ C₂) ⥤ Karoubi (Mat_ C₁')} [E₂'.Additive]
  (b₂ : mapKaroubi F₂'.mapMat_ ⊣ E₂') (b₂r : E₂' ⊣ mapKaroubi F₂'.mapMat_)
  {K₂ : Type} [Fintype K₂]
  (ρ₂ : K₂ → (E₂'.obj ((toKaroubi _).obj (familySum X₂)) ⟶ (toKaroubi _).obj (familySum X₁')))
  (κ₂ : K₂ → ((toKaroubi _).obj (familySum X₁') ⟶ E₂'.obj ((toKaroubi _).obj (familySum X₂))))
  (hρ₂ : ∑ j, ρ₂ j ≫ κ₂ j = 𝟙 _)

set_option hygiene false in
local notation "K₀" => (toKaroubi _).obj (familySum X₀)
set_option hygiene false in
local notation "L₁" => mapKaroubi F₁.mapMat_
set_option hygiene false in
local notation "L₂" => mapKaroubi F₂.mapMat_
set_option hygiene false in
local notation "L₁'" => mapKaroubi F₁'.mapMat_
set_option hygiene false in
local notation "L₂'" => mapKaroubi F₂'.mapMat_
set_option hygiene false in
local notation "M₁" => resIndAdjunction F₁ he₁ h₁ a₁ a₁r π₁ ι₁ hπ₁
set_option hygiene false in
local notation "M₂" => resIndAdjunction F₂ he₂ h₂ a₂ a₂r π₂ ι₂ hπ₂
set_option hygiene false in
local notation "N₁" => resIndAdjunction F₁' he₁' h₁' b₁ b₁r ρ₁ κ₁ hρ₁
set_option hygiene false in
local notation "N₂" => resIndAdjunction F₂' he₂' h₂' b₂ b₂r ρ₂ κ₂ hρ₂

/-- The rectangular matrix of `θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂'`, as an element of `(MatEnd X₂)ᵐᵒᵖ`. -/
abbrev compNatEmbMixed (θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂') : (MatEnd X₂)ᵐᵒᵖ :=
  (natEmbMixed (F₁ ⋙ F₂) (F₁' ⋙ F₂') (he₂.comp he₁) (compEq F₁ F₂ h₁ h₂) (he₂'.comp he₁')
    (compEq F₁' F₂' h₁' h₂') θ).1

/-- The completed `θ` between the composites of the completed functors. -/
abbrev compCompletionMixed (θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂') : (L₁) ⋙ (L₂) ⟶ (L₁') ⋙ (L₂') :=
  completionMap₂ θ

omit [Fintype τ₁'] [DecidableEq τ₁'] in
/-- The rectangular matrix of `θ` is fixed on the left by `φ₂(φ₁(1))`. -/
theorem compNatEmbMixed_fixed (θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂') :
    mapEmbOp F₂ he₂ h₂ (mapEmbOp F₁ he₁ h₁ 1) *
        compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ =
      compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ := by
  rw [← mapEmbOp_comp F₁ F₂ he₁ h₁ he₂ h₂]
  exact mapEmbOp_one_mul_natEmbMixed _ _ _ _ _ _ θ

omit [Fintype τ₁] [DecidableEq τ₁] in
/-- The rectangular matrix of `θ` is fixed on the right by `ψ₂(ψ₁(1))`. -/
theorem compNatEmbMixed_mul_fixed (θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂') :
    compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ *
        mapEmbOp F₂' he₂' h₂' (mapEmbOp F₁' he₁' h₁' 1) =
      compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ := by
  rw [← mapEmbOp_comp F₁' F₂' he₁' h₁' he₂' h₂']
  exact (natEmbMixed _ _ _ _ _ _ θ).2

/-- The rectangular matrix of `θ` followed by the composite generator of `F₁' ⋙ F₂'`. -/
theorem compNatEmbMixed_karoubiGen (θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂') :
    (karoubiMatrixOpY X₂ (compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂'
        θ)).unop ≫ karoubiGen F₂' he₂' h₂' ≫ (L₂').map (karoubiGen F₁' he₁' h₁') =
      (karoubiGen F₂ he₂ h₂ ≫ (L₂).map (karoubiGen F₁ he₁ h₁)) ≫
        (compCompletionMixed F₁ F₂ F₁' F₂' θ).app K₀ := by
  rw [← karoubiGen_comp F₁ F₂ he₁ h₁ he₂ h₂, ← karoubiGen_comp F₁' F₂' he₁' h₁' he₂' h₂']
  exact karoubiMatrixOpY_natEmbMixed _ _ _ _ _ _ θ

/-- The diagram closed by both two-step traces: `F₂''(sect₁') ≫ sect₂' ≫ w ≫ F₂'(gen₁)`, from
`F₂'' F₁'' G_{X₀}` to `F₂' F₁' G_{X₀}`. -/
abbrev twoStepDiagramMixed (w : Corner (mapEmbOp F₂ he₂ h₂)) :
    (L₂').obj ((L₁').obj K₀) ⟶ (L₂).obj ((L₁).obj K₀) :=
  (L₂').map (karoubiSect F₁' h₁') ≫ (karoubiSect F₂' h₂' ≫ karoubiCorner F₂ he₂ h₂ w) ≫
    (L₂).map (karoubiGen F₁ he₁ h₁)

/-- **The left slide**: `twoStepDiagram (c w) = θ ≫ twoStepDiagramMixed w`. -/
theorem twoStepDiagram_smul_mixed (θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂') (w : Corner (mapEmbOp F₂ he₂ h₂)) :
    twoStepDiagram F₁ F₂ he₁ h₁ he₂ h₂
        (compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ • w) =
      (compCompletionMixed F₁ F₂ F₁' F₂' θ).app K₀ ≫
        twoStepDiagramMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ h₁' h₂' w := by
  have hc : (karoubiMatrixOpY X₂ (compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂'
      θ)).unop = (karoubiGen F₂ he₂ h₂ ≫ (L₂).map (karoubiGen F₁ he₁ h₁)) ≫
        (compCompletionMixed F₁ F₂ F₁' F₂' θ).app K₀ ≫ (L₂').map (karoubiSect F₁' h₁') ≫
          karoubiSect F₂' h₂' := by
    conv_lhs => rw [← compNatEmbMixed_mul_fixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ]
    rw [map_mul, unop_mul, End.mul_def, ← compGen_compSect F₁' F₂' he₁' h₁' he₂' h₂']
    simp only [Category.assoc,
      reassoc_of% (compNatEmbMixed_karoubiGen F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ)]
  unfold twoStepDiagram
  rw [karoubiCorner_smul, hc]
  simp only [Category.assoc]
  rw [compSect_compGen]
  simp only [twoStepDiagramMixed, Category.assoc]

/-- **The right slide**: `twoStepDiagram' (w φ₂(φ₁(1)) c'' ψ₂(ψ₁(1))) =
twoStepDiagramMixed w ≫ θ''`. -/
theorem twoStepDiagram_twoStepMixedRightElem (θ'' : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂')
    (w : Corner (mapEmbOp F₂ he₂ h₂)) :
    twoStepDiagram F₁' F₂' he₁' h₁' he₂' h₂'
        (Corner.twoStepMixedRightElem (mapEmbOp F₁' he₁' h₁') (mapEmbOp F₂' he₂' h₂')
          (compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ'') w
          (unitGen (mapEmbOp F₁ he₁ h₁))) =
      twoStepDiagramMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ h₁' h₂' w ≫
        (compCompletionMixed F₁ F₂ F₁' F₂' θ'').app K₀ := by
  have hz : ∀ z : Corner (mapEmbOp F₂' he₂' h₂'),
      karoubiCorner F₂' he₂' h₂' z = (karoubiMatrixOpY X₂ z.1).unop ≫ karoubiGen F₂' he₂' h₂' :=
    fun z => by
      rw [← karoubiCorner_smul]
      exact congrArg _ (Subtype.ext z.2.symm)
  have hw1 : (karoubiMatrixOpY X₂ w.1).unop ≫ karoubiGen F₂ he₂ h₂ =
      karoubiCorner F₂ he₂ h₂ w := by
    rw [← karoubiCorner_smul]
    exact congrArg _ (Subtype.ext w.2)
  have hgen1 : (karoubiMatrixOpY X₂ (mapEmbOp F₂ he₂ h₂ (mapEmbOp F₁ he₁ h₁ 1))).unop ≫
      karoubiGen F₂ he₂ h₂ ≫ (L₂).map (karoubiGen F₁ he₁ h₁) =
      karoubiGen F₂ he₂ h₂ ≫ (L₂).map (karoubiGen F₁ he₁ h₁) := by
    rw [← karoubiGen_comp F₁ F₂ he₁ h₁ he₂ h₂, ← mapEmbOp_comp F₁ F₂ he₁ h₁ he₂ h₂]
    exact karoubiMatrixOpY_gen _ _ _
  have hψ1 : (karoubiMatrixOpY X₂ (mapEmbOp F₂' he₂' h₂' (mapEmbOp F₁' he₁' h₁' 1))).unop ≫
      karoubiGen F₂' he₂' h₂' ≫ (L₂').map (karoubiGen F₁' he₁' h₁') =
      karoubiGen F₂' he₂' h₂' ≫ (L₂').map (karoubiGen F₁' he₁' h₁') := by
    rw [← karoubiGen_comp F₁' F₂' he₁' h₁' he₂' h₂', ← mapEmbOp_comp F₁' F₂' he₁' h₁' he₂' h₂']
    exact karoubiMatrixOpY_gen _ _ _
  unfold twoStepDiagram
  rw [hz, Corner.twoStepMixedRightElem_val]
  simp only [unitGen, map_mul, unop_mul, End.mul_def, Category.assoc]
  rw [hψ1, compNatEmbMixed_karoubiGen F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ'']
  simp only [Category.assoc]
  rw [reassoc_of% hgen1, reassoc_of% hw1]

/-- **The two-step traces of two composite matrix maps against a 2-morphism between them**
(Webster, arXiv:1309.3796v3, Theorem 4.31, with the action of the 2-morphisms by attachment at
the right): if the conjugate of the completed `θ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂'` along the composite
adjunctions `F' ⊣ E`, conjugated back along the composite adjunctions `E ⊣ F'`, is the completed
`θ''`, then `τ^φ₁₂(c w) = τ^ψ₁₂(w φ₂(φ₁(1)) c'' ψ₂(ψ₁(1)))` for the rectangular matrices `c`,
`c''` of `θ`, `θ''` and every `w ∈ A₂ φ₂(1)` with `ψ₂(ψ₁(1)) w = w`. -/
theorem resIndTrace₂_twisted (θ θ'' : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂')
    (hθ : conjugateEquiv (a₂r.comp a₁r) (b₂r.comp b₁r)
        (conjugateEquiv (b₁.comp b₂) (a₁.comp a₂) (compCompletionMixed F₁ F₂ F₁' F₂' θ)) =
      compCompletionMixed F₁ F₂ F₁' F₂' θ'')
    (w : Corner (mapEmbOp F₂ he₂ h₂))
    (hw : mapEmbOp F₂' he₂' h₂' (mapEmbOp F₁' he₁' h₁' 1) * w.1 = w.1) :
    resIndTrace₂ (M₁) (M₂) (compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ • w)
        (smul_fixed_twisted (compNatEmbMixed_fixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂'
          θ) w) =
      resIndTrace₂ (N₁) (N₂)
        (Corner.twoStepMixedRightElem (mapEmbOp F₁' he₁' h₁') (mapEmbOp F₂' he₂' h₂')
          (compNatEmbMixed F₁ F₂ F₁' F₂' he₁ h₁ he₂ h₂ he₁' h₁' he₂' h₂' θ'') w
          (unitGen (mapEmbOp F₁ he₁ h₁)))
        (twoStepMixedRightElem_fixed _ w hw) := by
  apply (karoubiMatrixOp X₀).injective
  apply MulOpposite.unop_injective
  rw [karoubiMatrixOp_resIndTrace₂ F₁ F₂ he₁ h₁ he₂ h₂ a₁ a₁r π₁ ι₁ hπ₁ a₂ a₂r π₂ ι₂ hπ₂,
    karoubiMatrixOp_resIndTrace₂ F₁' F₂' he₁' h₁' he₂' h₂' b₁ b₁r ρ₁ κ₁ hρ₁ b₂ b₂r ρ₂ κ₂ hρ₂,
    twoStepDiagram_smul_mixed, twoStepDiagram_twoStepMixedRightElem]
  exact unit_map_counit_twisted (a₁.comp a₂) (b₁.comp b₂) (a₂r.comp a₁r) (b₂r.comp b₁r) _ _ hθ
    K₀ _

end Two

end Categorification.KLR.Diagram.MatEnd
