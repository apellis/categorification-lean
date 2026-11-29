/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Diagrams.KLR.MatEndModuleSumInv
import Categorification.Diagrams.KLR.MatEndModuleAdjunctionNaturality
import Categorification.Diagrams.KLR.MatEndModuleUnit
import Categorification.Algebra.BalancedTensorGeneratorIso

/-!
# Brundan's leftward cup on modules over a matrix ring is the unit of `Res ⊣ Ind`

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.14) and (1.18),
for Webster's functors on all modules over the matrix rings of a categorical action
(arXiv:1309.3796v3, §4.6, Theorem 4.31). On the completed additive envelopes there are two
adjunctions `F' ⊣ E` and `E ⊣ F'`; the second gives `Res_φ ⊣ Ind_φ` on modules
(`MatEnd.resIndAdjunction`). The explicit inverses of (1.8) and (1.9) on modules
(`MatEnd.resIndSumInvTo`, `MatEnd.resIndSumInvFrom`) are the module maps of those on the
completed envelopes. Hence:

* `MatEnd.indResModuleEquiv_resIndAdjunction_unit`: the unit of `Res_φ ⊣ Ind_φ` is the module
  map of the unit of `E ⊣ F'`;
* `MatEnd.resIndSumInvTo_g'_eq_unit`: if an entry `𝟭 ⟶ E ⋙ F'` of the inverse of (1.8) on the
  completed envelopes is the unit of `E ⊣ F'`, then the corresponding entry on modules is the unit
  of `Res_φ ⊣ Ind_φ`;
* `MatEnd.resIndSumInvFrom_cup_eq_unit`: the same for Brundan's formula (1.18), a dotted unit of
  `F₂' ⊣ E₂` followed by minus the first entry of the inverse of (1.9).
-/


noncomputable section

namespace Categorification.TwoRep

open CategoryTheory

section TransferApply

universe u u' v v'

variable {R : Type u} [Ring R] {R' : Type u'} [Ring R'] {X Y Z : ModuleCat.{v} R}
  {X' Y' Z' : ModuleCat.{v'} R'} {n : ℕ}

theorem SumInvTo.transferAdd_g'_apply {f : X ⟶ Y} {g : ℕ → (X ⟶ Z)} {f₂ : X' ⟶ Y'}
    {g₂ : ℕ → (X' ⟶ Z')} (S : SumInvTo f₂ g₂ n) (eX : X ≃+ X') (eY : Y ≃+ Y') (eZ : Z ≃+ Z')
    (hf : ∀ x, eY (f x) = f₂ (eX x)) (hg : ∀ m x, eZ (g m x) = g₂ m (eX x)) {m : ℕ}
    (hm : m < n) (z : Z) :
    ((S.transferAdd eX eY eZ hf hg).g' m).hom z = eX.symm ((S.g' m).hom (eZ z)) := by
  change (if m < n then _ else 0) = _
  rw [ite_eq_left hm]

theorem SumInvFrom.transferAdd_f'_apply {f : Y ⟶ X} {g : ℕ → (Z ⟶ X)} {f₂ : Y' ⟶ X'}
    {g₂ : ℕ → (Z' ⟶ X')} (S : SumInvFrom f₂ g₂ n) (eX : X ≃+ X') (eY : Y ≃+ Y') (eZ : Z ≃+ Z')
    (hf : ∀ y, eX (f y) = f₂ (eY y)) (hg : ∀ m z, eX (g m z) = g₂ m (eZ z)) (x : X) :
    ((S.transferAdd eX eY eZ hf hg).f').hom x = eY.symm (S.f'.hom (eX x)) :=
  rfl

end TransferApply

end Categorification.TwoRep

namespace Categorification.HomTensor

open CategoryTheory

attribute [local instance] bimodule

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (O : 𝒞) {N : Type*} [AddCommGroup N]
  [Module (End O)ᵐᵒᵖ N] {G H : 𝒞 ⥤ 𝒞} [G.Additive] [H.Additive]

/-- Module maps of `u : 𝟭 ⟶ G` and `f : G ⟶ H` with `u ≫ (-f) = η`, applied to `𝟙 ⊗ z`. -/
theorem neg_natModuleMap_comp_tmul (u : 𝟭 𝒞 ⟶ G) (f : G ⟶ H) (η : 𝟭 𝒞 ⟶ H)
    (hη : u ≫ (-f) = η) (z : N) :
    -(natModuleMap ℤ O O N f (natModuleMap ℤ O O N u
        (BalancedTensor.tmul (show O ⟶ (𝟭 𝒞).obj O from 𝟙 O) z))) =
      BalancedTensor.tmul (k := ℤ) (B := (End O)ᵐᵒᵖ) (A := (End O)ᵐᵒᵖ)
        (show O ⟶ H.obj O from η.app O) z := by
  rw [natModuleMap_tmul, natModuleMap_tmul, neg_eq_iff_add_eq_zero, ← BalancedTensor.add_tmul]
  have e : ((𝟙 O ≫ u.app O) ≫ f.app O : O ⟶ H.obj O) + (show O ⟶ H.obj O from η.app O) = 0 := by
    rw [← hη, NatTrans.comp_app, NatTrans.app_neg, Preadditive.comp_neg, Category.id_comp,
      add_neg_cancel]
  exact (congrArg (fun a : O ⟶ H.obj O => (BalancedTensor.tmul (k := ℤ) (B := (End O)ᵐᵒᵖ)
    (A := (End O)ᵐᵒᵖ) a z : BalancedTensor ℤ (End O)ᵐᵒᵖ (End O)ᵐᵒᵖ (O ⟶ H.obj O) N)) e).trans
    (BalancedTensor.zero_tmul z)

end Categorification.HomTensor

namespace Categorification.KLR.Diagram

open CategoryTheory CategoryTheory.Idempotents Preadditive MulOpposite InductionAlong TwoRep

namespace MatEnd

universe v w

attribute [local instance] HomTensor.bimodule
attribute [local instance 2000] InductionAlong.instModuleInd InductionAlong.Res.instModule

section Unit

variable {C : Type*} [Category.{v} C] [Preadditive C] {D : Type*} [Category.{v} D]
  [Preadditive D] {ι κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : ι → C} {Y : κ → D} (F : C ⥤ D) [F.Additive] {e : ι → κ}
  (he : Function.Injective e) (h : ∀ i, F.obj (X i) = Y (e i))
  {E : Karoubi (Mat_ D) ⥤ Karoubi (Mat_ C)} [E.Additive] (adj : mapKaroubi F.mapMat_ ⊣ E)
  (adj' : E ⊣ mapKaroubi F.mapMat_)
  {J : Type*} [Fintype J]
  (π : J → (E.obj ((toKaroubi _).obj (familySum Y)) ⟶ (toKaroubi _).obj (familySum X)))
  (ι' : J → ((toKaroubi _).obj (familySum X) ⟶ E.obj ((toKaroubi _).obj (familySum Y))))
  (hπ : ∑ j, π j ≫ ι' j = 𝟙 _)

/-- `resIndHomEquiv` evaluated: `f ↦ (m ↦ ∑ⱼ (η'_{G_Y} ≫ F' πⱼ) ⊗ f (ιⱼ ⊗ m))`. -/
theorem resIndHomEquiv_apply (M : Type (max w v)) [AddCommGroup M] [Module (MatEnd Y)ᵐᵒᵖ M]
    (N : Type (max w v)) [AddCommGroup N] [Module (MatEnd X)ᵐᵒᵖ N]
    (f : Res (mapEmbOp F he h) M →ₗ[(MatEnd X)ᵐᵒᵖ] N) (m : M) :
    letI := HomTensor.transferModule (karoubiMatrixOpY Y) M
    letI := HomTensor.transferModule (karoubiMatrixOp X) N
    resIndHomEquiv F he h adj adj' π ι' hπ M N f m =
      (indModuleEquiv F he h N).symm (∑ j, BalancedTensor.tmul
        (adj'.unit.app ((toKaroubi _).obj (familySum Y)) ≫ (mapKaroubi F.mapMat_).map (π j))
        (f ((resModuleEquiv F he h adj M).symm (BalancedTensor.tmul (ι' j) m)))) :=
  rfl

theorem indResModuleEquiv_symm_tmul (M : Type (max w v)) [AddCommGroup M]
    [Module (MatEnd Y)ᵐᵒᵖ M]
    (a : (toKaroubi _).obj (familySum Y) ⟶
      (mapKaroubi F.mapMat_).obj ((toKaroubi _).obj (familySum X)))
    (b : (toKaroubi _).obj (familySum X) ⟶ E.obj ((toKaroubi _).obj (familySum Y))) (m : M) :
    letI := HomTensor.transferModule (karoubiMatrixOpY Y) M
    letI := HomTensor.transferModule (karoubiMatrixOp X) (Res (mapEmbOp F he h) M)
    indResModuleEquiv F he h adj M π ι' hπ ((indModuleEquiv F he h (Res (mapEmbOp F he h) M)).symm
        (BalancedTensor.tmul a ((resModuleEquiv F he h adj M).symm (BalancedTensor.tmul b m)))) =
      BalancedTensor.tmul (show (toKaroubi _).obj (familySum Y) ⟶
        (E ⋙ mapKaroubi F.mapMat_).obj ((toKaroubi _).obj (familySum Y)) from
          a ≫ (mapKaroubi F.mapMat_).map b) m := by
  let _ := HomTensor.transferModule (karoubiMatrixOpY Y) M
  let _ := HomTensor.transferModule (karoubiMatrixOp X) (Res (mapEmbOp F he h) M)
  change HomTensor.compModuleEquiv ℤ E (mapKaroubi F.mapMat_) _ _ _ π ι' hπ M
      (BalancedTensor.congrRight (k := ℤ) (B := (End ((toKaroubi _).obj (familySum Y)))ᵐᵒᵖ)
        (M := (toKaroubi _).obj (familySum Y) ⟶
          (mapKaroubi F.mapMat_).obj ((toKaroubi _).obj (familySum X)))
        (resModuleLinearEquiv F he h adj M)
        (indModuleEquiv F he h _ ((indModuleEquiv F he h (Res (mapEmbOp F he h) M)).symm
          (BalancedTensor.tmul a ((resModuleEquiv F he h adj M).symm
            (BalancedTensor.tmul b m)))))) = _
  rw [LinearEquiv.apply_symm_apply, BalancedTensor.congrRight_tmul]
  change HomTensor.compModuleEquiv ℤ E (mapKaroubi F.mapMat_) _ _ _ π ι' hπ M
      (BalancedTensor.tmul a ((resModuleEquiv F he h adj M) ((resModuleEquiv F he h adj M).symm
        (BalancedTensor.tmul b m)))) = _
  rw [LinearEquiv.apply_symm_apply, HomTensor.compModuleEquiv_tmul]

/-- **The unit of `Res_φ ⊣ Ind_φ` is the module map of the unit of `E ⊣ F'`**: under
`indResModuleEquiv`, it sends `m` to `η'_{G_Y} ⊗ m`. -/
theorem indResModuleEquiv_resIndAdjunction_unit (M : ModuleCat.{max w v} (MatEnd Y)ᵐᵒᵖ)
    (m : M) :
    letI := HomTensor.transferModule (karoubiMatrixOpY Y) M
    indResModuleEquiv F he h adj M π ι' hπ
        (((resIndAdjunction F he h adj adj' π ι' hπ).unit.app M).hom m) =
      BalancedTensor.tmul (show (toKaroubi _).obj (familySum Y) ⟶
        (E ⋙ mapKaroubi F.mapMat_).obj ((toKaroubi _).obj (familySum Y)) from
          adj'.unit.app ((toKaroubi _).obj (familySum Y))) m := by
  let _ := HomTensor.transferModule (karoubiMatrixOpY Y) M
  let _ := HomTensor.transferModule (karoubiMatrixOp X) (Res (mapEmbOp F he h) M)
  have hu : ((resIndAdjunction F he h adj adj' π ι' hπ).unit.app M).hom m =
      resIndHomEquiv F he h adj adj' π ι' hπ M (Res (mapEmbOp F he h) M) LinearMap.id m := rfl
  rw [hu, resIndHomEquiv_apply]
  erw [map_sum (indModuleEquiv F he h (Res (mapEmbOp F he h) M)).symm, map_sum]
  simp only [LinearMap.id_apply]
  erw [Finset.sum_congr rfl fun j _ => indResModuleEquiv_symm_tmul F he h adj π ι' hπ M _ _ m]
  erw [← BalancedTensor.finset_sum_tmul]
  congr 1
  simp only [Category.assoc, ← Functor.map_comp, ← Preadditive.comp_sum, ← Functor.map_sum, hπ]
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end Unit

section SumInv

variable {C₀ : Type*} [Category.{v} C₀] [Preadditive C₀] {C₁ : Type*} [Category.{v} C₁]
  [Preadditive C₁] {C₂ : Type*} [Category.{v} C₂] [Preadditive C₂]
  {ι₀ ι₁ ι₂ : Type w} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] {X₀ : ι₀ → C₀} {X₁ : ι₁ → C₁} {X₂ : ι₂ → C₂}
  (F₁ : C₀ ⥤ C₁) [F₁.Additive] (F₂ : C₁ ⥤ C₂) [F₂.Additive] {e₁ : ι₀ → ι₁} {e₂ : ι₁ → ι₂}
  (he₁ : Function.Injective e₁) (h₁ : ∀ i, F₁.obj (X₀ i) = X₁ (e₁ i))
  (he₂ : Function.Injective e₂) (h₂ : ∀ j, F₂.obj (X₁ j) = X₂ (e₂ j))
  {E₂ : Karoubi (Mat_ C₂) ⥤ Karoubi (Mat_ C₁)} (adj₂ : mapKaroubi F₂.mapMat_ ⊣ E₂)
  [E₂.Additive]
  {c : (MatEnd X₂)ᵐᵒᵖ}
  (hc : ∀ a, c * mapEmbOp F₂ he₂ h₂ (mapEmbOp F₁ he₁ h₁ a) =
    mapEmbOp F₂ he₂ h₂ (mapEmbOp F₁ he₁ h₁ a) * c)
  {E₁ : Karoubi (Mat_ C₁) ⥤ Karoubi (Mat_ C₀)} (adj₁ : mapKaroubi F₁.mapMat_ ⊣ E₁)
  [E₁.Additive] (adj₁' : E₁ ⊣ mapKaroubi F₁.mapMat_)
  (σK : E₁ ⋙ mapKaroubi F₁.mapMat_ ⟶ mapKaroubi F₂.mapMat_ ⋙ E₂)
  (hσ : adj₂.homEquiv _ _ (karoubiSect F₂ h₂) ≫ E₂.map (karoubiCorner F₂ he₂ h₂
      (sigmaElt (mapEmbOp F₁ he₁ h₁) (mapEmbOp F₂ he₂ h₂) c (unitGen (mapEmbOp F₁ he₁ h₁)))) =
    (karoubiGen F₁ he₁ h₁ ≫ (mapKaroubi F₁.mapMat_).map (adj₁.homEquiv _ _ (karoubiSect F₁ h₁))) ≫
      σK.app ((toKaroubi _).obj (familySum X₁)))
  {d : (MatEnd X₁)ᵐᵒᵖ} (hd : Intertwines (mapEmbOp F₁ he₁ h₁) (mapEmbOp F₁ he₁ h₁) d)
  {α : mapKaroubi F₁.mapMat_ ⟶ mapKaroubi F₁.mapMat_}
  (hα : karoubiCorner F₁ he₁ h₁ (cornerMul hd (unitGen (mapEmbOp F₁ he₁ h₁))) =
    karoubiGen F₁ he₁ h₁ ≫ α.app ((toKaroubi _).obj (familySum X₀)))
  (M : ModuleCat.{max w v} (MatEnd X₁)ᵐᵒᵖ) {J : Type*} [Fintype J]
  (π : J → (E₁.obj ((toKaroubi _).obj (familySum X₁)) ⟶ (toKaroubi _).obj (familySum X₀)))
  (ι' : J → ((toKaroubi _).obj (familySum X₀) ⟶ E₁.obj ((toKaroubi _).obj (familySum X₁))))
  (hπ : ∑ j, π j ≫ ι' j = 𝟙 _) {n : ℕ}

/-- **An entry of the inverse of (1.8) that is the unit of `E ⊣ F'` gives the unit of
`Res ⊣ Ind`** on modules (Brundan, arXiv:1501.00350v1, (1.14)). -/
theorem resIndSumInvTo_g'_eq_unit
    (S : SumInvTo σK (fun m => Functor.whiskerLeft E₁
      ((show End (mapKaroubi F₁.mapMat_) from α) ^ m) ≫ adj₁.counit) n)
    {m : ℕ} (hm : m < n) (hS : S.g' m = adj₁'.unit) :
    (resIndSumInvTo F₁ F₂ he₁ h₁ he₂ h₂ adj₂ hc adj₁ σK hσ hd hα M π ι' hπ S).g' m =
      (resIndAdjunction F₁ he₁ h₁ adj₁ adj₁' π ι' hπ).unit.app M := by
  let _ := HomTensor.transferModule (karoubiMatrixOpY X₁) M
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  refine (indResModuleEquiv F₁ he₁ h₁ adj₁ M π ι' hπ).injective ?_
  refine Eq.trans ?_ (indResModuleEquiv_resIndAdjunction_unit F₁ he₁ h₁ adj₁ adj₁' π ι' hπ M z).symm
  rw [resIndSumInvTo]
  erw [SumInvTo.transferAdd_g'_apply _ _ _ _ _ _ hm]
  erw [LinearEquiv.apply_symm_apply]
  change HomTensor.natModuleMap ℤ _ _ M (S.g' m) (BalancedTensor.tmul (𝟙 _) z) = _
  rw [hS, HomTensor.natModuleMap_tmul]
  congr 1
  exact Category.id_comp _

/-- **Brundan's formula (1.18) on modules gives the unit of `Res ⊣ Ind`**: if a dotted unit of
`F₂' ⊣ E₂` followed by minus the first entry of the inverse of (1.9) is the unit of `E ⊣ F'` on
the completed envelopes, then the same holds on modules (Brundan, arXiv:1501.00350v1, (1.18)). -/
theorem resIndSumInvFrom_cup_eq_unit
    {d₂ : (MatEnd X₂)ᵐᵒᵖ} (hd₂ : Intertwines (mapEmbOp F₂ he₂ h₂) (mapEmbOp F₂ he₂ h₂) d₂)
    {α₂ : mapKaroubi F₂.mapMat_ ⟶ mapKaroubi F₂.mapMat_}
    (hα₂ : karoubiCorner F₂ he₂ h₂ (cornerMul hd₂ (unitGen (mapEmbOp F₂ he₂ h₂))) =
      karoubiGen F₂ he₂ h₂ ≫ α₂.app ((toKaroubi _).obj (familySum X₁)))
    (S : SumInvFrom σK (fun m => adj₂.unit ≫ Functor.whiskerRight
      ((show End (mapKaroubi F₂.mapMat_) from α₂) ^ m) E₂) n) (m : ℕ)
    (hS : (adj₂.unit ≫ Functor.whiskerRight
      ((show End (mapKaroubi F₂.mapMat_) from α₂) ^ m) E₂) ≫ (-S.f') = adj₁'.unit) :
    ModuleCat.ofHom (Res.map (natMap hd₂ ^ m : Module.End _ _) ∘ₗ
        unitMap (φ := mapEmbOp F₂ he₂ h₂) M) ≫ (
      -(resIndSumInvFrom F₁ F₂ he₁ h₁ he₂ h₂ adj₂ hc adj₁ σK hσ M π ι' hπ hd₂ hα₂ S).f') =
      (resIndAdjunction F₁ he₁ h₁ adj₁ adj₁' π ι' hπ).unit.app M := by
  let _ := HomTensor.transferModule (karoubiMatrixOp X₁) M
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  refine (indResModuleEquiv F₁ he₁ h₁ adj₁ M π ι' hπ).injective ?_
  refine Eq.trans ?_ (indResModuleEquiv_resIndAdjunction_unit F₁ he₁ h₁ adj₁ adj₁' π ι' hπ M z).symm
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
    map_neg, resIndSumInvFrom]
  erw [SumInvFrom.transferAdd_f'_apply, LinearEquiv.apply_symm_apply]
  change -(HomTensor.natModuleMap ℤ _ _ M S.f' (resIndModuleEquiv F₂ he₂ h₂ M adj₂
    (Res.map (natMap hd₂ ^ m : Module.End _ _) (unitMap (φ := mapEmbOp F₂ he₂ h₂) M z)))) = _
  rw [resIndModuleEquiv_dottedCup F₂ he₂ h₂ hd₂ hα₂ adj₂ M m z]
  exact HomTensor.neg_natModuleMap_comp_tmul _ _ _ _ hS z

/-- `MatEnd.resIndSumInvFrom_cup_eq_unit` on elements. -/
theorem resIndSumInvFrom_cup_eq_unit_apply
    {d₂ : (MatEnd X₂)ᵐᵒᵖ} (hd₂ : Intertwines (mapEmbOp F₂ he₂ h₂) (mapEmbOp F₂ he₂ h₂) d₂)
    {α₂ : mapKaroubi F₂.mapMat_ ⟶ mapKaroubi F₂.mapMat_}
    (hα₂ : karoubiCorner F₂ he₂ h₂ (cornerMul hd₂ (unitGen (mapEmbOp F₂ he₂ h₂))) =
      karoubiGen F₂ he₂ h₂ ≫ α₂.app ((toKaroubi _).obj (familySum X₁)))
    (S : SumInvFrom σK (fun m => adj₂.unit ≫ Functor.whiskerRight
      ((show End (mapKaroubi F₂.mapMat_) from α₂) ^ m) E₂) n) (m : ℕ)
    (hS : (adj₂.unit ≫ Functor.whiskerRight
      ((show End (mapKaroubi F₂.mapMat_) from α₂) ^ m) E₂) ≫ (-S.f') = adj₁'.unit) (z : M) :
    (-(resIndSumInvFrom F₁ F₂ he₁ h₁ he₂ h₂ adj₂ hc adj₁ σK hσ M π ι' hπ hd₂ hα₂ S).f').hom
        (Res.map (natMap hd₂ ^ m : Module.End _ _) (unitMap (φ := mapEmbOp F₂ he₂ h₂) M z)) =
      ((resIndAdjunction F₁ he₁ h₁ adj₁ adj₁' π ι' hπ).unit.app M).hom z :=
  congrArg (fun φ => ModuleCat.Hom.hom φ z)
    (resIndSumInvFrom_cup_eq_unit F₁ F₂ he₁ h₁ he₂ h₂ adj₂ hc adj₁ adj₁' σK hσ M π ι' hπ hd₂ hα₂
      S m hS)

end SumInv

end MatEnd

end Categorification.KLR.Diagram
