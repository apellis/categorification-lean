/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapCoevaluationTransData

/-!
# The homological shift as generator data of a strong transformation

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Definition 7.18 and the proof of Proposition 7.22, step (b): the quantum trace `𝕋` is
`RHom(K, -)` followed by a homological shift, so the S-move `σ = 𝕋₂ ∘ 𝕂₁` carries a shift. On
Webster's derived action for `λ` (`Stendhal.blackRouqFamily`), the shift `[n]` of every block
`D(T^λ_β)` of every weight space commutes with the generators `E_i` (derived induction) and
`F_i` (derived restriction), compatibly with the dots, the crossings and the counits of
`E_i ⊣ F_i`, since these are derived functors and derived natural transformations of exact
functors (`Functor.mapDerivedCategory` and `NatTrans.mapDerivedCategory` commute with the shift,
`NatTrans.CommShift`). This gives generator data `Stendhal.blackShiftTransData n` of a strong
transformation from the derived action to itself, with its compatibility
`Stendhal.blackShiftTransData_compat`: the fields `dot`, `cross` and `counit` come from the
commutation of the derived blocks with the shift; the other five fields follow from the generic
lemmas `RouqFamily.RouqTransData.unit_of_counit`, `RouqFamily.RouqTransData.dotDn_of_dot`,
`RouqFamily.RouqTransData.counitL_of_compat`, `RouqFamily.RouqTransData.unitL_of_counitL` and
`RouqFamily.RouqTransData.crossDn_of_cross`.

## Main definitions and results

* `Stendhal.derivedShiftOfEq`: the shift `[n] : D(T^λ_β) ⥤ D(T^λ_γ)` along `β = γ`.
* `Stendhal.derivedShiftFIsoOfEq`, `Stendhal.derivedShiftEIsoOfEq`: the commutation of the
  shift with derived induction and restriction (`Functor.commShiftIso`).
* `Stendhal.blackShiftApp`, `Stendhal.blackShiftIsoE`, `Stendhal.blackShiftIsoF`,
  `Stendhal.blackShiftTransData`, `Stendhal.blackShiftTransData_compat`.

The hypotheses are exactly those of `Stendhal.blackRouqFamily`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Limits KLR TwoRep QuantumGroup CyclotomicAction
open CategoryTheory.Bicategory

open scoped Classical

universe w u u₁

variable {I : Type u} {k : Type u} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I}
  (hQ : IsRouquierQ C Q)
  [∀ β : Multiset I,
    HasDerivedCategory.{w} (ModuleCat.{u} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]

set_option hygiene false in
local notation "D" β:max => DerivedCategory (ModuleCat.{u} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)

/-! ### Commutation of the derived blocks with the shift -/

instance derivedFOfEq_commShift (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β) :
    (derivedFOfEq Λ hQ i h).CommShift ℤ := by
  unfold derivedFOfEq; infer_instance

instance derivedEOfEq_commShift (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β) :
    (derivedEOfEq Q Λ i h).CommShift ℤ := by
  unfold derivedEOfEq; infer_instance

instance derivedIndDotOfEq_commShift (i : I) {μ β : Multiset I}
    (h : ({i} : Multiset I) + μ = β) : NatTrans.CommShift (derivedIndDotOfEq Λ hQ i h) ℤ := by
  unfold derivedIndDotOfEq derivedFOfEq; infer_instance

instance derivedIndCrossOfEq_commShift (hsym : KLRSymm Q) (i j : I)
    {μ β₁ β₂ δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β₁) (h₂ : ({i} : Multiset I) + β₁ = δ)
    (h₃ : ({i} : Multiset I) + μ = β₂) (h₄ : ({j} : Multiset I) + β₂ = δ) :
    NatTrans.CommShift (derivedIndCrossOfEq Λ hQ hsym i j h₁ h₂ h₃ h₄) ℤ := by
  unfold derivedIndCrossOfEq NatTrans.derivedComp derivedFOfEq; infer_instance

instance derivedAdjOfEq_counit_commShift (i : I) {μ β : Multiset I}
    (h : ({i} : Multiset I) + μ = β) :
    NatTrans.CommShift (derivedAdjOfEq Λ hQ i h).counit ℤ := by
  have := blackFOfEq_preservesFiniteLimits Λ hQ i h
  have := blackFOfEq_preservesFiniteColimits Λ hQ i h
  unfold derivedAdjOfEq derivedFOfEq derivedEOfEq
  rw [Adjunction.mapDerivedCategory_counit_eq]
  infer_instance

/-! ### The shift along content equalities -/

variable (Q) in
/-- **The shift `[n] : D(T^λ_β) ⥤ D(T^λ_γ)`** along a content equality `β = γ`. -/
def derivedShiftOfEq (n : ℤ) {β γ : Multiset I} (h : β = γ) : (D β) ⥤ (D γ) := by
  subst h
  exact shiftFunctor _ n

instance derivedShiftOfEq_additive (n : ℤ) {β γ : Multiset I} (h : β = γ) :
    (derivedShiftOfEq Q Λ n h).Additive := by
  subst h
  exact (inferInstance : (shiftFunctor (D β) n).Additive)

instance derivedShiftOfEq_linear (n : ℤ) {β γ : Multiset I} (h : β = γ) :
    (derivedShiftOfEq Q Λ n h).Linear k := by
  subst h
  exact (inferInstance : (shiftFunctor (D β) n).Linear k)

/-- **`[n] ⋙ 𝔉_i ≅ 𝔉_i ⋙ [n]`** along content equalities (`Functor.commShiftIso` of the
derived induction). -/
def derivedShiftFIsoOfEq (n : ℤ) (i : I) {ν β γ δ : Multiset I}
    (h : ({i} : Multiset I) + ν = β) (hν : ν = γ) (hβ : β = δ)
    (hp : ({i} : Multiset I) + γ = δ) :
    derivedShiftOfEq Q Λ n hν ⋙ derivedFOfEq Λ hQ i hp ≅
      derivedFOfEq Λ hQ i h ⋙ derivedShiftOfEq Q Λ n hβ := by
  subst hν hβ
  exact (derivedFOfEq Λ hQ i h).commShiftIso n

/-- **`[n] ⋙ 𝔈_i ≅ 𝔈_i ⋙ [n]`** along content equalities (`Functor.commShiftIso` of the
derived restriction). -/
def derivedShiftEIsoOfEq (n : ℤ) (i : I) {ν β γ δ : Multiset I}
    (h : ({i} : Multiset I) + ν = β) (hν : ν = γ) (hβ : β = δ)
    (hp : ({i} : Multiset I) + γ = δ) :
    derivedShiftOfEq Q Λ n hβ ⋙ derivedEOfEq Q Λ i hp ≅
      derivedEOfEq Q Λ i h ⋙ derivedShiftOfEq Q Λ n hν := by
  subst hν hβ
  exact (derivedEOfEq Q Λ i h).commShiftIso n

/-- **The shift carries the dot to the dot** along content equalities. -/
theorem derivedShiftFIsoOfEq_dot (n : ℤ) (i : I) {ν β γ δ : Multiset I}
    (h : ({i} : Multiset I) + ν = β) (hν : ν = γ) (hβ : β = δ)
    (hp : ({i} : Multiset I) + γ = δ) :
    Functor.whiskerRight (derivedIndDotOfEq Λ hQ i h) (derivedShiftOfEq Q Λ n hβ) ≫
        (derivedShiftFIsoOfEq Λ hQ n i h hν hβ hp).inv =
      (derivedShiftFIsoOfEq Λ hQ n i h hν hβ hp).inv ≫
        Functor.whiskerLeft (derivedShiftOfEq Q Λ n hν) (derivedIndDotOfEq Λ hQ i hp) := by
  subst hν hβ
  obtain rfl : h = hp := rfl
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact NatTrans.shift_comm (derivedIndDotOfEq Λ hQ i h) n

/-- **The shift is compatible with the counits of `𝔉_i ⊣ 𝔈_i`** along content equalities. -/
theorem derivedShiftFIsoOfEq_counit (n : ℤ) (i : I) {ν β γ δ : Multiset I}
    (h : ({i} : Multiset I) + ν = β) (hν : ν = γ) (hβ : β = δ)
    (hp : ({i} : Multiset I) + γ = δ) (X : D β) :
    (derivedShiftOfEq Q Λ n hβ).map ((derivedAdjOfEq Λ hQ i h).counit.app X) =
      (derivedShiftFIsoOfEq Λ hQ n i h hν hβ hp).inv.app ((derivedEOfEq Q Λ i h).obj X) ≫
        (derivedFOfEq Λ hQ i hp).map ((derivedShiftEIsoOfEq Λ n i h hν hβ hp).inv.app X) ≫
        (derivedAdjOfEq Λ hQ i hp).counit.app ((derivedShiftOfEq Q Λ n hβ).obj X) := by
  subst hν hβ
  obtain rfl : h = hp := rfl
  have H := NatTrans.shift_app_comm (derivedAdjOfEq Λ hQ i h).counit n X
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app] at H
  erw [Category.comp_id] at H
  change (shiftFunctor (D β) n).map _ = ((derivedFOfEq Λ hQ i h).commShiftIso n).inv.app _ ≫
    (derivedFOfEq Λ hQ i h).map (((derivedEOfEq Q Λ i h).commShiftIso n).inv.app X) ≫
      (derivedAdjOfEq Λ hQ i h).counit.app ((shiftFunctor (D β) n).obj X)
  rw [← H, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]

/-- **The shift carries the crossings to the crossings** along content equalities, in the
blockwise form of `TwoRep.blockCross_paste`. -/
theorem derivedShiftFIsoOfEq_cross (hsym : KLRSymm Q) (n : ℤ) (i i' : I)
    {μ β₁ β₂ δ μ' β₁' β₂' δ' : Multiset I}
    (h₁ : ({i'} : Multiset I) + μ = β₁) (h₂ : ({i} : Multiset I) + β₁ = δ)
    (h₃ : ({i} : Multiset I) + μ = β₂) (h₄ : ({i'} : Multiset I) + β₂ = δ)
    (hμ : μ = μ') (hβ₁ : β₁ = β₁') (hβ₂ : β₂ = β₂') (hδ : δ = δ')
    (hp₁ : ({i'} : Multiset I) + μ' = β₁') (hp₂ : ({i} : Multiset I) + β₁' = δ')
    (hp₃ : ({i} : Multiset I) + μ' = β₂') (hp₄ : ({i'} : Multiset I) + β₂' = δ') (N : D μ) :
    (derivedShiftOfEq Q Λ n hδ).map
        ((derivedIndCrossOfEq Λ hQ hsym i i' h₁ h₂ h₃ h₄).app N) ≫
      (derivedShiftFIsoOfEq Λ hQ n i' h₄ hβ₂ hδ hp₄).inv.app
        ((derivedFOfEq Λ hQ i h₃).obj N) ≫
      (derivedFOfEq Λ hQ i' hp₄).map
        ((derivedShiftFIsoOfEq Λ hQ n i h₃ hμ hβ₂ hp₃).inv.app N) =
    (derivedShiftFIsoOfEq Λ hQ n i h₂ hβ₁ hδ hp₂).inv.app
        ((derivedFOfEq Λ hQ i' h₁).obj N) ≫
      (derivedFOfEq Λ hQ i hp₂).map
        ((derivedShiftFIsoOfEq Λ hQ n i' h₁ hμ hβ₁ hp₁).inv.app N) ≫
      (derivedIndCrossOfEq Λ hQ hsym i i' hp₁ hp₂ hp₃ hp₄).app
        ((derivedShiftOfEq Q Λ n hμ).obj N) := by
  subst hμ hβ₁ hβ₂ hδ
  obtain rfl : h₁ = hp₁ := rfl
  obtain rfl : h₂ = hp₂ := rfl
  obtain rfl : h₃ = hp₃ := rfl
  obtain rfl : h₄ = hp₄ := rfl
  have H := NatTrans.shift_app_comm (derivedIndCrossOfEq Λ hQ hsym i i' h₁ h₂ h₃ h₄) n N
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at H
  change (shiftFunctor (D δ) n).map _ ≫
      ((derivedFOfEq Λ hQ i' h₄).commShiftIso n).inv.app _ ≫
      (derivedFOfEq Λ hQ i' h₄).map (((derivedFOfEq Λ hQ i h₃).commShiftIso n).inv.app N) =
    ((derivedFOfEq Λ hQ i h₂).commShiftIso n).inv.app _ ≫
      (derivedFOfEq Λ hQ i h₂).map (((derivedFOfEq Λ hQ i' h₁).commShiftIso n).inv.app N) ≫
      (derivedIndCrossOfEq Λ hQ hsym i i' h₁ h₂ h₃ h₄).app ((shiftFunctor (D μ) n).obj N)
  rw [← cancel_epi ((derivedFOfEq Λ hQ i h₂).map
      (((derivedFOfEq Λ hQ i' h₁).commShiftIso n).hom.app N) ≫
    ((derivedFOfEq Λ hQ i h₂).commShiftIso n).hom.app _)]
  simp only [Category.assoc]
  rw [reassoc_of% H]
  simp only [← Functor.map_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-! ### The shift on weight spaces -/

section WeightSpaces

open CupCap Categorification.Diagrams.BicatInterp

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] (RD : UDot.WeightDatum C X Y)
  (Λ₀ : X)

instance blackShift_fibre_subsingleton {x : X} (d : WeightBlocks RD Λ₀ x) :
    Subsingleton {a : WeightBlocks RD Λ₀ x // (fun a => a) a = d} :=
  ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

variable (Q) in
/-- The blocks of the shift on the weight space at `x`: `[n]` on each block. -/
abbrev blackShiftBlock (n : ℤ) (x : X) (β γ : WeightBlocks RD Λ₀ x) (h : (fun a => a) β = γ) :
    (D β.1) ⥤ (D γ.1) :=
  derivedShiftOfEq Q Λ n (congrArg Subtype.val h)

variable (Q) in
/-- **The shift `[n]` on the weight space at `x`** of Webster's derived action for `λ`: the
shift on each block `D(T^λ_β)`. -/
def blackShiftApp (n : ℤ) (x : X) :
    blackWeightSpace Q Λ RD Λ₀ x ⟶ blackWeightSpace Q Λ RD Λ₀ x :=
  LinearCat.LinFun.of (TwoRep.blockSum (fun a => a) (blackShiftBlock Q Λ RD Λ₀ n x))

theorem blackShiftApp_obj (n : ℤ) (x : X) :
    (blackShiftApp Q Λ RD Λ₀ n x).obj =
      TwoRep.blockSum (fun a => a) (blackShiftBlock Q Λ RD Λ₀ n x) := rfl

/-- **`E_i [n] ≅ [n] E_i` on weight spaces**: both composites are block sums along
`β ↦ {i} + β`, compared blockwise by `derivedShiftFIsoOfEq`. Here `E_i` is the Rouquier
generator `blackRouqE` (derived induction). -/
def blackShiftIsoE (n : ℤ) (i : I) {x y : X} (h : x + RD.iX i = y) :
    blackRouqE Λ hQ RD Λ₀ i h ≫ blackShiftApp Q Λ RD Λ₀ n y ≅
      blackShiftApp Q Λ RD Λ₀ n x ≫ blackRouqE Λ hQ RD Λ₀ i h :=
  ObjectProperty.isoMk _
    (blockSumCompCongrIso (blockSucc RD Λ₀ i h) (fun a => a) (fun a => a) (blockSucc RD Λ₀ i h)
      (fun _ => rfl) (derivedFBlock Λ hQ RD Λ₀ i h) (blackShiftBlock Q Λ RD Λ₀ n y)
      (blackShiftBlock Q Λ RD Λ₀ n x) (derivedFBlock Λ hQ RD Λ₀ i h)
      (fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i rfl rfl (congrArg Subtype.val hd) _).symm))

/-- The functor-level form of `blackShiftIsoE_dot`. -/
theorem blackShiftIsoE_hom_dot (n : ℤ) (i : I) {x y : X} (h : x + RD.iX i = y) :
    Functor.whiskerRight (blockSumMap (blockSucc RD Λ₀ i h)
        fun _ _ hβ => derivedIndDotOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hβ))
        (TwoRep.blockSum (fun a => a) (blackShiftBlock Q Λ RD Λ₀ n y)) ≫
        (blackShiftIsoE Λ hQ RD Λ₀ n i h).hom.hom =
      (blackShiftIsoE Λ hQ RD Λ₀ n i h).hom.hom ≫
        Functor.whiskerLeft (TwoRep.blockSum (fun a => a) (blackShiftBlock Q Λ RD Λ₀ n x))
          (blockSumMap (blockSucc RD Λ₀ i h) fun _ _ hβ =>
            derivedIndDotOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hβ)) :=
  blockSumCompCongrIso_whisker (s₁ := blockSucc RD Λ₀ i h) (s₂ := fun a => a)
    (s₁' := fun a => a) (s₂' := blockSucc RD Λ₀ i h) (hfg := fun _ => rfl)
    (L₁ := derivedFBlock Λ hQ RD Λ₀ i h) (L₂ := blackShiftBlock Q Λ RD Λ₀ n y)
    (L₁' := blackShiftBlock Q Λ RD Λ₀ n x) (L₂' := derivedFBlock Λ hQ RD Λ₀ i h)
    (e := fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i rfl rfl (congrArg Subtype.val hd) _).symm)
    (fun _ _ hβ => derivedIndDotOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hβ))
    (fun _ _ hβ => derivedIndDotOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hβ))
    (fun _ _ hd => derivedShiftFIsoOfEq_dot Λ hQ n i rfl rfl (congrArg Subtype.val hd) _)

/-- **`blackShiftIsoE` carries the dot to the dot**: the field `dot` of
`RouqFamily.RouqTransData.Compat` for `blackShiftTransData`. -/
theorem blackShiftIsoE_dot (n : ℤ) (i : I) {x y : X} (h : x + RD.iX i = y) :
    blackRouqDot Λ hQ RD Λ₀ i h ▷ blackShiftApp Q Λ RD Λ₀ n y ≫
        (blackShiftIsoE Λ hQ RD Λ₀ n i h).hom =
      (blackShiftIsoE Λ hQ RD Λ₀ n i h).hom ≫
        blackShiftApp Q Λ RD Λ₀ n x ◁ blackRouqDot Λ hQ RD Λ₀ i h :=
  ObjectProperty.hom_ext _ (blackShiftIsoE_hom_dot Λ hQ RD Λ₀ n i h)

/-- The blockwise isomorphism of `blackShiftIsoE` at an intermediate block given by an equality
is `derivedShiftFIsoOfEq`. -/
theorem compBlockIsoOfEq_blackShiftIsoE (n : ℤ) (i : I) {x y : X} (h : x + RD.iX i = y)
    (β : WeightBlocks RD Λ₀ x) (δ δ' : WeightBlocks RD Λ₀ y)
    (hβ : blockSucc RD Λ₀ i h β = δ) (h₅ : (fun a => a) δ = δ') :
    compBlockIsoOfEq (blockSucc RD Λ₀ i h) (fun a => a) (fun a => a) (blockSucc RD Λ₀ i h)
        (fun _ => rfl) (derivedFBlock Λ hQ RD Λ₀ i h)
        (blackShiftBlock Q Λ RD Λ₀ n x) (blackShiftBlock Q Λ RD Λ₀ n y)
        (derivedFBlock Λ hQ RD Λ₀ i h)
        (fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i rfl rfl
          (congrArg Subtype.val hd) _).symm) β δ δ' hβ h₅ =
      (derivedShiftFIsoOfEq Λ hQ n i (blockSucc_eq RD Λ₀ i hβ) rfl
        (congrArg Subtype.val h₅) _).symm := by
  subst hβ
  rfl

/-- **`blackShiftIsoE` carries the crossings to the crossings**: the field `cross` of
`RouqFamily.RouqTransData.Compat` for `blackShiftTransData`, assembled by
`TwoRep.blockCross_paste` from `derivedShiftFIsoOfEq_cross`. -/
theorem blackShiftIsoE_cross (hsym : KLRSymm Q) (n : ℤ) (i i' : I) {a b c d : X}
    (h₁ : a + RD.iX i' = b) (h₂ : b + RD.iX i = d) (h₃ : a + RD.iX i = c)
    (h₄ : c + RD.iX i' = d) :
    blackRouqCross Λ hQ RD Λ₀ hsym i i' h₁ h₂ h₃ h₄ ▷ blackShiftApp Q Λ RD Λ₀ n d ≫
        (pasteIso (blackShiftIsoE Λ hQ RD Λ₀ n i h₃)
          (blackShiftIsoE Λ hQ RD Λ₀ n i' h₄)).hom =
      (pasteIso (blackShiftIsoE Λ hQ RD Λ₀ n i' h₁)
          (blackShiftIsoE Λ hQ RD Λ₀ n i h₂)).hom ≫
        blackShiftApp Q Λ RD Λ₀ n a ◁ blackRouqCross Λ hQ RD Λ₀ hsym i i' h₁ h₂ h₃ h₄ := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun N => ?_)
  have H := blockCross_paste (s₁ := blockSucc RD Λ₀ i' h₁) (s₂ := blockSucc RD Λ₀ i h₂)
    (qa := fun a => a) (qb := fun a => a) (qd := fun a => a) (t₁ := blockSucc RD Λ₀ i' h₁)
    (t₂ := blockSucc RD Λ₀ i h₂) (hfg₁ := fun _ => rfl) (hfg₂ := fun _ => rfl)
    (L₁ := derivedFBlock Λ hQ RD Λ₀ i' h₁) (L₂ := derivedFBlock Λ hQ RD Λ₀ i h₂)
    (Ka := blackShiftBlock Q Λ RD Λ₀ n a) (Kb := blackShiftBlock Q Λ RD Λ₀ n b)
    (Kd := blackShiftBlock Q Λ RD Λ₀ n d)
    (L₁' := derivedFBlock Λ hQ RD Λ₀ i' h₁) (L₂' := derivedFBlock Λ hQ RD Λ₀ i h₂)
    (e₁ := fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i' rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (e₂ := fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (s₃ := blockSucc RD Λ₀ i h₃) (s₄ := blockSucc RD Λ₀ i' h₄) (qc := fun a => a)
    (t₃ := blockSucc RD Λ₀ i h₃) (t₄ := blockSucc RD Λ₀ i' h₄)
    (hfg₃ := fun _ => rfl) (hfg₄ := fun _ => rfl)
    (L₃ := derivedFBlock Λ hQ RD Λ₀ i h₃) (L₄ := derivedFBlock Λ hQ RD Λ₀ i' h₄)
    (Kc := blackShiftBlock Q Λ RD Λ₀ n c)
    (L₃' := derivedFBlock Λ hQ RD Λ₀ i h₃) (L₄' := derivedFBlock Λ hQ RD Λ₀ i' h₄)
    (e₃ := fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (e₄ := fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i' rfl rfl
      (congrArg Subtype.val hd) _).symm)
    (hc := blockSucc_comm RD Λ₀ i i' h₁ h₂ h₃ h₄)
    (τ := fun _ _ _ _ hb hd hb' hd' => derivedIndCrossOfEq Λ hQ hsym i i'
      (blockSucc_eq RD Λ₀ i' hb) (blockSucc_eq RD Λ₀ i hd) (blockSucc_eq RD Λ₀ i hb')
      (blockSucc_eq RD Λ₀ i' hd'))
    (hc' := blockSucc_comm RD Λ₀ i i' h₁ h₂ h₃ h₄)
    (τ' := fun _ _ _ _ hb hd hb' hd' => derivedIndCrossOfEq Λ hQ hsym i i'
      (blockSucc_eq RD Λ₀ i' hb) (blockSucc_eq RD Λ₀ i hd) (blockSucc_eq RD Λ₀ i hb')
      (blockSucc_eq RD Λ₀ i' hd'))
    (fun γ δ δ' h₂' h₄' h₅ M => by
      rw [compBlockIsoOfEq_blackShiftIsoE, compBlockIsoOfEq_blackShiftIsoE]
      exact derivedShiftFIsoOfEq_cross Λ hQ hsym n i i' _ _ _ _ _ _ _ _ _ _ _ _ M) N
  simp only [pasteIso_hom, Category.assoc,
    linearCat_comp_hom_app, linearCat_whiskerLeft_hom_app, linearCat_whiskerRight_hom_app,
    linearCat_associator_hom_hom_app, linearCat_associator_inv_hom_app]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact H

/-- **`F_i [n] ≅ [n] F_i` on weight spaces**: `derivedShiftEIsoOfEq` blockwise, assembled by
`TwoRep.blockResCrossIsoOfZero` (every block is in the image of the identity). Here `F_i` is the
Rouquier generator `blackRouqF` (derived restriction). -/
def blackShiftIsoF (n : ℤ) (i : I) {x y : X} (h : x + RD.iX i = y) :
    blackRouqF Q Λ RD Λ₀ i h ≫ blackShiftApp Q Λ RD Λ₀ n x ≅
      blackShiftApp Q Λ RD Λ₀ n y ≫ blackRouqF Q Λ RD Λ₀ i h :=
  ObjectProperty.isoMk _
    (blockResCrossIsoOfZero (fun a => a) (fun a => a) (blockSucc RD Λ₀ i h)
      (blockSucc RD Λ₀ i h) (fun _ => rfl) (blackShiftBlock Q Λ RD Λ₀ n y)
      (blackShiftBlock Q Λ RD Λ₀ n x) (derivedEBlock Q Λ RD Λ₀ i h) (derivedEBlock Q Λ RD Λ₀ i h)
      (fun _ _ _ hpp' => Subtype.ext (Subtype.ext
        (add_left_cancel (congrArg (fun q => q.1.1) hpp'))))
      (fun d' q hq _ => absurd (Subtype.ext q.2.symm) (hq ⟨d', rfl⟩))
      (fun _ _ hd => (derivedShiftEIsoOfEq Λ n i rfl (congrArg Subtype.val hd) _ _).symm))

/-- **`blackShiftIsoE` and `blackShiftIsoF` are compatible with the counits of `E_i ⊣ F_i`** on
weight spaces: the field `counit` of `RouqFamily.RouqTransData.Compat` for
`blackShiftTransData`, assembled from `derivedShiftFIsoOfEq_counit` by
`TwoRep.blockSum_counit_paste`. -/
theorem blackShiftIso_counit (n : ℤ) (i : I) {x y : X} (h : x + RD.iX i = y) :
    (blackRouqAdj Λ hQ RD Λ₀ i h).counit ▷ blackShiftApp Q Λ RD Λ₀ n y ≫
        (unitIso (blackShiftApp Q Λ RD Λ₀ n y)).hom =
      (pasteIso (blackShiftIsoF Λ RD Λ₀ n i h) (blackShiftIsoE Λ hQ RD Λ₀ n i h)).hom ≫
        blackShiftApp Q Λ RD Λ₀ n y ◁ (blackRouqAdj Λ hQ RD Λ₀ i h).counit := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun N => ?_)
  have H := blockSum_counit_paste (blockSucc RD Λ₀ i h) (blockSucc RD Λ₀ i h) (fun a => a)
    (fun a => a) (fun _ => rfl)
    (fun _ _ hβ => derivedAdjOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hβ))
    (fun _ _ hβ => derivedAdjOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hβ))
    (blackShiftBlock Q Λ RD Λ₀ n x) (blackShiftBlock Q Λ RD Λ₀ n y)
    (fun _ _ hd => (derivedShiftFIsoOfEq Λ hQ n i rfl rfl (congrArg Subtype.val hd) _).symm)
    (fun _ _ hd => (derivedShiftEIsoOfEq Λ n i rfl (congrArg Subtype.val hd) _ _).symm.hom)
    (fun a M => derivedShiftFIsoOfEq_counit Λ hQ n i rfl rfl _ _ M) N
  simp only [pasteIso_hom, unitIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    linearCat_comp_hom_app, linearCat_whiskerLeft_hom_app, linearCat_whiskerRight_hom_app,
    linearCat_leftUnitor_hom_hom_app, linearCat_rightUnitor_inv_hom_app,
    linearCat_associator_hom_hom_app, linearCat_associator_inv_hom_app]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact H

end WeightSpaces

/-! ### The shift as generator data -/

section Family

open CupCap KL3.Diagram StringDiagrams DoubleDiagram Categorification.Diagrams.BicatInterp

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y}
  {Λ₀ : X} {Λ hQ} {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom) (hsym : KLRSymm Q)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ)) (n : ℤ)

/-- **The homological shift `[n]` as generator data of a strong transformation** of Webster's
derived action for `λ` (`Stendhal.blackRouqFamily`) to itself (Webster, arXiv:1309.3796v3,
Definition 7.18, the shift in the quantum trace): `[n]` on every block of every weight space
(`blackShiftApp`), with the commutation isomorphisms `blackShiftIsoE`, `blackShiftIsoF` of the
derived functors with the shift. The hypotheses are those of `Stendhal.blackRouqFamily`. -/
def blackShiftTransData :
    RouqFamily.RouqTransData (blackRouqFamily hP hwf hsym hΛ₀)
      (blackRouqFamily hP hwf hsym hΛ₀) where
  app := blackShiftApp Q Λ RD Λ₀ n
  isoE i _ _ h := blackShiftIsoE Λ hQ RD Λ₀ n i h
  isoF i _ _ h := blackShiftIsoF Λ RD Λ₀ n i h

theorem blackShiftTransData_app (x : X) :
    (blackShiftTransData hP hwf hsym hΛ₀ n).app x = blackShiftApp Q Λ RD Λ₀ n x := rfl

/-- **`blackShiftTransData` is compatible with the generating 2-morphisms**:
`RouqFamily.RouqTransData.Compat`. The fields `dot`, `cross` and `counit` are
`blackShiftIsoE_dot`, `blackShiftIsoE_cross` and `blackShiftIso_counit`; `unit` follows from
`counit` (`RouqFamily.RouqTransData.unit_of_counit`), `dotDn` from `dot` and `counit`
(`RouqFamily.RouqTransData.dotDn_of_dot`), `counitL` from `dot`, the same-colour part of
`cross`, `unit` and `counit` (`RouqFamily.RouqTransData.counitL_of_compat`), `unitL` from
`counitL` (`RouqFamily.RouqTransData.unitL_of_counitL`) and `crossDn` from `cross` and
`counitL` (`RouqFamily.RouqTransData.crossDn_of_cross`). The hypotheses are those of
`Stendhal.blackRouqFamily`. -/
theorem blackShiftTransData_compat (Sc : CL.CLScalars C k) :
    (blackShiftTransData hP hwf hsym hΛ₀ n).Compat Sc :=
  have hdot := fun i {x y : X} (h : x + RD.iX i = y) => blackShiftIsoE_dot Λ hQ RD Λ₀ n i h
  have hcounit := fun i {x y : X} (h : x + RD.iX i = y) =>
    blackShiftIso_counit Λ hQ RD Λ₀ n i h
  have hunit := fun i {x y : X} (h : x + RD.iX i = y) =>
    RouqFamily.RouqTransData.unit_of_counit (blackShiftTransData hP hwf hsym hΛ₀ n)
      (fun i _ _ h => hcounit i h) i h
  have hcross := fun (i i' : I) {a b c d : X} (h₁ : a + RD.iX i' = b) (h₂ : b + RD.iX i = d)
      (h₃ : a + RD.iX i = c) (h₄ : c + RD.iX i' = d) =>
    blackShiftIsoE_cross Λ hQ RD Λ₀ hsym n i i' h₁ h₂ h₃ h₄
  have hcounitL := fun i {x y : X} (h : x + RD.iX i = y) =>
    RouqFamily.RouqTransData.counitL_of_compat
      (fun i _ _ h => hdot i h) (fun i _ _ _ h₁ h₂ => hcross i i h₁ h₂ h₁ h₂)
      (fun i _ _ h => hunit i h) (fun i _ _ h => hcounit i h) i h
  { dot := fun i _ _ h => hdot i h
    dotDn := RouqFamily.RouqTransData.dotDn_of_dot _ (fun i _ _ h => hcounit i h)
      (fun i _ _ h => hdot i h)
    cross := hcross
    crossDn := RouqFamily.RouqTransData.crossDn_of_cross _ Sc hcounitL hcross
    unitL := RouqFamily.RouqTransData.unitL_of_counitL _ hcounitL
    unit := fun i _ _ h => hunit i h
    counitL := hcounitL
    counit := fun i _ _ h => hcounit i h }

end Family

end Categorification.Stendhal
