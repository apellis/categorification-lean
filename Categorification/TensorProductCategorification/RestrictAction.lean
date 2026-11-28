/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Categorification.TensorProductCategorification.CategoricalAction

/-!
# Restricting a categorical action to full subcategories

I. Losev, B. Webster, *On uniqueness of tensor products of irreducible categorifications*,
arXiv:1303.1336v3, §3.2, consider categorical actions on artinian categories. An action defined
on all modules, such as Webster's action on `T^λ`-modules
(`Stendhal.blackModuleCategoricalAction`), gives such an action by restricting every weight
space to a full subcategory (for instance the modules of finite length) that is stable under the
functors `E_i` and `F_i`. This file constructs this restriction.

Given, for every weight `x`, a property `P x` of the objects of the weight space `x`, preserved
by every `E_i` and every `F_i`, the full subcategories `P x` carry the restricted functors, and
every 2-morphism of the family (dots, crossings, units and counits, and the explicit inverses of
Rouquier's maps) restricts. The relations are equalities of natural transformations, which hold
objectwise, so they are inherited.

## Main definitions

* `LinearCat.restr1`, `LinearCat.restr2`: a `k`-linear functor, resp. a natural transformation,
  restricted to full subcategories `P`, `Q` with the functors mapping `P` into `Q`;
  `LinearCat.restrAdj`: the restriction of an adjunction.
* `RouqLoc.fullSub`: Rouquier's data at one weight (Brundan, arXiv:1501.00350v1,
  Definition 1.1) restricted to full subcategories.
* `RouqFamily.fullSub`: a Rouquier family in `LinearCat k` restricted to full subcategories of
  its weight spaces; `RouqUpKLR.fullSub`, `BrundanMixedInversion.fullSub`: the mixed KLR
  relations and Brundan's mixed inversion are inherited.
* `CategoricalAction.fullSub`: a categorical action (Losev–Webster §3.1) restricted to full
  subcategories of its weight spaces which contain a zero object and are closed under kernels,
  cokernels and finite products (so that they are abelian subcategories with exact inclusion).

## Main results

* `CategoricalAction.fullSub_fam_obj`: the weight spaces of the restriction are the full
  subcategories `P x`.
* `CategoricalAction.fullSub_dot_app`: the dots of the restriction are those of the action.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace Categorification

namespace KLR

/-- Algebra maps commute with the noncommutative evaluation `ncEval`. -/
theorem algHom_ncEval' {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (φ : A →ₐ[k] B) {n : ℕ} (x : Fin n → A) (p : MvPolynomial (Fin n) k) :
    φ (ncEval x p) = ncEval (fun a => φ (x a)) p := by
  simp only [ncEval, Finsupp.sum, map_sum, map_mul, AlgHom.commutes, map_list_prod,
    List.map_ofFn, Function.comp_def, map_pow]

end KLR

namespace TwoRep

namespace LinearCat

universe w v u

variable {k : Type w} [CommRing k]

/-- The full subcategory of objects with property `P`, as an object of `LinearCat k`. -/
abbrev sub {C : LinearCat.{w, v, u} k} (P : ObjectProperty C) : LinearCat.{w, v, u} k :=
  LinearCat.of k P.FullSubcategory

variable {C D E : LinearCat.{w, v, u} k} (P : ObjectProperty C) (Q : ObjectProperty D)

/-- The functor `F` restricted to full subcategories `P` and `Q`, when it maps `P` into `Q`. -/
abbrev restrFunctor (F : C ⟶ D) (hF : ∀ X, P X → Q (F.obj.obj X)) :
    P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F.obj) fun X => hF X.obj X.property

/-- The restriction of an additive functor is additive. -/
instance (F : C ⟶ D) (hF : ∀ X, P X → Q (F.obj.obj X)) :
    (restrFunctor P Q F hF).Additive where
  map_add := by
    intro X Y φ ψ
    apply ObjectProperty.hom_ext
    exact F.obj.map_add

/-- The restriction of a `k`-linear functor is `k`-linear. -/
instance (F : C ⟶ D) (hF : ∀ X, P X → Q (F.obj.obj X)) :
    (restrFunctor P Q F hF).Linear k where
  map_smul φ r := by
    apply ObjectProperty.hom_ext
    exact F.obj.map_smul r φ.hom

/-- The restricted functor followed by the inclusion is the inclusion followed by `F`. -/
theorem restrFunctor_comp_ι (F : C ⟶ D) (hF : ∀ X, P X → Q (F.obj.obj X)) :
    restrFunctor P Q F hF ⋙ Q.ι = P.ι ⋙ F.obj := rfl

/-- A 1-morphism of `LinearCat k` restricted to full subcategories `P` and `Q`, when it maps
`P` into `Q`. -/
def restr1 (F : C ⟶ D) (hF : ∀ X, P X → Q (F.obj.obj X)) : sub P ⟶ sub Q :=
  LinFun.of (restrFunctor P Q F hF)

@[simp] theorem restr1_obj (F : C ⟶ D) (hF : ∀ X, P X → Q (F.obj.obj X)) :
    (restr1 P Q F hF).obj = restrFunctor P Q F hF := rfl

variable {P Q}

/-- A 2-morphism of `LinearCat k` restricted to full subcategories: the components at the
objects of `P`. -/
def restr2 {F G : C ⟶ D} {hF : ∀ X, P X → Q (F.obj.obj X)} {hG : ∀ X, P X → Q (G.obj.obj X)}
    (η : F ⟶ G) : restr1 P Q F hF ⟶ restr1 P Q G hG :=
  ObjectProperty.homMk
    { app X := ObjectProperty.homMk (η.hom.app X.obj)
      naturality X Y φ := by
        apply ObjectProperty.hom_ext
        exact η.hom.naturality φ.hom }

@[simp] theorem restr2_app {F G : C ⟶ D} {hF : ∀ X, P X → Q (F.obj.obj X)}
    {hG : ∀ X, P X → Q (G.obj.obj X)} (η : F ⟶ G) (X : P.FullSubcategory) :
    ((restr2 (hF := hF) (hG := hG) η).hom.app X).hom = η.hom.app X.obj := rfl

/-- Two 2-morphisms between functors of full subcategories agree if all their components do. -/
theorem hom_ext {F G : sub P ⟶ sub Q} {β γ : F ⟶ G}
    (h : ∀ X, (β.hom.app X).hom = (γ.hom.app X).hom) : β = γ := by
  apply ObjectProperty.hom_ext
  ext X
  exact h X

/-- Restriction of 2-morphisms as an additive map. -/
def restr2AddHom {F G : C ⟶ D} (hF : ∀ X, P X → Q (F.obj.obj X))
    (hG : ∀ X, P X → Q (G.obj.obj X)) : (F ⟶ G) →+ (restr1 P Q F hF ⟶ restr1 P Q G hG) where
  toFun := restr2
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem restr2AddHom_apply {F G : C ⟶ D} (hF : ∀ X, P X → Q (F.obj.obj X))
    (hG : ∀ X, P X → Q (G.obj.obj X)) (η : F ⟶ G) : restr2AddHom hF hG η = restr2 η := rfl

/-- Restriction of endomorphisms as a `k`-algebra map. -/
def restrAlg {F : C ⟶ D} (hF : ∀ X, P X → Q (F.obj.obj X)) :
    End F →ₐ[k] End (restr1 P Q F hF) where
  toFun := restr2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    apply hom_ext
    intro X
    change ((r • 𝟙 F : F ⟶ F).hom.app X.obj) = ((r • 𝟙 (restr1 P Q F hF)).hom.app X).hom
    rfl

@[simp] theorem restrAlg_apply {F : C ⟶ D} (hF : ∀ X, P X → Q (F.obj.obj X)) (η : End F) :
    restrAlg hF η = restr2 η := rfl

/-- Restriction commutes with powers of an endomorphism. -/
theorem restr2_powComp {F : C ⟶ D} {hF : ∀ X, P X → Q (F.obj.obj X)} (η : F ⟶ F) (n : ℕ) :
    powComp (restr2 (hF := hF) (hG := hF) η) n = restr2 (powComp η n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powComp_succ, powComp_succ, ih]; rfl

/-- An adjunction between 1-morphisms of `LinearCat k`, restricted to full subcategories
preserved by both functors. -/
def restrAdj {F : C ⟶ D} {G : D ⟶ C} (adj : F ⊣ G) (hF : ∀ X, P X → Q (F.obj.obj X))
    (hG : ∀ X, Q X → P (G.obj.obj X)) : restr1 P Q F hF ⊣ restr1 Q P G hG where
  unit := @restr2 _ _ C C P P (𝟙 C) (F ≫ G) (fun _ h => h) (fun X h => hG _ (hF X h)) adj.unit
  counit := @restr2 _ _ D D Q Q (G ≫ F) (𝟙 D) (fun X h => hF _ (hG X h)) (fun _ h => h)
    adj.counit
  left_triangle := by
    apply hom_ext
    intro X
    exact congrArg (fun θ => θ.hom.app X.obj) adj.left_triangle
  right_triangle := by
    apply hom_ext
    intro X
    exact congrArg (fun θ => θ.hom.app X.obj) adj.right_triangle

@[simp] theorem restrAdj_unit {F : C ⟶ D} {G : D ⟶ C} (adj : F ⊣ G)
    (hF : ∀ X, P X → Q (F.obj.obj X)) (hG : ∀ X, Q X → P (G.obj.obj X)) :
    (restrAdj adj hF hG).unit =
      @restr2 _ _ C C P P (𝟙 C) (F ≫ G) (fun _ h => h) (fun X h => hG _ (hF X h)) adj.unit :=
  rfl

@[simp] theorem restrAdj_counit {F : C ⟶ D} {G : D ⟶ C} (adj : F ⊣ G)
    (hF : ∀ X, P X → Q (F.obj.obj X)) (hG : ∀ X, Q X → P (G.obj.obj X)) :
    (restrAdj adj hF hG).counit =
      @restr2 _ _ D D Q Q (G ≫ F) (𝟙 D) (fun X h => hF _ (hG X h)) (fun _ h => h) adj.counit :=
  rfl

end LinearCat

/-- Prove an equation of restricted 2-morphisms from the corresponding equation `e` of
2-morphisms of `LinearCat k`, componentwise. -/
macro "restr_ext " e:term : tactic =>
  `(tactic| (apply LinearCat.hom_ext; intro M; exact congrArg (fun θ => θ.hom.app M.obj) $e))

section Loc

open LinearCat

universe w v u

variable {k : Type w} [CommRing k] {a b c : LinearCat.{w, v, u} k} {Pa : ObjectProperty a}
  {Pb : ObjectProperty b} {Pc : ObjectProperty c} {E₁ : a ⟶ b} {R₁ : b ⟶ a} {E₂ : b ⟶ c}
  {R₂ : c ⟶ b} (hE₁ : ∀ X, Pa X → Pb (E₁.obj.obj X)) (hR₁ : ∀ X, Pb X → Pa (R₁.obj.obj X))
  (hE₂ : ∀ X, Pb X → Pc (E₂.obj.obj X)) (hR₂ : ∀ X, Pc X → Pb (R₂.obj.obj X))
  {adj₁ : E₁ ⊣ R₁} {adj₂ : E₂ ⊣ R₂} {x₁ : E₁ ⟶ E₁} {x₂ : E₂ ⟶ E₂} {τ : E₁ ≫ E₂ ⟶ E₁ ≫ E₂}
  {h : ℤ}

/-- **Rouquier's data at one weight, restricted to full subcategories** preserved by the
1-morphisms `E₁`, `R₁`, `E₂`, `R₂` (Brundan, arXiv:1501.00350v1, Definition 1.1): the dots,
the crossing, the adjunctions and the explicit inverses of Rouquier's maps are restricted. -/
def RouqLoc.fullSub (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) :
    RouqLoc (restrAdj adj₁ hE₁ hR₁) (restrAdj adj₂ hE₂ hR₂) (restr2 x₁) (restr2 x₂)
      (@restr2 _ _ a c Pa Pc (E₁ ≫ E₂) (E₁ ≫ E₂) (fun X hX => hE₂ _ (hE₁ X hX))
        (fun X hX => hE₂ _ (hE₁ X hX)) τ) h where
  slide_left := by restr_ext L.slide_left
  slide_right := by restr_ext L.slide_right
  invPos hh :=
    { f' := @restr2 _ _ b b Pb Pb (E₂ ≫ R₂) (R₁ ≫ E₁) (fun X hX => hR₂ _ (hE₂ X hX))
        (fun X hX => hE₁ _ (hR₁ X hX)) (L.invPos hh).f'
      g' m := @restr2 _ _ b b Pb Pb (𝟙 b) (R₁ ≫ E₁) (fun _ hX => hX)
        (fun X hX => hE₁ _ (hR₁ X hX)) ((L.invPos hh).g' m)
      total := by
        have e := congrArg (restr2AddHom (P := Pb) (Q := Pb) (F := R₁ ≫ E₁) (G := R₁ ≫ E₁)
          (fun X hX => hE₁ _ (hR₁ X hX)) (fun X hX => hE₁ _ (hR₁ X hX))) (L.invPos hh).total
        rw [map_add, map_sum] at e
        simp only [restr2_powComp]
        exact e
      ff := by restr_ext (L.invPos hh).ff
      fg m hm := by
        simp only [restr2_powComp]
        restr_ext ((L.invPos hh).fg m hm)
      gf m hm := by restr_ext ((L.invPos hh).gf m hm)
      gg m m' hm hm' := by
        simp only [restr2_powComp]
        have e := (L.invPos hh).gg m m' hm hm'
        split_ifs at e ⊢ <;> restr_ext e }
  invNeg hh :=
    { f' := @restr2 _ _ b b Pb Pb (E₂ ≫ R₂) (R₁ ≫ E₁) (fun X hX => hR₂ _ (hE₂ X hX))
        (fun X hX => hE₁ _ (hR₁ X hX)) (L.invNeg hh).f'
      g' m := @restr2 _ _ b b Pb Pb (E₂ ≫ R₂) (𝟙 b) (fun X hX => hR₂ _ (hE₂ X hX))
        (fun _ hX => hX) ((L.invNeg hh).g' m)
      total := by
        have e := congrArg (restr2AddHom (P := Pb) (Q := Pb) (F := E₂ ≫ R₂) (G := E₂ ≫ R₂)
          (fun X hX => hR₂ _ (hE₂ X hX)) (fun X hX => hR₂ _ (hE₂ X hX))) (L.invNeg hh).total
        rw [map_add, map_sum] at e
        simp only [restr2_powComp]
        exact e
      ff := by restr_ext (L.invNeg hh).ff
      fg m hm := by restr_ext ((L.invNeg hh).fg m hm)
      gf m hm := by
        simp only [restr2_powComp]
        restr_ext ((L.invNeg hh).gf m hm)
      gg m m' hm hm' := by
        simp only [restr2_powComp]
        have e := (L.invNeg hh).gg m m' hm hm'
        split_ifs at e ⊢ <;> restr_ext e }

end Loc

section Family

open LinearCat QuantumGroup UDot

universe w v u u₁

variable {k : Type w} [CommRing k] {I : Type*} {C : CartanDatum I} {X Y : Type u₁}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  (S : RouqFamily (B := LinearCat.{w, v, u} k) RD) (P : ∀ x, ObjectProperty (S.obj x))
  (hE : ∀ (i : I) {x y : X} (h : x + RD.iX i = y) (M : S.obj x), P x M →
    P y ((S.E i h).obj.obj M))
  (hF : ∀ (i : I) {x y : X} (h : x + RD.iX i = y) (M : S.obj y), P y M →
    P x ((S.F i h).obj.obj M))

/-- The upward generators of a Rouquier family in `LinearCat k`, restricted to full
subcategories `P x` of the weight spaces preserved by every `E_i`. -/
def RouqFamily.fullSubData : RouqData (B := LinearCat.{w, v, u} k) RD where
  obj x := sub (P x)
  E i _ _ h := restr1 _ _ (S.E i h) (hE i h)
  dot i _ _ h := restr2 (S.dot i h)
  cross i j _ _ _ _ h₁ h₂ h₃ h₄ :=
    @restr2 _ _ _ _ _ _ (S.E j h₁ ≫ S.E i h₂) (S.E i h₃ ≫ S.E j h₄)
      (fun M hM => hE i h₂ _ (hE j h₁ M hM)) (fun M hM => hE j h₄ _ (hE i h₃ M hM))
      (S.cross i j h₁ h₂ h₃ h₄)

/-- **A Rouquier family in `LinearCat k` restricted to full subcategories** `P x` of its
weight spaces preserved by every `E_i` and every `F_i` (Brundan, arXiv:1501.00350v1,
Definition 1.1): the functors, dots, crossings, adjunctions and Rouquier's inverses are
restricted, and the relations are inherited. -/
def RouqFamily.fullSub : RouqFamily (B := LinearCat.{w, v, u} k) RD where
  toRouqData := S.fullSubData P hE
  F i _ _ h := restr1 _ _ (S.F i h) (hF i h)
  adj i _ _ h := restrAdj (S.adj i h) (hE i h) (hF i h)
  square i _ _ _ h₁ h₂ := by restr_ext S.square i h₁ h₂
  braid i _ _ _ _ h₁ h₂ h₃ := by restr_ext S.braid i h₁ h₂ h₃
  loc i _ _ _ h₁ h₂ := (S.loc i h₁ h₂).fullSub (hE i h₁) (hF i h₁) (hE i h₂) (hF i h₂)

@[simp] theorem RouqFamily.fullSub_obj (x : X) :
    (S.fullSub P hE hF).obj x = sub (P x) := rfl

@[simp] theorem RouqFamily.fullSub_E (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S.fullSub P hE hF).E i h = restr1 _ _ (S.E i h) (hE i h) := rfl

@[simp] theorem RouqFamily.fullSub_F (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S.fullSub P hE hF).F i h = restr1 _ _ (S.F i h) (hF i h) := rfl

@[simp] theorem RouqFamily.fullSub_dot (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S.fullSub P hE hF).dot i h = restr2 (S.dot i h) := rfl

variable {S}

/-- The mixed KLR relations (Brundan, arXiv:1501.00350v1, Definition 1.1, (1.2)–(1.4)) are
inherited by the restriction of a Rouquier family to full subcategories. -/
theorem RouqUpKLR.fullSub {Q : I → I → MvPolynomial (Fin 2) k} (H : RouqUpKLR S Q) :
    RouqUpKLR (S.fullSub P hE hF) Q where
  square i j hij _ _ _ _ h₁ h₂ h₃ h₄ := by
    have e := congrArg (restrAlg (F := S.E j h₁ ≫ S.E i h₂)
      (fun M hM => hE i h₂ _ (hE j h₁ M hM)))
      (H.square i j hij h₁ h₂ h₃ h₄)
    rw [KLR.algHom_ncEval'] at e
    refine e.trans ?_
    congr 1
    funext a
    fin_cases a <;> rfl
  slide_left i j hij _ _ _ _ h₁ h₂ h₃ h₄ := by restr_ext H.slide_left i j hij h₁ h₂ h₃ h₄
  slide_right i j hij _ _ _ _ h₁ h₂ h₃ h₄ := by restr_ext H.slide_right i j hij h₁ h₂ h₃ h₄
  braid i j c hb _ _ _ _ _ _ _ _ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 := by
    restr_ext H.braid i j c hb e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  braidQ i j hij _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ := by
    have e := congrArg
      (restrAlg (F := S.E i h₁ ≫ (S.E j h₂ ≫ S.E i h₃))
        (fun M hM => hE i h₃ _ (hE j h₂ _ (hE i h₁ M hM))))
      (H.braidQ i j hij h₁ h₂ h₃ h₄ h₅ h₆ h₇)
    rw [KLR.algHom_ncEval'] at e
    refine e.trans ?_
    congr 1
    funext a
    fin_cases a <;> rfl

/-- Brundan's mixed inversion (arXiv:1501.00350v1, Definition 1.1, (1.7)) is inherited by the
restriction of a Rouquier family to full subcategories. -/
theorem BrundanMixedInversion.fullSub (H : BrundanMixedInversion S) :
    BrundanMixedInversion (S.fullSub P hE hF) := by
  intro i j hij a b c d hj hi' hi hj'
  have := H i j hij hj hi' hi hj'
  refine ⟨@restr2 _ _ _ _ _ _ (S.E j hj' ≫ S.F i hi') (S.F i hi ≫ S.E j hj)
      (fun M hM => hF i hi' _ (hE j hj' M hM)) (fun M hM => hE j hj _ (hF i hi M hM))
      (inv (S.mixedSigma i j hj hi' hi hj')), ?_, ?_⟩
  · restr_ext IsIso.hom_inv_id (S.mixedSigma i j hj hi' hi hj')
  · restr_ext IsIso.inv_hom_id (S.mixedSigma i j hj hi' hi hj')

end Family

end TwoRep

namespace TensorProductCategorification

open TwoRep LinearCat QuantumGroup UDot

universe w v u u₁

section Exact

variable {k : Type w} [CommRing k] {C D : LinearCat.{w, v, u} k} (P : ObjectProperty C)
  (Q : ObjectProperty D)

/-- A full subcategory of an abelian category which contains a zero object and is closed under
kernels, cokernels and finite products is abelian, for its given preadditive structure. -/
theorem isAbelianCat_fullSubcategory [hC : IsAbelianCat C] [P.ContainsZero]
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts] :
    IsAbelianCat P.FullSubcategory := by
  let _ : Abelian C := IsAbelianCat.abelian C
  let hab : Abelian P.FullSubcategory := inferInstance
  have := hC.hasFiniteProducts
  have := hC.hasKernels
  have := hC.hasCokernels
  exact
    { hasFiniteProducts := inferInstance
      hasKernels := inferInstance
      hasCokernels := inferInstance
      isIso_coimageImageComparison := fun f =>
        @Abelian.instIsIsoCoimageImageComparison _ _ hab _ _ f }

/-- A category with an object satisfying `P.ContainsZero` has a zero object. -/
theorem hasZeroObject_of_containsZero [P.ContainsZero] : HasZeroObject C := by
  obtain ⟨Z, hZ, -⟩ := P.exists_prop_of_containsZero
  exact hZ.hasZeroObject

/-- The inclusion of such a full subcategory is left exact. -/
theorem ι_preservesFiniteLimits [hC : IsAbelianCat C] [P.ContainsZero]
    [P.IsClosedUnderKernels] [P.IsClosedUnderFiniteProducts] :
    PreservesFiniteLimits P.ι := by
  have := hC.hasFiniteProducts
  have := hC.hasKernels
  have := hasZeroObject_of_containsZero P
  have : HasBinaryBiproducts P.FullSubcategory := HasBinaryBiproducts.of_hasBinaryProducts
  have : HasEqualizers P.FullSubcategory := Preadditive.hasEqualizers_of_hasKernels
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) P.ι :=
    fun f => P.preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion of such a full subcategory is right exact. -/
theorem ι_preservesFiniteColimits [hC : IsAbelianCat C] [P.ContainsZero]
    [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts] :
    PreservesFiniteColimits P.ι := by
  have := hC.hasFiniteProducts
  have := hC.hasCokernels
  have := hasZeroObject_of_containsZero P
  have : HasBinaryBiproducts P.FullSubcategory := HasBinaryBiproducts.of_hasBinaryProducts
  have : HasFiniteBiproducts P.FullSubcategory := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasCoequalizers P.FullSubcategory := Preadditive.hasCoequalizers_of_hasCokernels
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) P.ι :=
    fun f => P.preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels P.ι

variable [IsAbelianCat C] [P.ContainsZero] [P.IsClosedUnderFiniteProducts]

/-- The restriction of a left exact functor to such full subcategories is left exact. -/
theorem restrFunctor_preservesFiniteLimits [P.IsClosedUnderKernels] (F : C ⟶ D)
    (hF : ∀ X, P X → Q (F.obj.obj X))
    [PreservesFiniteLimits F.obj] : PreservesFiniteLimits (restrFunctor P Q F hF) := by
  have := ι_preservesFiniteLimits P
  have : PreservesFiniteLimits (restrFunctor P Q F hF ⋙ Q.ι) :=
    inferInstanceAs (PreservesFiniteLimits (P.ι ⋙ F.obj))
  exact preservesFiniteLimits_of_reflects_of_preserves _ Q.ι

/-- The restriction of a right exact functor to such full subcategories is right exact. -/
theorem restrFunctor_preservesFiniteColimits [P.IsClosedUnderCokernels] (F : C ⟶ D)
    (hF : ∀ X, P X → Q (F.obj.obj X))
    [PreservesFiniteColimits F.obj] : PreservesFiniteColimits (restrFunctor P Q F hF) := by
  have := ι_preservesFiniteColimits P
  have : PreservesFiniteColimits (restrFunctor P Q F hF ⋙ Q.ι) :=
    inferInstanceAs (PreservesFiniteColimits (P.ι ⋙ F.obj))
  exact preservesFiniteColimits_of_reflects_of_preserves _ Q.ι

end Exact

namespace CategoricalAction

variable {I : Type*} {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {k : Type w} [Field k] {RD : WeightDatum C X Y} {Q : I → I → MvPolynomial (Fin 2) k}
  (A : CategoricalAction.{w, v, u} k RD Q) (P : ∀ x, ObjectProperty (A.fam.obj x))
  [∀ x, (P x).ContainsZero] [∀ x, (P x).IsClosedUnderKernels]
  [∀ x, (P x).IsClosedUnderCokernels] [∀ x, (P x).IsClosedUnderFiniteProducts]
  (hE : ∀ (i : I) {x y : X} (h : x + RD.iX i = y) (M : A.fam.obj x), P x M →
    P y ((A.fam.E i h).obj.obj M))
  (hF : ∀ (i : I) {x y : X} (h : x + RD.iX i = y) (M : A.fam.obj y), P y M →
    P x ((A.fam.F i h).obj.obj M))

/-- **A categorical action restricted to full subcategories of its weight spaces**
(Losev–Webster, arXiv:1303.1336v3, §3.1–3.2): for properties `P x` of the objects of the weight
spaces, each containing a zero object and closed under kernels, cokernels and finite products,
and preserved by every `E_i` and every `F_i`, the full subcategories `P x` form a categorical
action with the restricted functors and 2-morphisms (`TwoRep.RouqFamily.fullSub`). -/
def fullSub : CategoricalAction.{w, v, u} k RD Q where
  fam := A.fam.fullSub P hE hF
  isAbelian x :=
    haveI := A.isAbelian x
    isAbelianCat_fullSubcategory (P x)
  upKLR := A.upKLR.fullSub P hE hF
  mixedInversion := A.mixedInversion.fullSub P hE hF
  preservesFiniteLimits_E i x _ h :=
    haveI := A.isAbelian x
    haveI := A.preservesFiniteLimits_E i h
    restrFunctor_preservesFiniteLimits _ _ _ (hE i h)
  preservesFiniteColimits_E i x _ h :=
    haveI := A.isAbelian x
    haveI := A.preservesFiniteColimits_E i h
    restrFunctor_preservesFiniteColimits _ _ _ (hE i h)
  preservesFiniteLimits_F i _ y h :=
    haveI := A.isAbelian y
    haveI := A.preservesFiniteLimits_F i h
    restrFunctor_preservesFiniteLimits _ _ _ (hF i h)
  preservesFiniteColimits_F i _ y h :=
    haveI := A.isAbelian y
    haveI := A.preservesFiniteColimits_F i h
    restrFunctor_preservesFiniteColimits _ _ _ (hF i h)

/-- The weight spaces of the restriction are the full subcategories `P x`. -/
@[simp] theorem fullSub_fam_obj (x : X) :
    (A.fullSub P hE hF).fam.obj x = LinearCat.of k (P x).FullSubcategory := rfl

/-- The functors of the restriction are the restrictions of the functors of the action. -/
theorem fullSub_fam_E_obj_comp_ι (i : I) {x y : X} (h : x + RD.iX i = y) :
    ((A.fullSub P hE hF).fam.E i h).obj ⋙ (P y).ι = (P x).ι ⋙ (A.fam.E i h).obj := rfl

/-- The dots of the restriction are those of the action. -/
@[simp] theorem fullSub_dot_app (i : I) {x y : X} (h : x + RD.iX i = y)
    (M : (P x).FullSubcategory) :
    (((A.fullSub P hE hF).fam.dot i h).hom.app M).hom = (A.fam.dot i h).hom.app M.obj := rfl

end CategoricalAction

end TensorProductCategorification

end Categorification
