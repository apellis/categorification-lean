/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.CategoryTheory.PiAbelian
import Categorification.TensorProductCategorification.CategoricalAction
import Categorification.WeightedKLR.RedStrands.BlackModuleRouqRelations

/-!
# Webster's action on `T^λ`-modules as a categorical action

Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and
Theorem 4.31; Losev–Webster, arXiv:1303.1336v3, §3.1.

The Rouquier family `Stendhal.blackModuleRouqFamily` on the categories of all right
`T^λ`-modules, with its mixed KLR relations (`blackModuleRouqFamily_upKLR`) and Brundan's mixed
inversion (`blackModuleRouqFamily_mixedInversion`), is a categorical action in the sense of
Losev–Webster (`TensorProductCategorification.CategoricalAction`):

* each weight space, a product of module categories, is abelian for its given preadditive
  structure (`blackModWeightSpace_isAbelianCat`);
* induction `Fᵢ` on weight spaces (the block sums of `blackFOfEq`) is exact, since each block
  induction is exact (Theorem 4.31, `blackFOfEq_preservesFiniteLimits`) and finite biproducts
  are limits and colimits (`blackModE_preservesFiniteLimits`, `blackModE_preservesFiniteColimits`);
* restriction `Eᵢ` on weight spaces is exact blockwise (`blackModF_preservesFiniteLimits`,
  `blackModF_preservesFiniteColimits`).

The result is `blackModuleCategoricalAction`.

## Main definitions

* `TwoRep.biproductFunctor`: the finite biproduct `(P → D) ⥤ D`, right adjoint to the diagonal.
* `Stendhal.blackModuleCategoricalAction`: Webster's categorical action on `T^λ`-modules.

## Main results

* `TwoRep.preservesFiniteLimits_of_comp_eval`, `TwoRep.preservesFiniteColimits_of_comp_eval`:
  a functor into a product category is (left, right) exact if each component is.
* `TwoRep.blockSum_preservesFiniteLimits`, `TwoRep.blockRes_preservesFiniteColimits`: block sums
  and block restrictions of exact functors are exact.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Categorification.TwoRep

universe v₀ u₀ w₁ w₂ u₁ u₂ v₁ v₂

section PiLimits

variable {J : Type*} [Category J] {E : Type u₀} [Category.{v₀} E] {Dd : Type w₂}
  {D : Dd → Type u₂} [∀ d, Category.{v₂} (D d)]

/-- A functor into a product category preserves a limit if each of its components does. -/
theorem preservesLimit_of_comp_eval (K : J ⥤ E) (G : E ⥤ ∀ d, D d)
    (h : ∀ d, PreservesLimit K (G ⋙ Pi.eval D d)) : PreservesLimit K G :=
  ⟨fun hc => ⟨CategoryTheory.Pi.coneOfConeEvalIsLimit (F := K ⋙ G)
    (c := fun d => (G ⋙ Pi.eval D d).mapCone _)
    fun d => (h d).preserves hc |>.some⟩⟩

/-- A functor into a product category preserves a colimit if each of its components does. -/
theorem preservesColimit_of_comp_eval (K : J ⥤ E) (G : E ⥤ ∀ d, D d)
    (h : ∀ d, PreservesColimit K (G ⋙ Pi.eval D d)) : PreservesColimit K G :=
  ⟨fun hc => ⟨CategoryTheory.Pi.coconeOfCoconeEvalIsColimit (F := K ⋙ G)
    (c := fun d => (G ⋙ Pi.eval D d).mapCocone _)
    fun d => (h d).preserves hc |>.some⟩⟩

end PiLimits

section PiExact

variable {E : Type u₀} [Category.{v₀} E] {Dd : Type w₂}
  {D : Dd → Type u₂} [∀ d, Category.{v₂} (D d)]

/-- **A functor into a product category is left exact if each component is.** -/
theorem preservesFiniteLimits_of_comp_eval (G : E ⥤ ∀ d, D d)
    (h : ∀ d, PreservesFiniteLimits (G ⋙ Pi.eval D d)) : PreservesFiniteLimits G :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesLimit_of_comp_eval K G fun _ => inferInstance⟩⟩

/-- **A functor into a product category is right exact if each component is.** -/
theorem preservesFiniteColimits_of_comp_eval (G : E ⥤ ∀ d, D d)
    (h : ∀ d, PreservesFiniteColimits (G ⋙ Pi.eval D d)) : PreservesFiniteColimits G :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesColimit_of_comp_eval K G fun _ => inferInstance⟩⟩

/-- Evaluation at a factor is left exact when the factors have finite limits. -/
theorem eval_preservesFiniteLimits [∀ d, HasFiniteLimits (D d)] (d : Dd) :
    PreservesFiniteLimits (Pi.eval D d) :=
  ⟨fun _ _ _ => ⟨fun {K} =>
    have : ∀ d', HasLimit (K ⋙ Pi.eval D d') := fun _ => inferInstance
    CategoryTheory.Pi.preservesLimit_eval K d⟩⟩

/-- Evaluation at a factor is right exact when the factors have finite colimits. -/
theorem eval_preservesFiniteColimits [∀ d, HasFiniteColimits (D d)] (d : Dd) :
    PreservesFiniteColimits (Pi.eval D d) :=
  ⟨fun _ _ _ => ⟨fun {K} =>
    have : ∀ d', HasColimit (K ⋙ Pi.eval D d') := fun _ => inferInstance
    CategoryTheory.Pi.preservesColimit_eval K d⟩⟩

end PiExact

section Biproduct

variable (P : Type w₁) [Finite P] (D : Type u₂) [Category.{v₂} D] [Preadditive D]
  [HasFiniteBiproducts D]

/-- **The finite biproduct functor** `(P → D) ⥤ D`, `X ↦ ⨁ X`. -/
@[simps]
def biproductFunctor : (P → D) ⥤ D where
  obj X := ⨁ X
  map f := biproduct.map f
  map_id X := biproduct.hom_ext' _ _ fun p => by simp
  map_comp f g := biproduct.hom_ext' _ _ fun p => by simp

/-- The diagonal functor `D ⥤ (P → D)`. -/
@[simps]
def diagonalFunctor : D ⥤ (P → D) where
  obj Y _ := Y
  map f _ := f

/-- **The finite biproduct is right adjoint to the diagonal.** -/
def diagonalBiproductAdjunction : diagonalFunctor P D ⊣ biproductFunctor P D :=
  Adjunction.mkOfHomEquiv
    { homEquiv Y X :=
        { toFun f := biproduct.lift f
          invFun g p := g ≫ biproduct.π X p
          left_inv f := funext fun p => biproduct.lift_π _ _
          right_inv g := biproduct.hom_ext _ _ fun p => biproduct.lift_π _ _ }
      homEquiv_naturality_left_symm f g := funext fun p => by simp
      homEquiv_naturality_right f g := biproduct.hom_ext _ _ fun p => by simp }

/-- The finite biproduct functor is left exact (a right adjoint). -/
instance biproductFunctor_preservesFiniteLimits : PreservesFiniteLimits (biproductFunctor P D) :=
  have : PreservesLimitsOfSize.{0, 0} (biproductFunctor P D) :=
    (diagonalBiproductAdjunction P D).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

end Biproduct

section Blocks

variable {A : Type w₁} {Dd : Type w₂} (s : A → Dd)
  {C : A → Type u₁} [∀ a, Category.{v₁} (C a)] {D : Dd → Type u₂} [∀ d, Category.{v₂} (D d)]

/-- **Block restriction of right exact functors is right exact.** -/
theorem blockRes_preservesFiniteColimits [∀ d, HasFiniteColimits (D d)]
    (R : ∀ (a : A) (d : Dd), s a = d → D d ⥤ C a)
    (hR : ∀ a, PreservesFiniteColimits (R a (s a) rfl)) :
    PreservesFiniteColimits (blockRes s R) :=
  preservesFiniteColimits_of_comp_eval _ fun a =>
    have := eval_preservesFiniteColimits (D := D) (s a)
    have := hR a
    inferInstanceAs (PreservesFiniteColimits (Pi.eval D (s a) ⋙ R a (s a) rfl))

variable [∀ d, Finite {a // s a = d}] [∀ d, Preadditive (D d)] [∀ d, HasFiniteBiproducts (D d)]

/-- **Block sums of left exact functors are left exact**: each component is a finite biproduct
of left exact functors. -/
theorem blockSum_preservesFiniteLimits [∀ a, HasFiniteLimits (C a)]
    (L : ∀ (a : A) (d : Dd), s a = d → C a ⥤ D d)
    (hL : ∀ a d h, PreservesFiniteLimits (L a d h)) :
    PreservesFiniteLimits (blockSum s L) :=
  preservesFiniteLimits_of_comp_eval _ fun d =>
    have : PreservesFiniteLimits
        (Functor.pi' fun p : {a // s a = d} => Pi.eval C p.1 ⋙ L p.1 d p.2) :=
      preservesFiniteLimits_of_comp_eval _ fun p =>
        have := eval_preservesFiniteLimits (D := C) p.1
        have := hL p.1 d p.2
        inferInstanceAs (PreservesFiniteLimits (Pi.eval C p.1 ⋙ L p.1 d p.2))
    inferInstanceAs (PreservesFiniteLimits
      ((Functor.pi' fun p : {a // s a = d} => Pi.eval C p.1 ⋙ L p.1 d p.2) ⋙
        biproductFunctor {a // s a = d} (D d)))

end Blocks

end Categorification.TwoRep

namespace Categorification.Stendhal

open QuantumGroup QuantumGroup.UDot StringDiagrams KLR TwoRep CyclotomicAction DoubleDiagram
  KL3.Diagram TensorProductCategorification

open scoped Classical

universe u w u₁

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I}
  {k : Type u} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}

/-- **The weight spaces of Webster's action on `T^λ`-modules are abelian**, for their given
preadditive structure: a product of module categories is abelian. -/
theorem blackModWeightSpace_isAbelianCat (x : X) :
    IsAbelianCat (blackModWeightSpace Q Λ RD Λ₀ x) where
  hasFiniteProducts := CategoryTheory.Pi.hasFiniteProducts
  hasKernels := CategoryTheory.Pi.hasKernels
  hasCokernels := CategoryTheory.Pi.hasCokernels
  isIso_coimageImageComparison f := CategoryTheory.Pi.isIso_coimageImageComparison f

/-- Restriction `Eᵢ` on weight spaces is right exact (each block restriction is exact). -/
theorem blackModF_preservesFiniteColimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteColimits (blackModF Q Λ RD Λ₀ i h).obj :=
  TwoRep.blockRes_preservesFiniteColimits _ _ fun _ =>
    inferInstanceAs (PreservesFiniteColimits (InductionAlong.resFunctor.{u, u} _))

/-- Restriction `Eᵢ` on weight spaces is left exact (a right adjoint). -/
theorem blackModF_preservesFiniteLimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteLimits (blackModF Q Λ RD Λ₀ i h).obj :=
  have : PreservesLimitsOfSize.{0, 0} (TwoRep.blockRes (blockSucc RD Λ₀ i h)
      (moduleEBlock Q Λ RD Λ₀ i h)) :=
    (blockAdjunction (blockSucc RD Λ₀ i h)
      fun _ _ hβ => blackAdjOfEq Q Λ i (blockSucc_eq RD Λ₀ i hβ)).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits
    (TwoRep.blockRes (blockSucc RD Λ₀ i h) (moduleEBlock Q Λ RD Λ₀ i h))

/-- Induction `Fᵢ` on weight spaces is right exact (a left adjoint). -/
theorem blackModE_preservesFiniteColimits (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteColimits (blackModE Q Λ RD Λ₀ i h).obj :=
  have : PreservesColimitsOfSize.{0, 0} (TwoRep.blockSum (blockSucc RD Λ₀ i h)
      (moduleFBlock Q Λ RD Λ₀ i h)) :=
    (blockAdjunction (blockSucc RD Λ₀ i h)
      fun _ _ hβ => blackAdjOfEq Q Λ i (blockSucc_eq RD Λ₀ i hβ)).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits
    (TwoRep.blockSum (blockSucc RD Λ₀ i h) (moduleFBlock Q Λ RD Λ₀ i h))

/-- **Induction `Fᵢ` on weight spaces is left exact** (Webster, arXiv:1309.3796v3, §4.6,
Theorem 4.31: each block induction is exact). -/
theorem blackModE_preservesFiniteLimits (hQ : IsRouquierQ C Q) (i : I) {x y : X}
    (h : x + RD.iX i = y) : PreservesFiniteLimits (blackModE Q Λ RD Λ₀ i h).obj :=
  TwoRep.blockSum_preservesFiniteLimits _ _ fun _ _ hβ =>
    blackFOfEq_preservesFiniteLimits Λ hQ i (blockSucc_eq RD Λ₀ i hβ)

section Family

variable {hQ : IsRouquierQ C Q} {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom) (hsym : KLRSymm Q)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))

/-- **Webster's action on `T^λ`-modules is a categorical action** (Webster, arXiv:1309.3796v3,
§4.6, Theorem 4.31; Losev–Webster, arXiv:1303.1336v3, §3.1): the Rouquier family
`blackModuleRouqFamily` on the weight spaces of all right `T^λ`-modules, with abelian weight
spaces, exact induction and restriction, the mixed KLR relations for the polynomials `Q` and
Brundan's mixed inversion. The hypotheses are those of `blackModuleRouqFamily`. -/
def blackModuleCategoricalAction : CategoricalAction k RD Q where
  fam := blackModuleRouqFamily hP hwf hsym hΛ₀
  isAbelian x := blackModWeightSpace_isAbelianCat x
  upKLR := blackModuleRouqFamily_upKLR hP hwf hsym hΛ₀
  mixedInversion := blackModuleRouqFamily_mixedInversion hP hwf hsym hΛ₀
  preservesFiniteLimits_E i _ _ h := blackModE_preservesFiniteLimits hQ i h
  preservesFiniteColimits_E i _ _ h := blackModE_preservesFiniteColimits i h
  preservesFiniteLimits_F i _ _ h := blackModF_preservesFiniteLimits i h
  preservesFiniteColimits_F i _ _ h := blackModF_preservesFiniteColimits i h

/-- The Rouquier family of `blackModuleCategoricalAction` is `blackModuleRouqFamily`. -/
theorem blackModuleCategoricalAction_fam :
    (blackModuleCategoricalAction hP hwf hsym hΛ₀).fam = blackModuleRouqFamily hP hwf hsym hΛ₀ :=
  rfl

end Family

end Categorification.Stendhal
