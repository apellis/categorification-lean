/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.CategoryTheory.PiAbelian
import Categorification.TwoRep.BlockSum

/-!
# Exactness of block sums and block restrictions

Limits in a product of categories are computed componentwise, and a finite biproduct is right
adjoint to the diagonal. Hence:

* `TwoRep.preservesFiniteLimits_of_comp_eval`, `TwoRep.preservesFiniteColimits_of_comp_eval`:
  a functor into a product category is (left, right) exact if each component is;
* `TwoRep.biproductFunctor`: the finite biproduct `(P → D) ⥤ D`, right adjoint to the diagonal
  (`TwoRep.diagonalBiproductAdjunction`), hence left exact;
* `TwoRep.blockSum_preservesFiniteLimits`, `TwoRep.blockRes_preservesFiniteColimits`: block sums
  and block restrictions of exact functors are exact; `instPreservesFiniteLimitsBlockRes` and
  `instPreservesFiniteColimitsBlockRes` are the instance forms for block restriction.

These are used for Webster's categorical action (`Stendhal.blackModuleCategoricalAction`) and
for the cyclotomic action on all weight-graded modules (`KLR.CyclotomicAction.totalE`).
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

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Limits

section BlockInstances

variable {A Dd : Type*} (s : A → Dd)
  {C : A → Type*} [∀ a, Category (C a)] {D : Dd → Type*} [∀ d, Category (D d)]

/-- **Block restriction is left exact** when its blocks are. -/
instance instPreservesFiniteLimitsBlockRes [∀ d, HasFiniteLimits (D d)]
    (R : ∀ (a : A) (d : Dd), s a = d → D d ⥤ C a) [∀ a d h, PreservesFiniteLimits (R a d h)] :
    PreservesFiniteLimits (blockRes s R) :=
  preservesFiniteLimits_of_comp_eval _ fun a =>
    have := eval_preservesFiniteLimits (D := D) (s a)
    inferInstanceAs (PreservesFiniteLimits (Pi.eval D (s a) ⋙ R a (s a) rfl))

/-- **Block restriction is right exact** when its blocks are. -/
instance instPreservesFiniteColimitsBlockRes [∀ d, HasFiniteColimits (D d)]
    (R : ∀ (a : A) (d : Dd), s a = d → D d ⥤ C a) [∀ a d h, PreservesFiniteColimits (R a d h)] :
    PreservesFiniteColimits (blockRes s R) :=
  blockRes_preservesFiniteColimits s R fun _ => inferInstance

end BlockInstances

end Categorification.TwoRep
