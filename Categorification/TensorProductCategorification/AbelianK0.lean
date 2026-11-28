/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The Grothendieck group of an abelian category

For an abelian category `C`, the Grothendieck group `K⁰(C)` is the free abelian group on the
objects of `C` modulo the relations `[B] = [A] + [C]` for every short exact sequence
`0 → A → B → C → 0`. Losev–Webster (arXiv:1303.1336v3) use `K⁰` of the abelian categories of
a tensor product categorification. Mathlib (at the pinned version) has no Grothendieck group of
an abelian category, so it is defined here.

Exact functors (functors preserving finite limits and finite colimits) send short exact
sequences to short exact sequences (`ShortComplex.ShortExact.map_of_exact`) and so induce
additive maps of Grothendieck groups.

## Main definitions

* `AbelianK0 C` : the Grothendieck group of the abelian category `C`.
* `AbelianK0.of X` : the class `[X]` of an object.
* `AbelianK0.lift f hf` : the additive map induced by a function on objects that is additive on
  short exact sequences.
* `AbelianK0.map F` : the additive map `K⁰(C) →+ K⁰(D)` induced by an exact functor `F`.
* `AbelianK0.mapEquivOfEquivalence e` : the additive equivalence `K⁰(C) ≃+ K⁰(D)` induced by an
  equivalence `e : C ≌ D`.

## Main results

* `AbelianK0.of_eq_add_of_shortExact` : `[X₂] = [X₁] + [X₃]` for a short exact sequence.
* `AbelianK0.of_eq_of_iso`, `AbelianK0.of_zero`, `AbelianK0.of_biprod`.
* `AbelianK0.hom_ext` : additive maps out of `K⁰(C)` are determined on classes of objects.
* `AbelianK0.map_of`, `AbelianK0.map_id`, `AbelianK0.map_comp`, `AbelianK0.map_eq_of_iso`.
-/

universe v u v' u' v'' u''

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Limits ZeroObject

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The relations of the Grothendieck group: `[X₂] - [X₁] - [X₃]` for every short exact
sequence `0 → X₁ → X₂ → X₃ → 0` of `C`. -/
def AbelianK0.relations : Set (FreeAbelianGroup C) :=
  {x | ∃ S : ShortComplex C, S.ShortExact ∧
    x = FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃}

/-- The Grothendieck group `K⁰(C)` of an abelian category `C`: the free abelian group on the
objects of `C` modulo `[X₂] = [X₁] + [X₃]` for every short exact sequence
`0 → X₁ → X₂ → X₃ → 0`. It is a reducible quotient of `FreeAbelianGroup C`, so that its
group structure is the quotient group structure. -/
abbrev AbelianK0 : Type u :=
  FreeAbelianGroup C ⧸ AddSubgroup.closure (AbelianK0.relations C)

namespace AbelianK0

/-- The quotient map from the free abelian group on objects to the Grothendieck group. -/
def mk : FreeAbelianGroup C →+ AbelianK0 C :=
  QuotientAddGroup.mk' (AddSubgroup.closure (relations C))

variable {C}

/-- The class `[X]` of an object `X` in the Grothendieck group. -/
def of (X : C) : AbelianK0 C := mk C (FreeAbelianGroup.of X)

/-- `[X₂] = [X₁] + [X₃]` for a short exact sequence `0 → X₁ → X₂ → X₃ → 0`. -/
theorem of_eq_add_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    of S.X₂ = of S.X₁ + of S.X₃ := by
  have h : FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃ ∈
      AddSubgroup.closure (relations C) := AddSubgroup.subset_closure ⟨S, hS, rfl⟩
  have h' : mk C (FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ -
      FreeAbelianGroup.of S.X₃) = 0 := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h'
  exact h'

/-- The class of a zero object vanishes. -/
theorem of_zero {X : C} (hX : IsZero X) : of X = 0 := by
  let S : ShortComplex C := ShortComplex.mk (𝟙 X) (0 : X ⟶ X) (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero S (by dsimp [S]; infer_instance) hX).shortExact
  have h := of_eq_add_of_shortExact hS
  simpa [S] using h

/-- Isomorphic objects have the same class. -/
theorem of_eq_of_iso {X Y : C} (e : X ≅ Y) : of X = of Y := by
  let S : ShortComplex C := ShortComplex.mk e.hom (0 : Y ⟶ 0) (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero S (by dsimp [S]; infer_instance)
      (isZero_zero C)).shortExact
  have h := of_eq_add_of_shortExact hS
  rw [of_zero (X := S.X₃) (isZero_zero C), add_zero] at h
  exact h.symm

/-- The class of a biproduct is the sum of the classes. -/
theorem of_biprod (X Y : C) : of (X ⊞ Y) = of X + of Y :=
  of_eq_add_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

/-- Additive maps out of the Grothendieck group agree if they agree on classes of objects. -/
@[ext]
theorem hom_ext {A : Type*} [AddCommGroup A] {f g : AbelianK0 C →+ A}
    (h : ∀ X : C, f (of X) = g (of X)) : f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  exact FreeAbelianGroup.lift_ext _ _ h

/-- Every element of the Grothendieck group is the class of an element of the free abelian
group on objects. -/
theorem mk_surjective : Function.Surjective (mk C) :=
  QuotientAddGroup.mk'_surjective _

/-- Universal property: a function on objects with values in an abelian group that is additive
on short exact sequences induces an additive map out of the Grothendieck group. -/
def lift {A : Type*} [AddCommGroup A] (f : C → A)
    (hf : ∀ S : ShortComplex C, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃) :
    AbelianK0 C →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨S, hS, rfl⟩
    simp [FreeAbelianGroup.lift_apply_of, hf S hS]

/-- The lifted map sends `[X]` to `f X`. -/
@[simp]
theorem lift_of {A : Type*} [AddCommGroup A] (f : C → A)
    (hf : ∀ S : ShortComplex C, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃) (X : C) :
    lift f hf (of X) = f X := by
  simp [lift, of, mk]

section map

variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]

/-- The additive map `K⁰(C) →+ K⁰(D)`, `[X] ↦ [F X]`, induced by an exact functor `F`
(preserving finite limits and finite colimits). -/
def map (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    AbelianK0 C →+ AbelianK0 D :=
  lift (fun X => of (F.obj X)) fun _ hS => of_eq_add_of_shortExact (hS.map_of_exact F)

/-- `map F [X] = [F X]`. -/
@[simp]
theorem map_of (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : C) :
    map F (of X) = of (F.obj X) :=
  lift_of _ _ X

/-- The identity functor induces the identity of `K⁰(C)`. -/
theorem map_id : map (𝟭 C) = AddMonoidHom.id (AbelianK0 C) :=
  hom_ext fun X => by simp

/-- The map induced by a composite of exact functors is the composite of the induced maps. -/
theorem map_comp (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    map (F ⋙ G) = (map G).comp (map F) :=
  hom_ext fun X => by simp

/-- Naturally isomorphic exact functors induce the same map of Grothendieck groups. -/
theorem map_eq_of_iso {F G : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G) : map F = map G :=
  hom_ext fun X => by simpa using of_eq_of_iso (e.app X)

/-- An equivalence of abelian categories induces an additive equivalence of Grothendieck
groups, `[X] ↦ [e.functor X]`. -/
def mapEquivOfEquivalence (e : C ≌ D) : AbelianK0 C ≃+ AbelianK0 D :=
  AddMonoidHom.toAddEquiv (map e.functor) (map e.inverse)
    (by rw [← map_comp, map_eq_of_iso e.unitIso.symm, map_id])
    (by rw [← map_comp, map_eq_of_iso e.counitIso, map_id])

/-- The induced equivalence sends `[X]` to `[e.functor X]`. -/
@[simp]
theorem mapEquivOfEquivalence_of (e : C ≌ D) (X : C) :
    mapEquivOfEquivalence e (of X) = of (e.functor.obj X) :=
  map_of _ X

/-- The inverse equivalence sends `[Y]` to `[e.inverse Y]`. -/
@[simp]
theorem mapEquivOfEquivalence_symm_of (e : C ≌ D) (Y : D) :
    (mapEquivOfEquivalence e).symm (of Y) = of (e.inverse.obj Y) :=
  map_of _ Y

end map

end AbelianK0

end Categorification
