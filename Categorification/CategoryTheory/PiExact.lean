/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.CategoryTheory.PiAbelian

/-!
# Limits in products of categories are detected componentwise

A cone over `F : J ⥤ ∀ i, C i` is a limit cone as soon as each of its components is
(`Pi.isLimitOfIsLimitConeCompEval`), so a functor into a product preserves (finite) limits
when each of its components does (`Pi.preservesFiniteLimits_of_eval`); dually for colimits.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CategoryTheory.Pi

universe w v u

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

variable {J : Type*} [Category* J] {F : J ⥤ ∀ i, C i}

/-- A cone over `F : J ⥤ ∀ i, C i` whose components are limit cones is a limit cone. -/
def isLimitOfIsLimitConeCompEval (c : Cone F) (P : ∀ i, IsLimit (coneCompEval c i)) :
    IsLimit c :=
  IsLimit.ofIsoLimit (coneOfConeEvalIsLimit P) (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)

/-- A cocone over `F : J ⥤ ∀ i, C i` whose components are colimit cocones is a colimit
cocone. -/
def isColimitOfIsColimitCoconeCompEval (c : Cocone F)
    (P : ∀ i, IsColimit (coconeCompEval c i)) : IsColimit c :=
  IsColimit.ofIsoColimit (coconeOfCoconeEvalIsColimit P) (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)

variable {D : Type*} [Category* D] (G : D ⥤ ∀ i, C i)

/-- A functor into a product preserves a limit if each of its components does. -/
lemma preservesLimit_of_eval (K : J ⥤ D) [∀ i, PreservesLimit K (G ⋙ eval C i)] :
    PreservesLimit K G :=
  ⟨fun {_} hc => ⟨isLimitOfIsLimitConeCompEval _ fun i =>
    (isLimitOfPreserves (G ⋙ eval C i) hc)⟩⟩

/-- A functor into a product preserves a colimit if each of its components does. -/
lemma preservesColimit_of_eval (K : J ⥤ D) [∀ i, PreservesColimit K (G ⋙ eval C i)] :
    PreservesColimit K G :=
  ⟨fun {_} hc => ⟨isColimitOfIsColimitCoconeCompEval _ fun i =>
    (isColimitOfPreserves (G ⋙ eval C i) hc)⟩⟩

/-- A functor into a product preserves finite limits if each of its components does. -/
lemma preservesFiniteLimits_of_eval [∀ i, PreservesFiniteLimits (G ⋙ eval C i)] :
    PreservesFiniteLimits G :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesLimit_of_eval G K⟩⟩

/-- A functor into a product preserves finite colimits if each of its components does. -/
lemma preservesFiniteColimits_of_eval [∀ i, PreservesFiniteColimits (G ⋙ eval C i)] :
    PreservesFiniteColimits G :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesColimit_of_eval G K⟩⟩

end CategoryTheory.Pi
