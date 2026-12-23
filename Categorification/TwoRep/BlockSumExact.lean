/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.CategoryTheory.PiExact
import Categorification.TwoRep.BlockSum

/-!
# Exactness of block restriction

Block restriction `blockRes s R` (`N ↦ (a ↦ R (N (s a)))`) preserves finite limits and finite
colimits when each `R a d h` does, since limits in a product are computed componentwise.
-/

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Limits

variable {A Dd : Type*} (s : A → Dd)
  {C : A → Type*} [∀ a, Category (C a)] {D : Dd → Type*} [∀ d, Category (D d)]
  (R : ∀ (a : A) (d : Dd), s a = d → D d ⥤ C a)

/-- **Block restriction is left exact** when its blocks are. -/
instance instPreservesFiniteLimitsBlockRes [∀ d, HasFiniteLimits (D d)]
    [∀ a d h, PreservesFiniteLimits (R a d h)] : PreservesFiniteLimits (blockRes s R) := by
  have : ∀ d, PreservesFiniteLimits (Pi.eval D d) := fun _ => ⟨fun _ _ _ => ⟨inferInstance⟩⟩
  have : ∀ a, PreservesFiniteLimits (blockRes s R ⋙ Pi.eval C a) := fun a =>
    inferInstanceAs (PreservesFiniteLimits (Pi.eval D (s a) ⋙ R a (s a) rfl))
  exact Pi.preservesFiniteLimits_of_eval _

/-- **Block restriction is right exact** when its blocks are. -/
instance instPreservesFiniteColimitsBlockRes [∀ d, HasFiniteColimits (D d)]
    [∀ a d h, PreservesFiniteColimits (R a d h)] : PreservesFiniteColimits (blockRes s R) := by
  have : ∀ d, PreservesFiniteColimits (Pi.eval D d) := fun _ => ⟨fun _ _ _ => ⟨inferInstance⟩⟩
  have : ∀ a, PreservesFiniteColimits (blockRes s R ⋙ Pi.eval C a) := fun a =>
    inferInstanceAs (PreservesFiniteColimits (Pi.eval D (s a) ⋙ R a (s a) rfl))
  exact Pi.preservesFiniteColimits_of_eval _

end Categorification.TwoRep
