/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The coproduct hypothesis for the S-move

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof
of Proposition 7.22, step (b): the extension of `S ≅ 𝟭` from the compact generator to the whole
unbounded derived category.

The S-move is a composite `S = T₂ ∘ K₁`, where `K₁` is a coevaluation functor (a derived tensor
product, coproduct preserving) and `T₂` is a quantum trace functor, the right adjoint of the
coevaluation functor `K₂` at the adjacent slot. On the unbounded derived category `T₂` is not a
derived tensor product when the cap label is not minuscule (its coefficient is not perfect as a
right module; Webster's own example in §8.2), so the printed step "`S` is determined by its
value on `P_∅`" needs an input that Webster does not supply. The current proof takes as a
**route hypothesis** that `S` preserves coproducts (`PreservesCoproductsSMove`).

## Main definitions

* `PreservesCoproductsSMove`: the route hypothesis.
* `preservesCoproductsSMove_of_right`: it holds when `T₂` preserves coproducts.
-/

noncomputable section

namespace Categorification.Stendhal.SMove

open CategoryTheory Limits

universe v v' u u'

section Hypothesis

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- **Route hypothesis of the current proof of Webster, arXiv:1309.3796v3, Proposition 7.22 (b)**:
the S-move `S = T₂ ∘ K₁` preserves coproducts (indexed by types of the universe of morphisms of
`C`). Here `K₁` is the coevaluation functor at one slot and `T₂` the quantum trace functor
(right adjoint of the coevaluation at the adjacent slot, followed by Webster's shift) on the
unbounded derived categories.

This is not a statement of the source: Webster works in a category of graded modules bounded
in the grading, where it is not needed. On the unbounded derived category `T₂` alone does not
preserve coproducts for a non-minuscule cap label, and whether the composite does is not
known; this hypothesis is a route hypothesis of the current proof, and its removal is tracked
by a roadmap item (Webster §7, Prop 7.22 (b): remove `PreservesCoproductsSMove`). -/
def PreservesCoproductsSMove (K₁ : C ⥤ D) (T₂ : D ⥤ C) : Prop :=
  ∀ J : Type v, PreservesColimitsOfShape (Discrete J) (K₁ ⋙ T₂)

/-- If the quantum trace functor `T₂` preserves coproducts, so does the S-move, since the
coevaluation functor `K₁` does. -/
theorem preservesCoproductsSMove_of_right {K₁ : C ⥤ D} {T₂ : D ⥤ C}
    [∀ J : Type v, PreservesColimitsOfShape (Discrete J) K₁]
    (hT : ∀ J : Type v, PreservesColimitsOfShape (Discrete J) T₂) :
    PreservesCoproductsSMove K₁ T₂ := fun J =>
  have := hT J
  inferInstance

end Hypothesis

end Categorification.Stendhal.SMove
