/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockConcat

/-!
# The Stendhal quotient of the window with a black block

In the head-strand layers used for the trace half of Webster, arXiv:1309.3796v3, §7.3,
Lemma 7.19, the window with a black block on its left carries the labels of the two red
strands in the window. Reading these labels as `plusLabels Λ Λc 0 le_rfl` gives the same
Stendhal quotient since `plusLabels Λ Λc 0 le_rfl = Λc`. In particular `windowQuot` is a
surjection and its kernel is the kernel of the Stendhal quotient on the original labels.
This supplies the kernel premise for base change of an induced head-strand layer.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin 0 → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ)
  (γ η : Multiset I)

/-- The quotient from the KLR algebra of a black block and the window to the Stendhal algebra
with both blocks, read with the labels of the enlarged list. -/
def windowQuot :
    KLRAlgebra k (stendhalQ Q Λc) (γ.map Sum.inl + stendhalWeight 2 η) →ₐ[k]
      StendhalAlgebra k Q (plusLabels Λ Λc 0 le_rfl) (γ + η) :=
  (stendhalOfKLR Q (plusLabels Λ Λc 0 le_rfl) (γ + η)).comp
    (relabelHom (windowRelabel Q Λ Λc γ η))

theorem windowQuot_surjective : Function.Surjective (windowQuot Q Λ Λc γ η) :=
  (stendhalOfKLR_surjective Q (plusLabels Λ Λc 0 le_rfl) (γ + η)).comp
    (relabelEquiv (windowRelabel Q Λ Λc γ η)).surjective

private theorem stendhalOfKLR_relabel_of_labels_eq {Λ₁ Λ₂ : Fin 2 → I →₀ ℕ}
    (hΛ : Λ₂ = Λ₁) (hQ : ∀ a b, a ≠ b → stendhalQ Q Λ₂ a b = stendhalQ Q Λ₁ a b)
    {μ : Multiset (I ⊕ Fin 2)} {ν : Multiset I} (hμ : μ = stendhalWeight 2 ν)
    (a : KLRAlgebra k (stendhalQ Q Λ₁) μ) :
    stendhalOfKLR Q Λ₂ ν (relabelHom ((SeqRelabel.ofParams hQ μ).castRight hμ) a) = 0 ↔
      stendhalOfKLR Q Λ₁ ν (castAlg (stendhalQ Q Λ₁) hμ a) = 0 := by
  subst Λ₂
  rw [relabelHom_castRight, relabelHom_ofParams_self]

/-- Reading the enlarged labels leaves the kernel of the Stendhal quotient unchanged. -/
theorem windowQuot_eq_zero_iff
    (a : KLRAlgebra k (stendhalQ Q Λc) (γ.map Sum.inl + stendhalWeight 2 η)) :
    windowQuot Q Λ Λc γ η a = 0 ↔
      stendhalOfKLR Q Λc (γ + η) (castAlg (stendhalQ Q Λc) (windowWeight_eq γ η) a) = 0 :=
  stendhalOfKLR_relabel_of_labels_eq Q (plusLabels_zero_eq Λ Λc)
    (stendhalQ_plusLabels_zero (Q := Q) (Λ := Λ)) (windowWeight_eq γ η) a

end Categorification.Stendhal.CupCap
