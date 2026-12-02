/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockQuotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Concatenation beside the window on Stendhal algebras

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. The concatenation of a
black block and the two-red window descends to horizontal juxtaposition on Stendhal algebras.
This supplies the compatibility of the algebra maps in the base change of the induced head
layers. The end-block idempotent already enforces red order after passage to Stendhal diagrams.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section EndCorner

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {ν ν₀ : Multiset I}

/-- The image of the window unit is the end idempotent. The out-of-order summands in the
KLR end idempotent vanish under the Stendhal projection. -/
theorem endStendhal_one_eq_endIdem :
    endStendhal Q Λ Λc ν ν₀ 1 = endIdem Q Λ Λc ν ν₀ := by
  change endStendhal Q Λ Λc ν ν₀ 1 =
    botMap k Q Λ Λc ℓ le_rfl ν ν₀ (KLRAlgebra.eSum _ (endSet ν ν₀))
  rw [endStendhal_one_eq_endBot, endBot_apply, endMapKLR_eq_sum, eSum_endSet, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => botMap_insertMap_redOrderedKLR Q Λ Λc s le_rfl

end EndCorner

section BlackBlock

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {γ η : Multiset I}

variable (Q Λ Λc γ η) in
/-- The quotient of the tensor product of the two KLR blocks onto the tensor product of their
Stendhal algebras, with the black block relabelled to the colours of the empty red sequence. -/
def windowFactorQuot :
    TensorKLR (stendhalQ Q Λc) (γ.map Sum.inl) (stendhalWeight 2 η) →ₐ[k]
      StendhalAlgebra k Q Λ γ ⊗[k] StendhalAlgebra k Q Λc η :=
  Algebra.TensorProduct.map
    ((topMap k Q Λ γ).comp (relabelHom (windowBlackRelabel Q Λ Λc γ))) (cupMap k Q Λc η)

theorem windowFactorQuot_surjective : Function.Surjective (windowFactorQuot Q Λ Λc γ η) :=
  Algebra.TensorProduct.map_surjective
    ((topMap k Q Λ γ).comp (relabelHom (windowBlackRelabel Q Λ Λc γ))) (cupMap k Q Λc η)
    ((stendhalOfKLR_surjective Q Λ γ).comp (relabelEquiv (windowBlackRelabel Q Λ Λc γ)).surjective)
    (stendhalOfKLR_surjective Q Λc η)

/-- Concatenation followed by the Stendhal quotient agrees with juxtaposition of the two
quotient blocks (Webster, arXiv:1309.3796v3, proof of Lemma 7.19, trace half). -/
theorem windowRelabel_concat_stendhal
    (d : TensorKLR (stendhalQ Q Λc) (γ.map Sum.inl) (stendhalWeight 2 η)) :
    windowQuot Q Λ Λc γ η
      (concatNonUnitalAlgHom (stendhalQ Q Λc) (γ.map Sum.inl) (stendhalWeight 2 η) d) =
      blockTensor Q Λ Λc γ η (windowFactorQuot Q Λ Λc γ η d) := by
  induction d using TensorProduct.inductionOn with
  | add d d' hd hd' => simp only [map_add, hd, hd']
  | tmul a b =>
    rw [windowQuot, AlgHom.comp_apply, concatNonUnitalAlgHom_apply, windowRelabel_concat,
      map_mul, ← prefixBot_apply,
      ← endBot_apply, windowFactorQuot, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
      blockTensor_tmul, endStendhal_cupMap, endStendhal_one_eq_endIdem, endBot_mul_endIdem]
    have hprefix : prefixStendhal Q Λ Λc γ η
        (topMap k Q Λ γ (relabelHom (windowBlackRelabel Q Λ Λc γ) a)) =
        prefixBot Q Λ Λc γ η (relabelHom (windowBlackRelabel Q Λ Λc γ) a) *
          prefixStendhal Q Λ Λc γ η 1 :=
      stendhalLift_topMap (redRelations_prefixBot Q Λ Λc) _
    have hend : prefixStendhal Q Λ Λc γ η 1 * endBot Q Λ Λc γ η b =
        endBot Q Λ Λc γ η b := by
      rw [← endIdem_mul_endBot Q Λ Λc b, ← mul_assoc, prefixStendhal_one_mul_endIdem]
    rw [hprefix, mul_assoc, hend]

end BlackBlock

end Categorification.Stendhal.CupCap
