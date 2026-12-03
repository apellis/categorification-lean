/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.LastRedShuffleModule
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockConcatStendhal
import Categorification.Algebra.CornerInducedBaseChange

/-!
# Descending the coefficient of an induced window term

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, induction
from a left black block and a two-red window is identified on individual Mackey
terms. If the induced term is killed by the Stendhal ideal, the coefficient
already descends to the tensor product of the two Stendhal factors. The
identity-shuffle inclusion detects this action on the coefficient.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {γ η : Multiset I}

set_option hygiene false in
local notation "S" => stendhalQ Q Λc
set_option hygiene false in
local notation "νb" => Multiset.map (Sum.inl : I → I ⊕ Fin 2) γ
set_option hygiene false in
local notation "νw" => stendhalWeight 2 η
set_option hygiene false in
local notation "Rw" => KLRAlgebra k S (νb + νw)
set_option hygiene false in
local notation "D" => TensorKLR S νb νw
set_option hygiene false in
local notation "B" => StendhalAlgebra k Q Λ γ ⊗[k] StendhalAlgebra k Q Λc η
set_option hygiene false in
local notation "J" => Ind S νb νw

private abbrev windowFactorSemiring : Semiring B := Ring.toSemiring

attribute [local instance high] windowFactorSemiring

private def windowFactorRingHom (Q : I → I → MvPolynomial (Fin 2) k)
    (Λ : Fin 0 → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ) (γ η : Multiset I) : D →+* B :=
  (windowFactorQuot Q Λ Λc γ η).toRingHom

private theorem windowFactorRingHom_surjective :
    Function.Surjective (windowFactorRingHom Q Λ Λc γ η) :=
  windowFactorQuot_surjective (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η)

variable (N : Type) [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]
  (hQ : KLRSymm Q)

private abbrev windowIndKilled : Prop :=
  ∀ (a : Rw), windowQuot Q Λ Λc γ η a = 0 → ∀ x : J N, a • x = 0

set_option hygiene false in
local notation "IndKilled" => windowIndKilled (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N

include hQ in
/-- The Stendhal kernel on an induced window term annihilates the identity-shuffle
copy of its coefficient through juxtaposition. This gives coefficient descent for the
window terms in Webster v3, proof of Lemma 7.19, trace half. -/
theorem windowFactorKer_smul_of_indKilled (hJ : IndKilled)
    (d : D) (hd : windowFactorQuot Q Λ Λc γ η d = 0) (n : N) : d • n = 0 := by
  have hconcat : windowQuot Q Λ Λc γ η (concat S νb νw d) = 0 := by
    rw [← concatNonUnitalAlgHom_apply, windowRelabel_concat_stendhal, hd, map_zero]
  apply indShuffleUnit_injective (Q := S) (ν := νb) (ν' := νw)
    (stendhalQ_symm (Q := Q) (Λ := Λc) hQ) N
  rw [← concat_smul_indShuffleUnit (Q := S) (ν := νb) (ν' := νw) N d n, hJ _ hconcat]
  change (0 : J N) = indShuffleUnitLinear (Q := S) (ν := νb) (ν' := νw) N 0
  exact (map_zero _).symm

private theorem windowFactorRingHom_ker_smul (hSymm : KLRSymm Q) (hJ : IndKilled) :
    ∀ d : D, windowFactorRingHom Q Λ Λc γ η d = 0 → ∀ n : N, d • n = 0 :=
  windowFactorKer_smul_of_indKilled N hSymm hJ

/-- The coefficient action of the descended induced window term. -/
abbrev windowFactorModule_of_indKilled (hSymm : KLRSymm Q) (hJ : IndKilled) : Module B N :=
  moduleOfKerKilled (R := D) (Rb := B) (windowFactorRingHom Q Λ Λc γ η)
    windowFactorRingHom_surjective N
    (windowFactorRingHom_ker_smul N hSymm hJ)

/-- The descended action restricts along the window factor quotient to the given action. -/
theorem windowFactorModule_of_indKilled_smul (hJ : IndKilled) (d : D) (n : N) :
    (windowFactorModule_of_indKilled N hQ hJ).toSMul.smul
      (windowFactorQuot Q Λ Λc γ η d) n = d • n :=
  endOfKerAnnihilates_apply (R := D) (Rb := B) (windowFactorRingHom Q Λ Λc γ η)
    windowFactorRingHom_surjective N
    (windowFactorRingHom_ker_smul N hQ hJ) d n

/-- The descended factor action retains the ground-ring scalar tower. -/
theorem windowFactorModule_of_indKilled_isScalarTower (hJ : IndKilled) :
    let _ := windowFactorModule_of_indKilled N hQ hJ
    IsScalarTower k B N := by
  let _ := windowFactorModule_of_indKilled N hQ hJ
  refine ⟨fun c b n => ?_⟩
  obtain ⟨d, rfl⟩ := windowFactorQuot_surjective (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) b
  let q := windowFactorQuot Q Λ Λc γ η
  have hmap : q (c • d) = c • q d := q.toLinearMap.map_smul c d
  calc
    (c • q d) • n = q (c • d) • n := congrArg (fun b : B => b • n) hmap.symm
    _ = (c • d) • n := windowFactorModule_of_indKilled_smul N hQ hJ (c • d) n
    _ = c • (d • n) := smul_assoc c d n
    _ = c • (q d • n) := congrArg (fun x : N => c • x)
      (windowFactorModule_of_indKilled_smul N hQ hJ d n).symm

end Categorification.Stendhal.CupCap
