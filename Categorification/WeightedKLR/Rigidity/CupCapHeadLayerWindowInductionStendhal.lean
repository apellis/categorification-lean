/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerWindowInduction
import Categorification.KLR.ReindexCompose
import Categorification.WeightedKLR.Rigidity.CupCapWindowFactorDescent
import Categorification.Algebra.ExtVanishingClosed

/-!
# Window induction over the Stendhal algebra with the original labels

`subsingleton_ext_windowInd` reads the two red labels of the window through the enlarged label
list `plusLabels Λ Λc 0 le_rfl`, which equals `Λc` but not definitionally. This file states the
result over `StendhalAlgebra k Q Λc (γ + η)` with the cap coefficients over the same labels, for
any coefficient module whose induced module carries an action of that algebra through the
quotient map (`allExtVanish_windowInd_of_stendhalAction`). The action of the
factor algebra on the coefficients descends automatically (`windowFactorKer_smul_of_indKilled`).

This is the form used for the head-strand layers in the trace half of Webster,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type}
  {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ} {γ η : Multiset I}

set_option hygiene false in
local notation "S" => stendhalQ Q Λc
set_option hygiene false in
local notation "D" => TensorKLR S (Multiset.map Sum.inl γ) (stendhalWeight 2 η)
set_option hygiene false in
local notation "B" => StendhalAlgebra k Q Λ γ ⊗[k] StendhalAlgebra k Q Λc η
set_option hygiene false in
local notation "J" => Ind S (Multiset.map Sum.inl γ) (stendhalWeight 2 η)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k S (Multiset.map Sum.inl γ + stendhalWeight 2 η)
set_option hygiene false in
local notation "Λp" => plusLabels Λ Λc 0 le_rfl

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  (N : Type) [AddCommGroup N] [Module k N] [Module B N]
  [IsScalarTower k B N] (hQ : KLRSymm Q) [Module D N] [IsScalarTower k D N]
  (hN : ∀ (d : D) (n : N), windowFactorQuot Q Λ Λc γ η d • n = d • n)

include hN hQ in
private theorem allExtVanish_windowInd_of_smul (hγ : γ ≠ 0)
    (hQ' : ∀ a b, a ≠ b → stendhalQ Q Λp a b = stendhalQ Q Λc a b)
    (L'' : Type) [AddCommGroup L''] [Module (TensorProductAlgebra k Q Λp (γ + η)) L'']
    (hL'' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L''), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λp (γ + η) (cupMap k Q Λp (γ + η) (e w)) • v = 0)
    (M : Module (StendhalAlgebra k Q Λp (γ + η)) (J N))
    (hM : ∀ (a : Rw) (x : J N), stendhalOfKLR Q Λp (γ + η)
      (relabelHom ((SeqRelabel.ofParams hQ' _).castRight (windowWeight_eq γ η)) a) • x = a • x) :
    AllExtVanish (StendhalAlgebra k Q Λp (γ + η)) (WindowCoef Q Λp (γ + η) L'') (J N) := by
  have hMW : M = windowIndModule N hN hQ := by
    ext c x
    obtain ⟨a, rfl⟩ := windowQuot_surjective Q Λ Λc γ η c
    refine (hM a x).trans ?_
    exact (moduleOfKerKilled_smul _ _ _ _ a x).symm
  subst hMW
  exact fun n => subsingleton_ext_windowInd N hQ hN hγ hL'' n

include hN hQ in
private theorem allExtVanish_windowInd_stendhal (hγ : γ ≠ 0)
    {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc (γ + η)) L']
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λc (γ + η) (cupMap k Q Λc (γ + η) (e w)) • v = 0)
    [M : Module (StendhalAlgebra k Q Λc (γ + η)) (J N)]
    (hM : ∀ (a : Rw) (x : J N),
      stendhalOfKLR Q Λc (γ + η) (castAlg S (windowWeight_eq γ η) a) • x = a • x) :
    AllExtVanish (StendhalAlgebra k Q Λc (γ + η)) (WindowCoef Q Λc (γ + η) L') (J N) := by
  have H := fun hQ' (L'' : Type) [AddCommGroup L'']
    [Module (TensorProductAlgebra k Q (plusLabels Λ Λc 0 le_rfl) (γ + η)) L''] hL'' M hM =>
    allExtVanish_windowInd_of_smul N hQ hN hγ hQ' L'' hL'' M hM
  generalize hΛ : plusLabels Λ Λc 0 le_rfl = Λ' at H
  rw [plusLabels_zero_eq] at hΛ
  subst hΛ
  refine H (fun _ _ _ => rfl) L' hL' M fun a x => ?_
  rw [relabelHom_castRight, relabelHom_ofParams_self]
  exact hM a x


omit [Module B N] [IsScalarTower k B N] in
include hQ in
/-- **All Ext groups from the cap coefficients to an induced window term with a nonempty left
black block vanish over the Stendhal algebra of the window** (Webster, arXiv:1309.3796v3, §7.3, proof of
Lemma 7.19, trace half), for any coefficient module whose induced module is a module over the
Stendhal algebra through the quotient map. -/
theorem allExtVanish_windowInd_of_stendhalAction (hγ : γ ≠ 0)
    {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc (γ + η)) L']
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λc (γ + η) (cupMap k Q Λc (γ + η) (e w)) • v = 0)
    [M : Module (StendhalAlgebra k Q Λc (γ + η)) (J N)]
    (hM : ∀ (a : Rw) (x : J N),
      stendhalOfKLR Q Λc (γ + η) (castAlg S (windowWeight_eq γ η) a) • x = a • x) :
    AllExtVanish (StendhalAlgebra k Q Λc (γ + η)) (WindowCoef Q Λc (γ + η) L') (J N) := by
  let Λ0 : Fin 0 → I →₀ ℕ := Fin.elim0
  have hJ : ∀ a : Rw, windowQuot Q Λ0 Λc γ η a = 0 → ∀ x : J N, a • x = 0 := fun a ha x => by
    rw [← hM, (windowQuot_eq_zero_iff Q Λ0 Λc γ η a).1 ha]
    exact zero_smul (StendhalAlgebra k Q Λc (γ + η)) x
  let _ := windowFactorModule_of_indKilled (Λ := Λ0) N hQ hJ
  have _ := windowFactorModule_of_indKilled_isScalarTower (Λ := Λ0) N hQ hJ
  exact allExtVanish_windowInd_stendhal (Λ := Λ0) N hQ
    (windowFactorModule_of_indKilled_smul (Λ := Λ0) N hQ hJ) hγ hL' hM

end Categorification.Stendhal.CupCap
