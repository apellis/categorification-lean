/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowTop
import Categorification.Algebra.EndCornerPartOrthSum

/-!
# The window part of `S_+(X)` splits over the loadings of `λ`

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half: the window algebra `W` acts
on `S_+(X)` through the window action `x ↦ ∑_s ι_s(x)` (`windowAct_eq_sum`), and the diagrams
`ι_s(x)` on the windows at different loadings `s` are orthogonal
(`insertMap_midPos_mul_of_ne`). So the part `e · S_+(X)` cut out by the reflected unit of the
maximum `e = ∑_s ι_s(1_{red-ordered})` is the product over `s` of the corners
`e'_s S_+(X)` of `plusWindowCorner_devissage`, as `W`-modules (`plusWindowSplitEquiv`). This is
the splitting step between the adjunction `reflectedCapHomEquiv` and the dévissage on each `s`.

## Main definitions

* `Stendhal.CupCap.windowSumEnd`, `Stendhal.CupCap.plusWindowSplitEquiv`.

## Main results

* `Stendhal.CupCap.windowSumEnd_eq_sum`, `Stendhal.CupCap.windowHomAt_orth`,
  `Stendhal.CupCap.windowEndAt_orth`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Rc" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)

variable (X : Type) [AddCommGroup X] [Module k X] [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "PA" => plusActionCast j hj Q Λ Λc θ γ ν₀ X hQ
set_option hygiene false in
local notation "WE" => windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ

/-- **The window action on `S_+(X)`**, `g ↦ ∑_s ι_s(g)`, a non-unital ring map. -/
def windowSumEnd : Rc →ₙ+* Module.End k (PlusStandard Q Λ Λc j hj θ ν₀ γ X hQ) where
  toFun g := PA (windowAct j hj Q Λ Λc (θ + γ) ν₀ g)
  map_mul' g h := (congrArg PA (windowAct_mul g h)).trans (map_mul PA _ _)
  map_zero' := (congrArg PA windowAct_zero).trans (map_zero PA)
  map_add' g h := (congrArg PA (windowAct_add g h)).trans (map_add PA _ _)

set_option hygiene false in
local notation "WS" => windowSumEnd (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ

theorem windowSumEnd_apply (g : Rc) :
    WS g = PA (windowAct j hj Q Λ Λc (θ + γ) ν₀ g) :=
  rfl

/-- **The window action is the sum of the windows at the loadings `s`.** -/
theorem windowSumEnd_eq_sum (g : Rc) :
    WS g = ∑ s : Seq (stendhalWeight ℓ (θ + γ)), WE s g :=
  (congrArg PA (windowAct_eq_sum g)).trans (map_sum PA _ _)

/-- The windows at different loadings are orthogonal in `T^{λ⁺}`. -/
theorem windowHomAt_orth {s s' : Seq (stendhalWeight ℓ (θ + γ))} (h : s ≠ s') (g g' : Rc) :
    windowHomAt j hj Q Λ Λc θ γ ν₀ s g * windowHomAt j hj Q Λ Λc θ γ ν₀ s' g' = 0 := by
  rw [windowHomAt_apply, windowHomAt_apply]
  have h0 := insertMap_midPos_mul_of_ne (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) h g g'
  simp only [tensorOfKLR, ← map_mul, h0, map_zero]

/-- **The windows at different loadings are orthogonal.** -/
theorem windowEndAt_orth {s s' : Seq (stendhalWeight ℓ (θ + γ))} (h : s ≠ s') (g g' : Rc) :
    WE s g * WE s' g' = 0 :=
  (map_mul PA (windowHomAt j hj Q Λ Λc θ γ ν₀ s g)
      (windowHomAt j hj Q Λ Λc θ γ ν₀ s' g')).symm.trans
    ((congrArg PA (windowHomAt_orth h g g')).trans (map_zero PA))

theorem windowSumEnd_comm (g : Rc) :
    WS (redOrderedKLR k Q Λc ν₀) * WS g =
      WS g * WS (redOrderedKLR k Q Λc ν₀) :=
  (map_mul (WS) _ _).symm.trans
    ((congrArg PA (windowAct_redOrdered_mul_comm g)).trans (map_mul (WS) _ _))

theorem windowSumEnd_one_mul :
    WS 1 * WS (redOrderedKLR k Q Λc ν₀) =
      WS (redOrderedKLR k Q Λc ν₀) :=
  (map_mul (WS) _ _).symm.trans (congrArg (WS) (one_mul _))

set_option hygiene false in
local notation "WSc" => windowSumEnd_comm (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ
set_option hygiene false in
local notation "WS1" => windowSumEnd_one_mul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ
set_option hygiene false in
local notation "WSs" => windowSumEnd_eq_sum (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ
set_option hygiene false in
local notation "PSE" => plusWindowSplitEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ

/-- **The window part of `S_+(X)` is the product of the corners `e'_s S_+(X)`** (Webster v3,
Lemma 7.19, trace half): `e · S_+(X) ≃ ∏_s e'_s S_+(X)` as `W`-modules, where
`e = ∑_s ι_s(1_{red-ordered})` and `e'_s = ι_s(1_{red-ordered})`; the map is
`x ↦ (e'_s x)_s`. -/
def plusWindowSplitEquiv :
    EndCornerPart (WS) (WS (redOrderedKLR k Q Λc ν₀))
        (WSc) (WS1) ≃ₗ[Rc]
      ∀ s : Seq (stendhalWeight ℓ (θ + γ)),
        EndCornerPart (WE s) (WE s (redOrderedKLR k Q Λc ν₀))
          (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s) :=
  EndCornerPart.orthPiEquiv (WS) (fun s => WE s) (redOrderedKLR k Q Λc ν₀)
    (WSs) (fun _ _ h g g' => windowEndAt_orth X hQ h g g')
    (redOrderedKLR_mul_self (k := k) (Q := Q) (Λc := Λc) (ν₀ := ν₀))
    (WSc) (WS1)
    (fun s => windowEndAt_comm X hQ s) (fun s => windowEndAt_one_mul X hQ s)

theorem plusWindowSplitEquiv_apply_val
    (x : EndCornerPart (WS) (WS (redOrderedKLR k Q Λc ν₀))
      (WSc) (WS1))
    (s : Seq (stendhalWeight ℓ (θ + γ))) :
    ((PSE) x s).val = WE s (redOrderedKLR k Q Λc ν₀) x.val :=
  rfl

end Categorification.Stendhal.CupCap
