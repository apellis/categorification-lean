/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapReflectedCapAdjunction
import Categorification.WeightedKLR.RedStrands.StendhalQuotientRightOrthogonal

/-!
# Right orthogonality to the cap coefficients over the window algebra

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. The coefficient module `L'`
of the cap is a left `T^{μ μ*}`-module, and the KLR algebra `W` of the strands at the maximum
acts on it through `W → T̃^{μ μ*} → T^{μ μ*}` (`WindowCoef`). So `WindowCoef L'` is a
`T̃^{μ μ*}`-module whose `W`-action is pulled back along `stendhalOfKLR`
(`stendhalOfKLR_smul_windowCoef`), and right orthogonality over `T̃^{μ μ*}` of a `T̃`-module
pulled back to `W` gives right orthogonality over `W`
(`isRightOrthogonal_windowCoef_of_stendhal`, from `isRightOrthogonal_klr_of_stendhal`). This is
the form in which (IC) over `T̃` enters the coinduced-layer statement `hlay`, which is over `W`.

The support hypothesis on `L'` (the loadings at the maximum not of the form `μ ⋯ μ*` act by
zero, the hypothesis of `capCoef_support`) says that every idempotent `e(w)` with the last
strand of `w` not the red `μ*` kills `WindowCoef L'` (`e_smul_windowCoef_of_last_ne`). In
particular so does every idempotent whose last strand is black: this is the condition `e_R L = 0`
of (IC′) for a black block on the right of the window (step (B-f) of Claim B).

## Main results

* `Stendhal.CupCap.stendhalOfKLR_smul_windowCoef`,
  `Stendhal.CupCap.isRightOrthogonal_windowCoef_of_stendhal`,
  `Stendhal.CupCap.e_smul_windowCoef_of_last_ne`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {Λc : Fin 2 → I →₀ ℕ} {ν₀ : Multiset I}

set_option hygiene false in
local notation "Rc" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Tc" => StendhalAlgebra k Q Λc ν₀

variable {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc ν₀) L']

/-- `L'` as a module over `T̃^{μ μ*}`, through the quotient `T̃ → T`. -/
instance : Module Tc (WindowCoef Q Λc ν₀ L') :=
  Module.compHom L' (TensorProductAlgebra.mk Q Λc ν₀).toRingHom

/-- **The window acts on `WindowCoef L'` through `T̃^{μ μ*}`.** -/
theorem stendhalOfKLR_smul_windowCoef (a : Rc) (v : WindowCoef Q Λc ν₀ L') :
    stendhalOfKLR Q Λc ν₀ a • v = a • v :=
  rfl

/-- **Right orthogonality to `L'` over the window algebra from right orthogonality over
`T̃^{μ μ*}`** (Webster v3, proof of Lemma 7.19, trace half): for a `T̃^{μ μ*}`-module `G` on
which the window acts through `stendhalOfKLR` (`hG`). -/
theorem isRightOrthogonal_windowCoef_of_stendhal {G : Type} [AddCommGroup G] [Module Rc G]
    [Module Tc G] (hG : ∀ (a : Rc) (y : G), stendhalOfKLR Q Λc ν₀ a • y = a • y)
    (h : IsRightOrthogonal Tc (WindowCoef Q Λc ν₀ L') G) :
    IsRightOrthogonal Rc (WindowCoef Q Λc ν₀ L') G :=
  isRightOrthogonal_klr_of_stendhal stendhalOfKLR_smul_windowCoef hG h

/-- **(B-f): idempotents not ending in `μ*` kill the cap coefficients.** Under the support
hypothesis of `capCoef_support` on `L'`, `e(w)` acts by zero on `WindowCoef L'` whenever the last
strand of `w` is not the red `μ*` (for instance when it is black). -/
theorem e_smul_windowCoef_of_last_ne
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
    (w : Seq (stendhalWeight 2 ν₀))
    (hw : w.lbl ⟨Multiset.card (stendhalWeight 2 ν₀) - 1,
      Nat.sub_lt (lt_of_lt_of_le (by norm_num) (two_le_card_stendhalWeight ν₀)) one_pos⟩ ≠
        .inr 1)
    (v : WindowCoef Q Λc ν₀ L') : (KLRAlgebra.e w : Rc) • v = 0 :=
  hL' w v fun h => hw h.2

end Categorification.Stendhal.CupCap
