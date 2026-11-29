/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721TraceCyclicTwoMixed

/-!
# The twisted trace identity of two composite `Res ⊣ Ind` adjunctions transports

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31,
transported along the repaired Lemma 4.29, as used in §7.3, proof of Proposition 7.21, for the
crossing of two strands of different colours. Let `φ₂ ∘ φ₁` and `ψ₂ ∘ ψ₁` be two factorizations
of maps `A₀ → A₂` of non-unital rings, and `φ'`, `ψ'` factorizations of maps `A₀' → A₂'`
intertwined with them by ring isomorphisms `a₀, a₁, b₁, a₂`. The hypothesis of
`CupCap.conjugateEquiv_twisted_eq_of_trace`,
`τ^φ₁₂(c w) = τ^ψ₁₂(w φ₂(φ₁(1)) c' ψ₂(ψ₁(1)))`, holds for the adjunctions transported from
adjunctions along the primed maps once it holds there for `a₂ c`, `a₂ c'`
(`CupCap.resIndTrace₂_transport_twisted`). For `φ = ψ` and `c = c'` this is
`CupCap.resIndTrace₂_transport_cyclic`.

## Main results

* `CupCap.resIndTrace₂_transport_twisted`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory MulOpposite InductionAlong

section TransportTwisted

variable {A₀ A₁ B₁ A₂ A₀' A₁' B₁' A₂' : Type} [Ring A₀] [Ring A₁] [Ring B₁] [Ring A₂] [Ring A₀']
  [Ring A₁'] [Ring B₁'] [Ring A₂'] {φ₁ : A₀ →ₙ+* A₁} {φ₂ : A₁ →ₙ+* A₂} {ψ₁ : A₀ →ₙ+* B₁}
  {ψ₂ : B₁ →ₙ+* A₂} {φ₁' : A₀' →ₙ+* A₁'} {φ₂' : A₁' →ₙ+* A₂'} {ψ₁' : A₀' →ₙ+* B₁'}
  {ψ₂' : B₁' →ₙ+* A₂'}
  (a₀ : A₀ ≃+* A₀') (a₁ : A₁ ≃+* A₁') (b₁ : B₁ ≃+* B₁') (a₂ : A₂ ≃+* A₂')
  (hac₁ : ∀ t, φ₁' (a₀ t) = a₁ (φ₁ t)) (hac₂ : ∀ t, φ₂' (a₁ t) = a₂ (φ₂ t))
  (hbc₁ : ∀ t, ψ₁' (a₀ t) = b₁ (ψ₁ t)) (hbc₂ : ∀ t, ψ₂' (b₁ t) = a₂ (ψ₂ t))
  (adj₁' : resFunctor.{0, 0} φ₁' ⊣ InductionAlong.functor.{0, 0} φ₁')
  (adj₂' : resFunctor.{0, 0} φ₂' ⊣ InductionAlong.functor.{0, 0} φ₂')
  (bdj₁' : resFunctor.{0, 0} ψ₁' ⊣ InductionAlong.functor.{0, 0} ψ₁')
  (bdj₂' : resFunctor.{0, 0} ψ₂' ⊣ InductionAlong.functor.{0, 0} ψ₂')

include hac₁ hac₂ in
/-- The image of an element fixed by `φ₂(φ₁(1))` on the left is fixed by `φ₂'(φ₁'(1))`. -/
theorem transport_fixed_left {c : A₂} (hcl : φ₂ (φ₁ 1) * c = c) :
    φ₂' (φ₁' 1) * a₂ c = a₂ c := by
  rw [← map_one a₀, hac₁, hac₂, ← map_mul, hcl]

include hbc₁ hbc₂ in
/-- The transport along `a₁, a₂` of a generator fixed by `ψ₂(ψ₁(1))` is fixed by `ψ₂'(ψ₁'(1))`.
-/
theorem transportCorner_fixed_twisted (w : Corner φ₂) (hw : ψ₂ (ψ₁ 1) * w.1 = w.1) :
    ψ₂' (ψ₁' 1) * (transportCorner a₁ a₂ hac₂ w).1 = (transportCorner a₁ a₂ hac₂ w).1 := by
  change ψ₂' (ψ₁' 1) * a₂ w.1 = a₂ w.1
  rw [← map_one a₀, hbc₁, hbc₂, ← map_mul, hw]

/-- **The twisted trace identity transports along ring isomorphisms** (Webster,
arXiv:1309.3796v3, Theorem 4.31, transported along Lemma 4.29): if
`τ'^φ₁₂(a₂(c) w) = τ'^ψ₁₂(w φ₂'(φ₁'(1)) a₂(c') ψ₂'(ψ₁'(1)))` for the primed adjunctions, then
`τ^φ₁₂(c w) = τ^ψ₁₂(w φ₂(φ₁(1)) c' ψ₂(ψ₁(1)))` for the transported adjunctions. -/
theorem resIndTrace₂_transport_twisted {c c' : A₂} (hcl : φ₂ (φ₁ 1) * c = c)
    (h' : ∀ (w : Corner φ₂') (hw : ψ₂' (ψ₁' 1) * w.1 = w.1),
      resIndTrace₂ adj₁' adj₂' (a₂ c • w)
          (smul_fixed_twisted (transport_fixed_left a₀ a₁ a₂ hac₁ hac₂ hcl) w) =
        resIndTrace₂ bdj₁' bdj₂' (Corner.twoStepMixedRightElem ψ₁' ψ₂' (a₂ c') w (unitGen φ₁'))
          (twoStepMixedRightElem_fixed (a₂ c') w hw))
    (w : Corner φ₂) (hw : ψ₂ (ψ₁ 1) * w.1 = w.1) :
    resIndTrace₂ (resIndAdjunctionTransport.{0, 0} a₀ a₁ hac₁ adj₁')
        (resIndAdjunctionTransport.{0, 0} a₁ a₂ hac₂ adj₂') (c • w) (smul_fixed_twisted hcl w) =
      resIndTrace₂ (resIndAdjunctionTransport.{0, 0} a₀ b₁ hbc₁ bdj₁')
        (resIndAdjunctionTransport.{0, 0} b₁ a₂ hbc₂ bdj₂')
        (Corner.twoStepMixedRightElem ψ₁ ψ₂ c' w (unitGen φ₁))
        (twoStepMixedRightElem_fixed c' w hw) := by
  rw [resIndTrace₂_transport, resIndTrace₂_transport]
  congr 1
  have hwt := transportCorner_fixed_twisted a₀ a₁ b₁ a₂ hac₂ hbc₁ hbc₂ w hw
  refine (resIndTrace₂_congr adj₁' adj₂' (Subtype.ext (map_mul a₂ c w.1)) _
    (smul_fixed_twisted (transport_fixed_left a₀ a₁ a₂ hac₁ hac₂ hcl) _)).trans
      ((h' _ hwt).trans (resIndTrace₂_congr bdj₁' bdj₂' (Subtype.ext ?_) _ _))
  change a₂ w.1 * (φ₂' (φ₁' 1) * (a₂ c' * ψ₂' (ψ₁' 1))) =
    a₂ (w.1 * (φ₂ (φ₁ 1) * (c' * ψ₂ (ψ₁ 1))))
  rw [map_mul, map_mul, map_mul, ← map_one a₀, hac₁, hac₂, hbc₁, hbc₂]

end TransportTwisted

end Categorification.Stendhal.CupCap
