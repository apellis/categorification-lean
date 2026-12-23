/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.InductionAlongDerived
import Categorification.KLR.CyclotomicAction.Induction
import Categorification.KLR.CyclotomicRestrictionProjective

/-!
# Exactness of cyclotomic induction

Kang–Kashiwara, arXiv:1102.4677v4, Theorem 4.5: for `β ≠ 0` the corner `R^Λ({i} + β) e(β, i)`
is a projective right `R^Λ(β)`-module (`CycKLR.projective_indCorner`), under the hypotheses of
§4: `Q` symmetric (`KLRSymm Q`) with unit constant leading coefficients, and `a_i` monic. Hence
cyclotomic induction `F_i^Λ = ind i h` is exact (Kang–Kashiwara, Theorem 4.5 and the remark
after it, that `F_i^Λ` is exact).

For `β = 0` the ring `R^Λ(0)` is `k` (`cyclotomicZeroEquiv`); over a field every module is
projective, so there induction is exact with no hypothesis on `Q` and `a`.

* `corner_projective`: the corner of `lastEmb i h` is projective for `β ≠ 0`;
* `corner_projective_of_field`: over a field, for every `β`;
* `ind_preservesFiniteLimits`: induction is left exact, over a field; `ind_preservesFiniteColimits`:
  it is right exact, over any commutative ring.
-/

noncomputable section

namespace Categorification.KLR.CyclotomicAction

open CategoryTheory MulOpposite KLRAlgebra KLRAlgebra.AbsentColour

universe u v w

variable {I : Type u} [DecidableEq I] {k : Type v}

section CommRing

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} (a : I → Polynomial k)

theorem lastEmb_rfl_apply (i : I) (β : Multiset I) (r : CycKLR k Q a β) :
    lastEmb Q a i (rfl : ({i} : Multiset I) + β = {i} + β) r = cyclotomicLast Q i a β r :=
  rfl

/-- The corner of `lastEmb i rfl` is the corner `R^Λ({i} + β) e(β, i)` of Kang–Kashiwara. -/
def cornerEquivIndCorner (i : I) (β : Multiset I) :
    InductionAlong.Corner (lastEmb Q a i (rfl : ({i} : Multiset I) + β = {i} + β))
      ≃ₗ[(CycKLR k Q a β)ᵐᵒᵖ] IndCorner Q i a β where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  map_add' _ _ := rfl
  map_smul' r z := Subtype.ext (by
    change z.1 * lastEmb Q a i rfl r.unop = z.1 * cyclotomicLast Q i a β r.unop
    exact congrArg (z.1 * ·) (lastEmb_rfl_apply a i β r.unop))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Kang–Kashiwara, Theorem 4.5**: the corner of cyclotomic induction is a projective right
`R^Λ(β)`-module, for `β ≠ 0`. -/
theorem corner_projective (hsym : KLRSymm Q)
    (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
    (i : I) (ha : (a i).Monic) {β δ : Multiset I} (h : {i} + β = δ) (hβ : 0 < β.card) :
    Module.Projective (CycKLR k Q a β)ᵐᵒᵖ (InductionAlong.Corner (lastEmb Q a i h)) := by
  subst h
  have := CycKLR.projective_indCorner a β i hsym hQ ha hβ
  exact Module.Projective.of_equiv (cornerEquivIndCorner a i β).symm

/-- Cyclotomic induction `F_i^Λ` is right exact (a left adjoint). -/
theorem ind_preservesFiniteColimits (i : I) {β δ : Multiset I} (h : {i} + β = δ) :
    Limits.PreservesFiniteColimits (ind.{u, v, w} Q a i h) :=
  InductionAlong.functor_preservesFiniteColimits'.{max u v, w} (lastEmb Q a i h)

end CommRing

section Field

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k} (a : I → Polynomial k)

/-- `R^Λ(0)ᵐᵒᵖ` is semisimple over a field, being isomorphic to `k`. -/
theorem isSemisimpleRing_zero :
    IsSemisimpleRing (CycKLR k Q a (0 : Multiset I))ᵐᵒᵖ :=
  ((RingEquiv.toOpposite k).trans
    (RingEquiv.op (cyclotomicZeroEquiv Q a).symm.toRingEquiv)).isSemisimpleRing

/-- **The corner of cyclotomic induction is projective** over a field, for every `β`
(Kang–Kashiwara, Theorem 4.5, for `β ≠ 0`; `R^Λ(0) ≅ k` for `β = 0`). -/
theorem corner_projective_of_field (hsym : KLRSymm Q)
    (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
    (i : I) (ha : (a i).Monic) {β δ : Multiset I} (h : {i} + β = δ) :
    Module.Projective (CycKLR k Q a β)ᵐᵒᵖ (InductionAlong.Corner (lastEmb Q a i h)) := by
  rcases Nat.eq_zero_or_pos β.card with hβ | hβ
  · obtain rfl := Multiset.card_eq_zero.1 hβ
    have := isSemisimpleRing_zero (Q := Q) a
    exact Module.projective_of_isSemisimpleRing _ _
  · exact corner_projective a hsym hQ i ha h hβ

/-- **Cyclotomic induction `F_i^Λ` is left exact** (Kang–Kashiwara, Theorem 4.5), over a field. -/
theorem ind_preservesFiniteLimits (hsym : KLRSymm Q)
    (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
    (i : I) (ha : (a i).Monic) {β δ : Multiset I} (h : {i} + β = δ) :
    Limits.PreservesFiniteLimits (ind.{u, v, w} Q a i h) :=
  have := corner_projective_of_field a hsym hQ i ha h
  InductionAlong.functor_preservesFiniteLimits'.{max u v, w} (lastEmb Q a i h)

end Field

end Categorification.KLR.CyclotomicAction
