/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.OrthogonalStrandMove
import Categorification.KLR.CyclotomicAction.Block
import Categorification.KLR.MixedSquare.DoubleLast

/-!
# Concatenation and the last-strand inclusion

Khovanov–Lauda I (arXiv:0803.4121v2), §2.6. For `a ∈ R(ν)` and `b ∈ R(ν')`, adding a last strand
of colour `c` to the concatenation `ι(a ⊗ b)` is the concatenation of `a` with `b` followed by
the new strand (`concat_tmul_lastIncl`, by associativity of concatenation). If the colour `c`
crosses the colours of `ν'` freely (`CrossesFreely`), then adding the new strand after `a`
instead, `ι(lastIncl a ⊗ b)`, is conjugate to it: with `U = ι(1 ⊗ Ψ)` and `U' = ι(1 ⊗ G)`
(`OrthogonalStrandMove`),

`ι(lastIncl a ⊗ b) = U · lastIncl (ι(a ⊗ b)) · U'`,
`lastIncl (ι(a ⊗ b)) · U' = U' · ι(lastIncl a ⊗ b)` and
`lastIncl (ι(a ⊗ b)) · U' U = lastIncl (ι(a ⊗ b))`

(`concat_lastIncl_tmul`, `lastIncl_concat_mul_moveR`, `lastIncl_concat_mul_moveR_mul_moveL`). These
are the KLR identities behind the compatibility of the copy-sorted corner of the cyclotomic KLR
algebra of `g^{⊕n}` with induction (Webster, arXiv:1309.3796v3, Corollary 5.27).
-/

namespace Categorification.KLR

open MvPolynomial TypeA Equiv
open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]

namespace KLRAlgebra

variable {Q : I → I → MvPolynomial (Fin 2) k}

open AbsentColour.MixedCrossing (castKLR_castKLR)

section Cast

variable {ν₀ ν₁ ν' : Multiset I}

theorem concat_castKLR_tmul (h : ν₀ = ν₁) (a : KLRAlgebra k Q ν₀) (b : KLRAlgebra k Q ν') :
    concat Q ν₁ ν' (castKLR Q h a ⊗ₜ b) =
      castKLR Q (congrArg (· + ν') h) (concat Q ν₀ ν' (a ⊗ₜ b)) := by
  subst h
  rfl

theorem concat_tmul_castKLR (h : ν₀ = ν₁) (a : KLRAlgebra k Q ν') (b : KLRAlgebra k Q ν₀) :
    concat Q ν' ν₁ (a ⊗ₜ castKLR Q h b) =
      castKLR Q (congrArg (ν' + ·) h) (concat Q ν' ν₀ (a ⊗ₜ b)) := by
  subst h
  rfl

theorem castKLR_congr {μ μ' : Multiset I} (h h' : μ = μ') (z : KLRAlgebra k Q μ) :
    castKLR Q h z = castKLR Q h' z :=
  rfl

end Cast

variable {ν ν' : Multiset I} (c : I)

local notation "Sc" => (Singleton.singleton c : Multiset I)

/-- **Concatenation with a last strand on the second factor**:
`ι(a ⊗ lastIncl b) = lastIncl (ι(a ⊗ b))`, up to the identifications of the weights. -/
theorem concat_tmul_lastIncl {δ' δ : Multiset I} (h' : Sc + ν' = δ') (h : Sc + (ν + ν') = δ)
    (h₂ : ν + δ' = δ) (a : KLRAlgebra k Q ν) (b : KLRAlgebra k Q ν') :
    castKLR Q h₂ (concat Q ν δ' (a ⊗ₜ lastIncl Q c h' b)) =
      lastIncl Q c h (concat Q ν ν' (a ⊗ₜ b)) := by
  rw [lastIncl_apply, lastIncl_apply, cL, cL, concat_tmul_castKLR, concat_tmul_castKLR,
    ← concat_assoc, castKLR_castKLR, castKLR_castKLR, castKLR_castKLR, castKLR_castKLR]

variable {c}

/-- The crossing word `U = ι(1 ⊗ Ψ)` moving the strand `c` from the end of `ν'` to its front. -/
noncomputable def moveL {δ : Multiset I} (h : ν + (Sc + ν') = δ) :
    KLRAlgebra k Q δ :=
  castKLR Q h (concat Q ν (Sc + ν') (1 ⊗ₜ tauProd (Multiset.card ν')))

/-- The intertwiner `U' = ι(1 ⊗ G)`. -/
noncomputable def moveR {δ : Multiset I} (h : ν + (Sc + ν') = δ) :
    KLRAlgebra k Q δ :=
  castKLR Q h (concat Q ν (Sc + ν') (1 ⊗ₜ gProd (Multiset.card ν')))

theorem lastIncl_concat_eq {δ : Multiset I} (h : Sc + (ν + ν') = δ) (h₂ : ν + (Sc + ν') = δ)
    (a : KLRAlgebra k Q ν) (b : KLRAlgebra k Q ν') :
    lastIncl Q c h (concat Q ν ν' (a ⊗ₜ b)) =
      castKLR Q h₂ (concat Q ν (Sc + ν') (a ⊗ₜ cL Q c ν' b)) := by
  rw [← concat_tmul_lastIncl c rfl h h₂]
  rfl

theorem concat_lastIncl_eq {δ₁ δ : Multiset I} (h₁ : Sc + ν = δ₁) (h₂ : δ₁ + ν' = δ)
    (h₃ : ν + (Sc + ν') = δ) (a : KLRAlgebra k Q ν) (b : KLRAlgebra k Q ν') :
    castKLR Q h₂ (concat Q δ₁ ν' (lastIncl Q c h₁ a ⊗ₜ b)) =
      castKLR Q h₃ (concat Q ν (Sc + ν') (a ⊗ₜ cR Q c ν' b)) := by
  rw [lastIncl_apply, cL, concat_castKLR_tmul, concat_castKLR_tmul, castKLR_castKLR,
    castKLR_castKLR, cR, ← concat_assoc, castKLR_castKLR]

variable (hsym : KLRSymm Q) (hfree : CrossesFreely Q c ν')

include hsym hfree in
/-- **Moving the added strand past `ν'`**: `ι(lastIncl a ⊗ b) = U · lastIncl (ι(a ⊗ b)) · U'`. -/
theorem concat_lastIncl_tmul {δ₁ δ : Multiset I} (h₁ : Sc + ν = δ₁) (h₂ : δ₁ + ν' = δ)
    (h : Sc + (ν + ν') = δ) (h₃ : ν + (Sc + ν') = δ) (a : KLRAlgebra k Q ν)
    (b : KLRAlgebra k Q ν') :
    castKLR Q h₂ (concat Q δ₁ ν' (lastIncl Q c h₁ a ⊗ₜ b)) =
      moveL h₃ * lastIncl Q c h (concat Q ν ν' (a ⊗ₜ b)) * moveR h₃ := by
  rw [concat_lastIncl_eq h₁ h₂ h₃, lastIncl_concat_eq h h₃, moveL, moveR,
    ← map_mul (castKLR Q h₃), ← map_mul (castKLR Q h₃),
    ← concat_mul, ← concat_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    cR_eq_tauProd_mul_cL_mul_gProd hsym hfree]

include hsym in
/-- **The intertwining relation**: `lastIncl (ι(a ⊗ b)) · U' = U' · ι(lastIncl a ⊗ b)`. -/
theorem lastIncl_concat_mul_moveR {δ₁ δ : Multiset I} (h₁ : Sc + ν = δ₁) (h₂ : δ₁ + ν' = δ)
    (h : Sc + (ν + ν') = δ) (h₃ : ν + (Sc + ν') = δ) (a : KLRAlgebra k Q ν)
    (b : KLRAlgebra k Q ν') :
    lastIncl Q c h (concat Q ν ν' (a ⊗ₜ b)) * moveR h₃ =
      moveR h₃ * castKLR Q h₂ (concat Q δ₁ ν' (lastIncl Q c h₁ a ⊗ₜ b)) := by
  rw [concat_lastIncl_eq h₁ h₂ h₃, lastIncl_concat_eq h h₃, moveR,
    ← map_mul (castKLR Q h₃), ← map_mul (castKLR Q h₃),
    ← concat_mul, ← concat_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, cL_mul_gProd c ν' hsym]

include hsym hfree in
/-- `lastIncl (ι(a ⊗ b)) · U' U = lastIncl (ι(a ⊗ b))`. -/
theorem lastIncl_concat_mul_moveR_mul_moveL {δ : Multiset I} (h : Sc + (ν + ν') = δ)
    (h₃ : ν + (Sc + ν') = δ) (a : KLRAlgebra k Q ν) (b : KLRAlgebra k Q ν') :
    lastIncl Q c h (concat Q ν ν' (a ⊗ₜ b)) * moveR h₃ * moveL h₃ =
      lastIncl Q c h (concat Q ν ν' (a ⊗ₜ b)) := by
  rw [lastIncl_concat_eq h h₃, moveL, moveR,
    ← map_mul (castKLR Q h₃), ← map_mul (castKLR Q h₃),
    ← concat_mul, ← concat_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    show cL Q c ν' b = cL Q c ν' b * cL Q c ν' 1 by rw [← cL_mul, mul_one], mul_assoc,
    mul_assoc, ← mul_assoc (cL Q c ν' 1), cL_one_mul_gProd_mul_tauProd hfree hsym]

end KLRAlgebra

end Categorification.KLR
