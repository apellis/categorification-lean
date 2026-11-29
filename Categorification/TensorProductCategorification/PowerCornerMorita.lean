/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.PowerCyclotomicConcat
import Categorification.TensorProductCategorification.CornerMorita

/-!
# The cyclotomic KLR algebras of `g^{⊕n}` are Morita equivalent to tensor products

Webster, arXiv:1309.3796v3, Corollary 5.27: over a field, for Rouquier parameters `Q` of `g` and
cyclotomic polynomials `X^{Λ_j(i)}`, the cyclotomic KLR algebra `R^Λ(β)` of `g^{⊕n}` (parameters
`powerQ Q n`) is Morita equivalent to the tensor product `⊗_j R^{Λ_j}(μ_j)` of the cyclotomic
KLR algebras of the parts `μ_j` of `β` in the copies (`copySortedEquivalence`). Its corner at the
copy-sorted idempotent `E` is that tensor product (`copyCornerMap`), and `E` is full
(`exists_sum_mul_sortedIdem_mul_eq_one`), so induction along the corner is an equivalence
(`InductionAlong.cornerEquivalence`).
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup QuantumGroup.UDot KLR KLR.CycKLR CategoryTheory
open scoped TensorProduct

universe u w

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}

/-- The tensor product `⊗_j R^{Λ_j}(μ_j)` of cyclotomic KLR algebras of `g`. -/
abbrev CopyTensor (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin n → I → ℕ)
    (μ : Fin n → Multiset I) : Type u :=
  ⨂[k] j, CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ j i) (μ j)

/-- **Webster, arXiv:1309.3796v3, Corollary 5.27 (Morita form).** Modules over the tensor
product `⊗_j R^{Λ_j}(μ_j)` of cyclotomic KLR algebras of `g` are equivalent to modules over the
cyclotomic KLR algebra `R^Λ(β)` of `g^{⊕n}` for the multiset `β` of colours with parts `μ_j` in
the copies, by induction along the copy-sorted corner; over a field, for Rouquier parameters
`Q` and cyclotomic polynomials `X^{Λ_j(i)}`. -/
noncomputable def copySortedEquivalence (hP : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    (μ : Fin n → Multiset I) :
    ModuleCat.{max u w} (CopyTensor Q Λ μ) ≌
      ModuleCat.{max u w} (CycKLR k (powerQ Q n)
        (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (assemble μ)) :=
  let hf := exists_sum_mul_sortedIdem_mul_eq_one (Q := Q) Λ (assemble μ)
  let hc := isCopyCornerMap_copyCornerMap (k := k) (Q := Q) hP Λ μ
  InductionAlong.cornerEquivalence.{u, w}
    ((copyCornerMap Λ μ : CopyTensor Q Λ μ →ₙₐ[k] _) : CopyTensor Q Λ μ →ₙ+* _)
    (copyCornerMap_injective hP Λ μ)
    (fun z => by
      obtain ⟨x, hx⟩ := hc.2 z
      exact ⟨x, by
        change copyCornerMap Λ μ x = copyCornerMap Λ μ 1 * z * copyCornerMap Λ μ 1
        rw [hx, hc.1]⟩)
    (Classical.choose (Classical.choose_spec hf))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec hf)))
    (by
      change ∑ l, _ * copyCornerMap Λ μ 1 * _ = 1
      rw [hc.1]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hf)))

end Categorification.TensorProductCategorification
