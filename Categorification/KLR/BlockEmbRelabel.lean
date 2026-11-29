/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.BlockEmbCompose
import Categorification.KLR.Reindex

/-!
# Relabelling a block embedding

Let `B : R(μ) → e_T R(ν) e_T` and `D : R(μ') → e_U R(ρ) e_U` be block embeddings starting at the
same position, `R : Seq ν ≃ Seq ρ` a relabelling and `φ' : R(μ) → R(μ')` an algebra map sending
`e(i) ↦ e(σ i)`, `x_a ↦ x_a`, `ψ_j ↦ ψ_j`. If the relabelling carries `T` onto `U` and each fibre
`B.F i` onto `D.F (σ i)`, then relabelling after `B` is `D` after `φ'`
(`BlockEmb.relabelHom_hom_val_eq`). This is the comparison of the Khovanov–Lauda concatenation
with the block maps of a window used for Webster, arXiv:1309.3796v3, proof of Lemma 7.19.
-/

namespace Categorification.KLR

namespace KLRAlgebra

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Q' : J → J → MvPolynomial (Fin 2) k}

/-- Relabelling a sum of idempotents. -/
theorem relabelHom_eSum {ν : Multiset I} {ρ : Multiset J} (R : SeqRelabel k Q Q' ν ρ)
    (T : Finset (Seq ν)) : relabelHom R (eSum Q T) = eSum Q' (T.image R.equiv) := by
  rw [eSum, map_sum, eSum, Finset.sum_image fun a _ b _ hab => R.equiv.injective hab]
  simp only [relabelHom_e]

namespace BlockEmb

variable {μ ν : Multiset I} {μ' ρ : Multiset J} {T : Finset (Seq ν)} {U : Finset (Seq ρ)}

/-- **Relabelling after a block embedding**: if `R` carries `T` onto `U` and the fibres of `B`
onto those of `D` along `σ`, the blocks start at the same position, and `φ'` maps the generators
along `σ`, then `R ∘ B = D ∘ φ'`. -/
theorem relabelHom_hom_val_eq (B : BlockEmb μ ν T) (D : BlockEmb μ' ρ U)
    (R : SeqRelabel k Q Q' ν ρ) (φ' : KLRAlgebra k Q μ →ₐ[k] KLRAlgebra k Q' μ')
    (σ : Seq μ → Seq μ') (hc : Multiset.card μ = Multiset.card μ')
    (he' : ∀ i, φ' (e i) = e (σ i)) (hx' : ∀ a, φ' (x a) = x (Fin.cast hc a))
    (hψ' : ∀ j, φ' (ψ j) = ψ j) (hT : T.image R.equiv = U)
    (hF : ∀ i, (B.F i).image R.equiv = D.F (σ i)) (ho : D.o = B.o)
    (a : KLRAlgebra k Q μ) :
    relabelHom R (B.hom Q a).val = (D.hom Q' (φ' a)).val := by
  refine map_hom_val_eq B D (relabelHom R).toNonUnitalAlgHom (AlgHom.id k _) φ'
    ?_ ?_ ?_ ?_ a
  · change relabelHom R (eSum Q T) = _
    rw [relabelHom_eSum, hT]
  · intro i
    change relabelHom R (B.hom Q (e i)).val = _
    rw [he', hom_e, hom_e, val_gE, val_gE, eF, eF, relabelHom_eSum, hF]
  · intro b
    change relabelHom R (B.hom Q (x b)).val = _
    rw [hx', hom_x, hom_x, val_polCorner, val_polCorner, pol_X, pol_X, map_mul, relabelHom_x,
      relabelHom_eSum, hT]
    congr 2
    exact Fin.ext (by simp [B.pos_val, D.pos_val, ho])
  · intro j
    change relabelHom R (B.hom Q (ψ j)).val = _
    rw [hψ', hom_ψ, hom_ψ]
    by_cases hj : j + 1 < Multiset.card μ
    · rw [val_gψ _ hj, val_gψ _ (hc ▸ hj), map_mul, relabelHom_ψ, relabelHom_eSum, hT, ho]
    · rw [gψ, dite_eq_right_of_eq_false (eq_false hj), gψ,
        dite_eq_right_of_eq_false (eq_false (hc ▸ hj))]
      simp

end BlockEmb

end KLRAlgebra

end Categorification.KLR
