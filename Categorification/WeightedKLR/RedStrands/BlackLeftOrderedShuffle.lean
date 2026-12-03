/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackLeftInducedStendhal
import Categorification.WeightedKLR.RedStrands.RedOrderedConcat

/-!
# The ordered projector under induction from a black first block

In the non-leading layers of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, all
window reds lie in its second inducing factor. A shuffle of the first, black
factor through the second preserves their relative order. In every shuffle
coordinate the projector to ordered window loadings is therefore precisely the
ordered-loading projector of the second factor acting on the coefficient.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I k : Type} [DecidableEq I] [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  {ν ν' : Multiset (I ⊕ Fin ℓ)}

set_option hygiene false in
local notation "S" => stendhalQ Q Λ

omit [DecidableEq I] in
/-- Any ordered concatenation witnesses separation of the red colours in its two weights. -/
theorem redSeparated_of_isRedOrdered_append (i : Seq ν) (j : Seq ν') (ho : IsRedOrdered (i.append j)) :
    ∀ r r' : Fin ℓ, Sum.inr r ∈ ν → Sum.inr r' ∈ ν' → r < r' := by
  intro r r' hr hr'
  have pos {μ : Multiset (I ⊕ Fin ℓ)} (w : Seq μ) (x : I ⊕ Fin ℓ) (hx : x ∈ μ) :
      ∃ a, w.lbl a = x := by
    rw [← w.2] at hx
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.1 hx
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := pos i _ hr
  obtain ⟨b, hb⟩ := pos j _ hr'
  apply ho (Seq.posL ν' a) (Seq.posR ν b) r r' (blockEquiv_inl_lt_inr _ a b)
  · change (i.append j).1 (Seq.posL ν' a) = _
    rw [Seq.append_posL]
    exact ha
  · change (i.append j).1 (Seq.posR ν b) = _
    rw [Seq.append_posR]
    exact hb

omit [DecidableEq I] in
/-- Shuffling an all-black first block preserves precisely the red order of the second word. -/
theorem isRedOrdered_shuffle_append_iff (hν : ∀ x ∈ ν, x.isLeft)
    (u : Shuffle (Seq.card_add' ν ν')) (i : Seq ν) (j : Seq ν') :
    IsRedOrdered (u.1⁻¹ • (i.append j)) ↔ IsRedOrdered j := by
  constructor
  · intro h x y r r' hxy hx hy
    refine h (u.1⁻¹ (Seq.posR ν x)) (u.1⁻¹ (Seq.posR ν y)) r r' (u.2.2 hxy) ?_ ?_
    · change (u.1⁻¹ • (i.append j)).1 (u.1⁻¹ (Seq.posR ν x)) = _
      simpa only [Seq.smul_apply, Equiv.symm_apply_apply, Seq.append_posR] using hx
    · change (u.1⁻¹ • (i.append j)).1 (u.1⁻¹ (Seq.posR ν y)) = _
      simpa only [Seq.smul_apply, Equiv.symm_apply_apply, Seq.append_posR] using hy
  · intro hj
    by_contra hn
    exact not_isRedOrdered_of_shuffle_append hν u hn (by simp : i.append j = u.1 • (u.1⁻¹ • (i.append j))) hj

open Classical
private theorem sum_concatIdem_shuffle (T : Finset (Seq (ν + ν'))) (u : Shuffle (Seq.card_add' ν ν')) :
    ∑ w ∈ T, (concatIdem (ν := ν) (ν' := ν') (u.1 • w) : TensorKLR S ν ν') =
      ∑ p : Seq ν × Seq ν', if u.1⁻¹ • (p.1.append p.2) ∈ T then e p.1 ⊗ₜ e p.2 else 0 := by
  simp only [concatIdem, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  let w := u.1⁻¹ • (p.1.append p.2)
  have eqw (v : Seq (ν + ν')) : p.1.append p.2 = u.1 • v ↔ v = w := by
    constructor
    · intro hv
      change v = u.1⁻¹ • (p.1.append p.2)
      rw [hv, inv_smul_smul]
    · rintro rfl
      simp [w]
  simp only [eqw, Finset.sum_ite_eq', w]

/-- In a black-left induction every shuffle uses the same ordered projector on its
coefficient, with the first factor acting by its identity. -/
theorem sum_concatIdem_shuffle_redOrdered (hν : ∀ x ∈ ν, x.isLeft) (u : Shuffle (Seq.card_add' ν ν')) :
    ∑ w ∈ Finset.univ.filter IsRedOrdered, (concatIdem (ν := ν) (ν' := ν') (u.1 • w) : TensorKLR S ν ν') =
      (1 : KLRAlgebra k S ν) ⊗ₜ eSum S (Finset.univ.filter (IsRedOrdered (μ := ν'))) := by
  rw [sum_concatIdem_shuffle, ← sum_e (Q := S) (ν := ν), TensorProduct.sum_tmul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eSum, TensorProduct.tmul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => if_congr
    (by simp [isRedOrdered_shuffle_append_iff hν u i j]) rfl rfl

variable (hsym : KLRSymm S) (N : Type*) [AddCommGroup N] [Module k N]
  [Module (TensorKLR S ν ν') N] [IsScalarTower k (TensorKLR S ν ν') N]

set_option hygiene false in
local notation "Efull" => eSum S (Finset.univ.filter (IsRedOrdered (μ := ν + ν')))
set_option hygiene false in
local notation "Eright" => eSum S (Finset.univ.filter (IsRedOrdered (μ := ν')))

/-- Coordinates of the red-ordered projector on the induced module. -/
theorem indDecomp_redOrdered_smul (hν : ∀ x ∈ ν, x.isLeft) (y : Ind S ν ν' N)
    (u : Shuffle (Seq.card_add' ν ν')) :
    indDecomp hsym N (Efull • y) u =
      ((1 : KLRAlgebra k S ν) ⊗ₜ Eright : TensorKLR S ν ν') • indDecomp hsym N y u := by
  rw [eSum, Finset.sum_smul, map_sum, Finset.sum_apply]
  simp only [indDecomp_e_smul]
  rw [← Finset.sum_smul, sum_concatIdem_shuffle_redOrdered hν]

end Categorification.Stendhal
