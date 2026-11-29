/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicSplit
import Categorification.KLR.CyclotomicOrthogonalStrand

/-!
# Moving a strand past a block of strands it crosses freely

Let `ν = {i} + β` and suppose that the colour `i` differs from every colour `j` of `β` with
`Q_{ij} = Q_{ji} = 1`, so that a strand of colour `i` crosses the strands of `β` freely
(the crossings square to the identity, Khovanov–Lauda I, arXiv:0803.4121v2, (2.4)). Then the two
embeddings `cL` (`b` on the first strands, `i` last) and `cR` (`i` first, `b` on the last
strands) of `R(β)` into `R(ν)` are conjugate: with Kang–Kashiwara's intertwiner
`G = g_{n-1} ⋯ g_0` (arXiv:1102.4677v4, (4.7); `cL_mul_gProd`) and `Ψ = ψ_0 ⋯ ψ_{n-1}`,

`cR b = Ψ · cL b · G`, `Ψ G cR(1) = cR(1)`, `G Ψ cL(1) = cL(1)`.

This is the move of the last strand to the front used for the compatibility of the
copy-sorted corner of the cyclotomic KLR algebra of `g^{⊕n}` with induction (Webster,
arXiv:1309.3796v3, Corollary 5.27).

## Main results

* `KLRAlgebra.tauProd_mul_gProd_mul_e_of_one`, `KLRAlgebra.gProd_mul_tauProd_mul_e_of_one`.
* `KLRAlgebra.tauProd_mul_gProd_mul_cR_one`, `KLRAlgebra.gProd_mul_tauProd_mul_cL_one`.
* `KLRAlgebra.cR_one_mul_tauProd`, `KLRAlgebra.cL_one_mul_gProd_mul_tauProd`.
* `KLRAlgebra.cR_eq_tauProd_mul_cL_mul_gProd`.
-/

namespace Categorification.KLR

open MvPolynomial TypeA Equiv
open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]

namespace KLRAlgebra

variable {Q : I → I → MvPolynomial (Fin 2) k}

section Words

variable {ν : Multiset I}

local notation "m" => Multiset.card ν
local notation "A" => KLRAlgebra k Q ν

variable (hsym : KLRSymm Q)

include hsym in
/-- If the strand `0` of `𝐬` crosses the strands `1, …, r` freely, then `Ψ_r G_r e(𝐬) = e(𝐬)`. -/
theorem tauProd_mul_gProd_mul_e_of_one :
    ∀ (r : ℕ) (hr : r < m) (s : Seq ν), (∀ b : Fin m, 0 < b.val → b.val ≤ r →
      s.1 b ≠ s.1 ⟨0, by omega⟩ ∧ Q (s.1 ⟨0, by omega⟩) (s.1 b) = 1) →
      (tauProd r * gProd r * e s : A) = e s
  | 0, _, s, _ => by simp
  | r + 1, hr, s, hs => by
    obtain ⟨hne, hQ⟩ := hs ⟨r + 1, hr⟩ (by simp) le_rfl
    rw [tau_g_succ_of_ne hsym r hr hne, hQ, map_one, map_one, mul_one]
    exact tauProd_mul_gProd_mul_e_of_one r (by omega) s fun b hb hbr => hs b hb (by omega)

/-- If the strand `r` of `𝐭` crosses the strands `0, …, r - 1` freely, then
`G_r Ψ_r e(𝐭) = e(𝐭)`. -/
theorem gProd_mul_tauProd_mul_e_of_one :
    ∀ (r : ℕ) (hr : r < m) (t : Seq ν), (∀ b : Fin m, b.val < r →
      t.1 b ≠ t.1 ⟨r, hr⟩ ∧ Q (t.1 b) (t.1 ⟨r, hr⟩) = 1) →
      (gProd r * tauProd r * e t : A) = e t
  | 0, _, t, _ => by simp
  | r + 1, hr, t, ht => by
    set t' := sadj m r • t with ht'
    have hr' : r < m := by omega
    have hsym' : (sadj m r).symm = sadj m r := sadj_symm m r
    have h_r : t'.1 ⟨r, hr'⟩ = t.1 ⟨r + 1, hr⟩ := by
      rw [ht', Seq.smul_apply, hsym', sadj_apply_left hr]
    have h_r1 : t'.1 ⟨r + 1, hr⟩ = t.1 ⟨r, hr'⟩ := by
      rw [ht', Seq.smul_apply, hsym', sadj_apply_right hr]
    have h_lt : ∀ b : Fin m, b.val < r → t'.1 b = t.1 b := fun b hb => by
      rw [ht', Seq.smul_apply, hsym', sadj_apply_of_ne b (by omega) (by omega)]
    have ih := gProd_mul_tauProd_mul_e_of_one r hr' t' fun b hb => by
      rw [h_lt b hb, h_r]
      exact ht b (by omega)
    obtain ⟨hne, hQ⟩ := ht ⟨r, hr'⟩ (by simp)
    have hne' : t'.1 ⟨r, by omega⟩ ≠ t'.1 ⟨r + 1, hr⟩ := by
      rw [h_r, h_r1]
      exact hne.symm
    have hψ : (ψ r * e t : A) = e t' * ψ r := ψ_mul_e r t
    have hψ' : (e t' * ψ r : A) = ψ r * e t := hψ.symm
    calc (gProd (r + 1) * tauProd (r + 1) * e t : A)
        = gInt r hr * (gProd r * tauProd r * (ψ r * e t)) := by
          rw [gProd_succ, tauProd_succ, gI_of_lt hr]; noncomm_ring
      _ = gInt r hr * (gProd r * tauProd r * e t') * ψ r := by rw [hψ]; noncomm_ring
      _ = ψ r * ψ r * e t := by
          rw [ih, gInt_mul_e_of_ne r hr hne', mul_assoc, hψ', ← mul_assoc]
      _ = e t := ψ_mul_ψ_mul_e_of_one r hr hne hQ

end Words

section Embed

variable (i : I) (β : Multiset I)

local notation "Si" => (Singleton.singleton i : Multiset I)
local notation "R" => KLRAlgebra k Q (Si + β)

variable {i β}

/-- The colour `i` crosses the colours of `β` freely: `i ∉ β` and `Q_{ij} = Q_{ji} = 1`. -/
def CrossesFreely (Q : I → I → MvPolynomial (Fin 2) k) (i : I) (β : Multiset I) : Prop :=
  ∀ j ∈ β, j ≠ i ∧ Q i j = 1 ∧ Q j i = 1

variable (hsym : KLRSymm Q) (hfree : CrossesFreely Q i β)

include hsym hfree in
/-- `Ψ G cR(1) = cR(1)`. -/
theorem tauProd_mul_gProd_mul_cR_one :
    (tauProd (Multiset.card β) * gProd (Multiset.card β) * cR Q i β 1 : R) = cR Q i β 1 := by
  have hlt : Multiset.card β < Multiset.card (Si + β) := by rw [card_single_add]; omega
  rw [cR_one_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine tauProd_mul_gProd_mul_e_of_one hsym _ hlt _ fun b hb hbr => ?_
  obtain ⟨c, hc⟩ : ∃ c, b.val = c + 1 := ⟨b.val - 1, by omega⟩
  rw [show b = ⟨c + 1, hc ▸ b.2⟩ from Fin.ext hc, cons1_succ, cons1_zero]
  exact ⟨(hfree _ (s.mem _)).1, (hfree _ (s.mem _)).2.1⟩

include hfree in
/-- `G Ψ cL(1) = cL(1)`. -/
theorem gProd_mul_tauProd_mul_cL_one :
    (gProd (Multiset.card β) * tauProd (Multiset.card β) * cL Q i β 1 : R) = cL Q i β 1 := by
  have hlt : Multiset.card β < Multiset.card (Si + β) := by rw [card_single_add]; omega
  rw [cL_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine gProd_mul_tauProd_mul_e_of_one _ hlt _ fun b hb => ?_
  have hl : ∀ a : Fin (Multiset.card (Si + β)),
      (Seq.cast (add_comm β Si) (s.append default)).1 a =
        (s.append (default : Seq Si)).1
          ⟨a.val, (by simpa [Multiset.card_add, add_comm] using a.2)⟩ := fun a => rfl
  rw [hl, hl, Seq.append_apply_lt _ _ _ (by simp; omega),
    Seq.append_apply_ge _ _ _ (by simp)]
  have hi : ∀ a, (default : Seq Si).1 a = i := fun a =>
    Multiset.mem_singleton.1 ((default : Seq Si).mem _)
  rw [hi]
  exact ⟨(hfree _ (s.mem _)).1, (hfree _ (s.mem _)).2.2⟩

/-- `cR(1) Ψ = Ψ cL(1)`. -/
theorem cR_one_mul_tauProd :
    (cR Q i β 1 * tauProd (Multiset.card β) : R) = tauProd (Multiset.card β) * cL Q i β 1 := by
  rw [cR_one_eq, cL_one, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [e_mul_tauProd, cP_smul_cons1]

include hfree in
/-- `cL(1) G Ψ = cL(1)`. -/
theorem cL_one_mul_gProd_mul_tauProd (hsym : KLRSymm Q) :
    (cL Q i β 1 * gProd (Multiset.card β) * tauProd (Multiset.card β) : R) = cL Q i β 1 := by
  rw [cL_mul_gProd i β hsym, mul_assoc, cR_one_mul_tauProd, ← mul_assoc,
    gProd_mul_tauProd_mul_cL_one hfree]

include hsym hfree in
/-- **Moving the strand of colour `i` from the end to the front**: `cR b = Ψ · cL b · G`. -/
theorem cR_eq_tauProd_mul_cL_mul_gProd (b : KLRAlgebra k Q β) :
    cR Q i β b = tauProd (Multiset.card β) * cL Q i β b * gProd (Multiset.card β) := by
  have h1 : cR Q i β b = cR Q i β 1 * cR Q i β b := by rw [← cR_mul, one_mul]
  rw [h1, ← tauProd_mul_gProd_mul_cR_one hsym hfree, mul_assoc, ← cR_mul, one_mul, mul_assoc,
    ← cL_mul_gProd i β hsym b, mul_assoc]

end Embed

end KLRAlgebra

end Categorification.KLR
