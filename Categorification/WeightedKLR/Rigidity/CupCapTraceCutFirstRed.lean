/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapMidRelBraidCases
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutBlockPass
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutShuffle

/-!
# The first tail red crossing the outgoing black strands

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. When the first
tail red crosses a consecutive block of outgoing black strands, relation (7.27) for
the cap contributes one inverse cup scalar for each strand. After reflection the
crossing diagram factors as the crossings of the first tail red times the passage
across the window. This computes the local passage used in the leading Mackey term.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open Equiv TypeA

private theorem firstRed_reduced_reverse {m : ℕ} {ρ : List ℕ} (h : IsReduced m ρ) :
    IsReduced m ρ.reverse :=
  ⟨validWord_reverse.2 h.1, by rw [List.length_reverse, wordProd_reverse, length_inv, h.2]⟩

/-- In the suffix shuffle for Webster v3, Lemma 7.19, the first tail red starts after
the `d` outgoing strands and ends in position zero. Its reduced KLR lift factors through
their `d` crossings with that red, followed by a residual permutation fixing zero.
The Coxeter lengths add. -/
theorem ψw_suffixShuffle_firstRed {I k : Type*} [DecidableEq I] [CommRing k]
    {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I} {d r : ℕ}
    {h : d + r = ν.card} (w : Perm (Fin ν.card)) (hw : IsShuffle h w⁻¹) (hd : d < ν.card)
    (hred : (w ⟨d, hd⟩).val = 0) :
    ∃ v : Perm (Fin ν.card), v * wordProd ν.card (List.range' 0 d) = w ∧
      v ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      length ν.card v + d = length ν.card w ∧
      (ψw (canWord ν.card w) : KLRAlgebra k Q ν) =
        ψw (canWord ν.card v) * ψw (List.range' 0 d) := by
  let ρ := blockPassWord 0 d 1
  let u := wordProd ν.card ρ
  let v := w * u⁻¹
  have hu (x : Fin ν.card) : (u x).val =
      if x.val < d then x.val + 1 else if x.val = d then 0 else x.val := by
    rw [show u = wordProd ν.card (blockPassWord 0 d 1) from rfl,
      wordProd_blockPassWord_val 0 d 1 (by omega)]
    split_ifs <;> omega
  have hured : IsReduced ν.card ρ := isReduced_blockPassWord 0 d 1 (by omega)
  have hρ : ρ = List.range' 0 d := by simp [ρ, blockPassWord]
  have hinv : invSet ν.card u ⊆ invSet ν.card w := by
    rintro ⟨a,b⟩ hab
    obtain ⟨hlt, hgt⟩ := mem_invSet.1 hab
    have hgt' := Fin.lt_def.1 hgt
    rw [hu, hu] at hgt'
    have hlt' := Fin.lt_def.1 hlt
    have hb : b.val = d := by split_ifs at hgt' <;> omega
    obtain rfl : b = ⟨d, hd⟩ := Fin.ext hb
    have hne : w a ≠ w ⟨d, hd⟩ := w.injective.ne hlt.ne
    refine mem_invSet.2 ⟨hlt, Fin.lt_def.2 ?_⟩
    have hn : (w a).val ≠ (w ⟨d, hd⟩).val := fun he => hne (Fin.ext he)
    change (w ⟨d, hd⟩).val < (w a).val
    omega
  have hlen : length ν.card v + d = length ν.card w := by
    have hl := length_add_of_invSet_subset hinv
    have hdlen : length ν.card u = d := by
      rw [← hured.2, hρ, List.length_range']
    rwa [hdlen] at hl
  have huv : v * u = w := by simp [v]
  have hprod : wordProd ν.card (canWord ν.card v ++ ρ) = w := by
    rw [wordProd_append, wordProd_canWord]; exact huv
  have hvred : IsReduced ν.card (canWord ν.card v ++ ρ) := by
    refine ⟨validWord_append.2 ⟨validWord_canWord _ _, hured.1⟩, ?_⟩
    rw [hprod, List.length_append, length_canWord, hρ, List.length_range', hlen]
  have hz : u ⟨d, hd⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [hu])
  refine ⟨v, hρ ▸ huv, ?_, hlen, ?_⟩
  · change w (u⁻¹ ⟨0, by omega⟩) = _
    calc
      w (u⁻¹ ⟨0, by omega⟩) = w ⟨d, hd⟩ := by rw [← hz]; simp
      _ = _ := Fin.ext hred
  · rw [← hρ, ← ψw_append]
    apply hflip_injective
    rw [hflip_ψw, hflip_ψw]
    apply ψw_eq_of_isReduced_isShuffle (firstRed_reduced_reverse (isReduced_canWord _ _))
      (firstRed_reduced_reverse hvred)
    · rw [wordProd_reverse, wordProd_reverse, wordProd_canWord, hprod]
    · rwa [wordProd_reverse, wordProd_canWord]

end Categorification.KLR.KLRAlgebra

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA

variable {I k : Type*} [DecidableEq I] [CommRing k] {ℓ j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {ν ν₀ : Multiset I}

local notation "m" => Multiset.card (stendhalWeight ℓ ν)
local notation "N" => Multiset.card (stendhalWeight 2 ν₀)
local notation "Rp" =>
  KLRAlgebra k (stendhalQ Q (plusLabels Λ Λc j hj)) (stendhalWeight (ℓ + 2) (ν + ν₀))
local notation "E" s:max =>
  KLRAlgebra.eSum (stendhalQ Q (plusLabels Λ Λc j hj))
    (insertSet (j := j) (hj := hj) (ν₀ := ν₀) s (midPos j s) (midPos_le j s))
local notation "C" => midCross j hj Q Λ Λc ν ν₀

private theorem midCross_firstRed_pass (d p : ℕ) (s : Seq (stendhalWeight ℓ ν))
    (hpos : p = midPos j s) (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, s.lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a))
    (Z : Rp) (hZ : E s * Z = Z) :
    (((List.range' p d).reverse.map C).prod * Z) =
      (∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
        (ψw (blockPassWord p d (N + 1)).reverse * Z) := by
  induction d generalizing p s Z with
  | zero => simp [blockPassWord]
  | succ d ih =>
    have hp : p + 1 < m := by simpa only [Fin.val_zero, Nat.add_zero] using hb 0
    let s' := sadj m p • s
    have hpos' : p + 1 = midPos j s' := (midPos_sadj_right j s hp hpos).symm
    have hb' (a : Fin d) : p + 1 + 1 + a.val < m := by
      have ha := hb a.succ
      simp only [Fin.val_succ] at ha
      omega
    have hi' (a : Fin d) : s'.lbl ⟨p + 1 + 1 + a.val, hb' a⟩ = .inl (i a.succ) := by
      rw [show s' = sadj m p • s from rfl, lbl_sadj_other s hp (hb' a) (by omega) (by omega)]
      convert hi a.succ using 2
      simp [Fin.val_succ, Nat.add_comm, Nat.add_left_comm]
    have hcut : C p * Z = midCrossAt j hj Q Λ Λc ν ν₀ s p * Z := by
      calc
        C p * Z = C p * (E s * Z) := congrArg (C p * ·) hZ.symm
        _ = _ := by rw [← mul_assoc, midCross_mul_eSum]
    have hsupport : E s' * (C p * Z) = C p * Z := by
      rw [hcut, ← mul_assoc, eSum_mul_midCrossAt]
    have hfirst : C p * Z = Ring.inverse (cupScalar Q ν₀ (i 0)) •
        (ψw (List.range' p (N + 1)) * Z) := by
      have hlabel : s.lbl ⟨p + 1, hp⟩ = .inl (i 0) := by simpa using hi 0
      rw [hcut, midCrossAt_of_right s hp hpos hlabel, smul_mul_assoc, mul_assoc, hZ,
        List.range'_1_concat, ψw_append]
      simp only [underRight, ψw_cons, ψw_nil, mul_one]
    have hword : blockPassWord p (d + 1) (N + 1) =
        (List.range' p (N + 1)).reverse ++ blockPassWord (p + 1) d (N + 1) := rfl
    rw [List.range'_succ, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_assoc,
      ih (p + 1) s' hpos' (fun a => i a.succ) hb' hi' (C p * Z) hsupport,
      hfirst, mul_smul_comm, smul_smul, hword, List.reverse_append, List.reverse_reverse,
      ψw_append, mul_assoc, Fin.prod_univ_succ, mul_comm (Ring.inverse (cupScalar Q ν₀ (i 0)))]

/-- Webster v3, §7.3, Lemma 7.19, local calculation for the trace comparison. On the
loading with the first tail red at `p` followed by black colours `i`, the reflected cap
crossings are the product of the inverse scalars in (7.27) times the red crossings and
the rectangular Mackey passage under the window, in that order. -/
theorem hflip_midCross_firstRed_pass (d p : ℕ) (s : Seq (stendhalWeight ℓ ν))
    (hpos : p = midPos j s) (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, s.lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a)) :
    hflip (((List.range' p d).reverse.map C).prod * E s) =
      (∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
        (E s * (ψw (List.range' (p + N) d) * ψw (blockPassWord p d N))) := by
  rw [midCross_firstRed_pass d p s hpos i hb hi (E s) ((KLRAlgebra.eSum_idem _).eq),
    hflip_smul, hflip_mul, KLRAlgebra.hflip_ψw, List.reverse_reverse, ψw_blockPassWord_succ]
  simp only [KLRAlgebra.eSum, hflip_sum, hflip_e]

end Categorification.Stendhal.CupCap
