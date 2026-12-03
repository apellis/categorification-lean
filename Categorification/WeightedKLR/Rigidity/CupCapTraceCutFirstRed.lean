/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeySubquot
import Categorification.WeightedKLR.Rigidity.CupCapMidRelBraidCases
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutBlockPass
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutShuffle

/-!
# The first tail red crossing the outgoing black strands

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. When the first
tail red crosses a consecutive block of outgoing black strands, relation (7.27) for
the cap contributes one inverse cup scalar for each strand. After reflection the
suffix diagram factors into the residual crossings to the right of the first red,
the crossings with the red itself, and the passage across the window. This computes the local passage used in the leading Mackey term.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open Equiv TypeA

private theorem firstRed_reduced_reverse {m : ℕ} {ρ : List ℕ} (h : IsReduced m ρ) :
    IsReduced m ρ.reverse :=
  ⟨validWord_reverse.2 h.1, by rw [List.length_reverse, wordProd_reverse, length_inv, h.2]⟩

private theorem zero_not_mem_firstRed_remainder {m : ℕ} (hm : 0 < m) {ρ : List ℕ}
    (hr : IsReduced m ρ) (hfix : wordProd m ρ ⟨0, hm⟩ = ⟨0, hm⟩) : 0 ∉ ρ := by
  induction ρ with
  | nil => simp
  | cons q ρ ih =>
    let w := wordProd m (q :: ρ)
    have htail : ValidWord m ρ := fun a ha => hr.1 a (List.mem_cons_of_mem q ha)
    have hq : q + 1 < m := hr.1 q (by simp)
    have hcancel : sadj m q * w = wordProd m ρ := by simp [w, wordProd_cons, ← mul_assoc]
    have hlen := hr.2
    change (q :: ρ).length = length m w at hlen
    rw [List.length_cons] at hlen
    have hle := length_wordProd_le htail
    have hqne : q ≠ 0 := by
      rintro rfl
      have hinv : w⁻¹ ⟨0, hm⟩ = ⟨0, hm⟩ := by
        calc
          _ = w⁻¹ (w ⟨0, hm⟩) := congrArg (fun x => w⁻¹ x) hfix.symm
          _ = _ := by simp
      have hlt : w⁻¹ ⟨0, hm⟩ < w⁻¹ ⟨0 + 1, hq⟩ := by
        have hne : w⁻¹ ⟨0, hm⟩ ≠ w⁻¹ ⟨0 + 1, hq⟩ :=
          w⁻¹.injective.ne (by simp [Fin.ext_iff])
        rw [hinv] at hne ⊢
        exact Fin.lt_def.2 (Nat.pos_of_ne_zero (fun he => hne (Fin.ext he.symm)))
      have hdesc := length_sadj_mul_of_lt hq hlt
      rw [hcancel] at hdesc
      omega
    have hr' : IsReduced m ρ := by
      refine ⟨htail, ?_⟩
      have hlen' := length_sadj_mul_le q (wordProd m ρ)
      change length m w ≤ _ at hlen'
      omega
    have hfix' : wordProd m ρ ⟨0, hm⟩ = ⟨0, hm⟩ := by
      rw [← hcancel, Perm.mul_apply, show w ⟨0, hm⟩ = _ from hfix,
        sadj_apply_of_ne _ (by simpa using hqne.symm) (by simp)]
    simpa only [List.mem_cons, not_or] using And.intro hqne.symm (ih hr' hfix')

/-- In the suffix shuffle for Webster v3, Lemma 7.19, the first tail red starts after
the `d` outgoing strands and ends in position zero. Its reduced KLR lift factors through
their `d` crossings with that red. The residual word uses only crossings strictly
to its right, and the Coxeter lengths add. -/
theorem ψw_suffixShuffle_firstRed {I k : Type*} [DecidableEq I] [CommRing k]
    {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I} {d r : ℕ}
    {h : d + r = ν.card} (w : Perm (Fin ν.card)) (hw : IsShuffle h w⁻¹) (hd : d < ν.card)
    (hred : (w ⟨d, hd⟩).val = 0) :
    ∃ v : Perm (Fin ν.card), v * wordProd ν.card (List.range' 0 d) = w ∧
      v ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ 0 ∉ canWord ν.card v ∧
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
  have hvfix : v ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    change w (u⁻¹ ⟨0, by omega⟩) = _
    calc
      w (u⁻¹ ⟨0, by omega⟩) = w ⟨d, hd⟩ := by rw [← hz]; simp
      _ = _ := Fin.ext hred
  refine ⟨v, hρ ▸ huv, hvfix, zero_not_mem_firstRed_remainder (by omega)
    (isReduced_canWord _ _) (by rwa [wordProd_canWord]), hlen, ?_⟩
  rw [← hρ, ← ψw_append]
  apply hflip_injective
  rw [hflip_ψw, hflip_ψw]
  apply ψw_eq_of_isReduced_isShuffle (firstRed_reduced_reverse (isReduced_canWord _ _))
    (firstRed_reduced_reverse hvred)
  · rw [wordProd_reverse, wordProd_reverse, wordProd_canWord, hprod]
  · rwa [wordProd_reverse, wordProd_canWord]

/-- Lift the suffix factorization past its fixed prefix. The suffix weight and the
restricted shuffle can have separately presented cardinalities. The resulting
word has the correct inverse permutation and the same KLR lift as the inverse
shuffle, as used in Webster v3, Lemma 7.19, trace half. -/
theorem ψw_shufWord_reverse_eq_firstRed_of_blockPerm
    {I k : Type*} [DecidableEq I] [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
    {A D μ : Multiset I} {p d n : ℕ} (u : Shuffle (Seq.card_add' A D))
    (hn : p + n = (A + D).card) (hμ : n = μ.card) (hD : d + D.card = n)
    (v : Perm (Fin n)) (hv : IsShuffle hD v) (hu : u.1 = blockPerm hn 1 v)
    (hd : d < n) (hred : (v⁻¹ ⟨d, hd⟩).val = 0) :
    ∃ ρ : List ℕ, 0 ∉ ρ ∧ IsReduced μ.card (ρ ++ List.range' 0 d) ∧
      wordProd (A + D).card (shiftWord p (ρ ++ List.range' 0 d)) = u.1⁻¹ ∧
      (ψw (shufWord u).reverse : KLRAlgebra k Q (A + D)) =
        ψw (shiftWord p (ρ ++ List.range' 0 d)) := by
  subst n
  obtain ⟨b, hb, _, hzero, hlen, _⟩ :=
    ψw_suffixShuffle_firstRed (Q := Q) v⁻¹ (by simpa only [inv_inv] using hv) hd hred
  let ρ := canWord μ.card b
  have hrange : ValidWord μ.card (List.range' 0 d) := by
    have h := (isReduced_blockPassWord 0 d 1 (m := μ.card) (by omega)).validWord
    simpa [blockPassWord, List.range'_one] using h
  have hprod : wordProd μ.card (ρ ++ List.range' 0 d) = v⁻¹ := by
    dsimp only [ρ]
    rw [wordProd_append, wordProd_canWord]
    exact hb
  have hlocal : IsReduced μ.card (ρ ++ List.range' 0 d) := by
    refine ⟨validWord_append.2 ⟨validWord_canWord _ _, hrange⟩, ?_⟩
    rw [hprod, List.length_append, List.length_range']
    exact (congrArg (· + d) (length_canWord _ _)).trans hlen
  have hglobal : IsReduced (A + D).card (shiftWord p (ρ ++ List.range' 0 d)) := by
    have hempty : IsReduced p [] := ⟨validWord_nil _, by simp⟩
    simpa only [List.nil_append] using hempty.append_shiftWord hn hlocal
  have hperm : wordProd (A + D).card (shiftWord p (ρ ++ List.range' 0 d)) = u.1⁻¹ := by
    rw [wordProd_shiftWord hn hlocal.validWord, hprod, hu, blockPerm_inv, inv_one]
  refine ⟨ρ, hzero, hlocal, hperm, ?_⟩
  have hf : (ψw (shufWord u) : KLRAlgebra k Q (A + D)) =
      ψw (shiftWord p (ρ ++ List.range' 0 d)).reverse :=
    ψw_eq_of_isReduced_isShuffle (shufWord_spec u).1 (firstRed_reduced_reverse hglobal)
      (by rw [(shufWord_spec u).2, wordProd_reverse, hperm, inv_inv])
      (by rw [(shufWord_spec u).2]; exact u.2)
  simpa only [hflip_ψw, List.reverse_reverse] using congrArg hflip hf

/-- In the first-red passage, the outgoing strand at index `a` is immediately to the
right of its original position after it crosses the red. This identifies its label in
the factorization used in Webster v3, §7.3, proof of Lemma 7.19. -/
theorem firstRed_pass_lbl {I R : Type*}
    {A D ν ν' : Multiset (I ⊕ R)} (q : MackeyQuad ν ν' A D) (s : Seq (A + D))
    (ρ : List ℕ) (l : Seq q.α) (o : Seq q.γ) (r : Seq D)
    (hroom : q.α.card + q.γ.card < (A + D).card)
    (hbottom : (wordProd (A + D).card (ρ ++ List.range' q.α.card q.γ.card))⁻¹ • s =
      (seqCast q.h₃ (l.append o)).append r)
    (a : Fin q.γ.card) :
    (wordProd (A + D).card ρ.reverse • s).lbl ⟨q.α.card + 1 + a.val, by omega⟩ =
      o.lbl a := by
  let p := q.α.card
  let d := q.γ.card
  let n := (A + D).card
  let w := wordProd n (List.range' p d)
  let b := (seqCast q.h₃ (l.append o)).append r
  have hmid : wordProd n ρ.reverse • s = w • b := by
    rw [← show _ = b from hbottom, wordProd_append, mul_inv_rev, ← mul_smul,
      show wordProd n (List.range' p d) = w from rfl, ← mul_assoc, mul_inv_cancel, one_mul,
      wordProd_reverse]
  have hword : blockPassWord p d 1 = List.range' p d := by
    simp [blockPassWord, List.range'_one]
  have hval (a : Fin d) (x : Fin n) (hx : x.val = p + a.val) :
      (w x).val = p + 1 + a.val := by
    rw [show w = wordProd n (blockPassWord p d 1) from congrArg (wordProd n) hword.symm,
      wordProd_blockPassWord_val p d 1 (by dsimp [p, d, n]; omega)]
    have ha := a.isLt
    rw [ite_eq_left (by omega)]
    omega
  let x := Seq.posL D (Fin.cast (congrArg Multiset.card q.h₃) (Seq.posR q.α a))
  have hx : x.val = p + a.val := rfl
  have hpos : w x = ⟨p + 1 + a.val, by dsimp [p, d, n] at *; omega⟩ :=
    Fin.ext (hval a x hx)
  have hb : b.lbl x = o.lbl a := by
    change ((seqCast q.h₃ (l.append o)).append r).1 (Seq.posL D _) = _
    rw [Seq.append_posL, seqCast_apply]
    rw [show Fin.cast (congrArg Multiset.card q.h₃).symm
        (Fin.cast (congrArg Multiset.card q.h₃) (Seq.posR q.α a)) = Seq.posR q.α a
      from Fin.ext rfl, Seq.append_posR]
  change (wordProd n ρ.reverse • s).lbl ⟨p + 1 + a.val, by dsimp [p, d, n] at *; omega⟩ = _
  rw [hmid, ← hpos]
  change b.lbl (w.symm (w x)) = _
  rwa [Equiv.symm_apply_apply]

/-- When the outgoing weight is black, the labels in the first-red passage define a
sequence of black colours, indexed by the outgoing strands in their bottom order. -/
theorem exists_firstRed_pass_colours {I R : Type*}
    {A D ν ν' : Multiset (I ⊕ R)} (q : MackeyQuad ν ν' A D) (s : Seq (A + D))
    (ρ : List ℕ) (l : Seq q.α) (o : Seq q.γ) (r : Seq D)
    (hroom : q.α.card + q.γ.card < (A + D).card)
    (hbottom : (wordProd (A + D).card (ρ ++ List.range' q.α.card q.γ.card))⁻¹ • s =
      (seqCast q.h₃ (l.append o)).append r)
    (hblack : ∀ x ∈ q.γ, x.isLeft) :
    ∃ i : Fin q.γ.card → I, ∀ a, (wordProd (A + D).card ρ.reverse • s).lbl
      ⟨q.α.card + 1 + a.val, by omega⟩ = .inl (i a) := by
  have hcolour (a : Fin q.γ.card) : ∃ b : I, o.lbl a = .inl b := by
    have hm : o.lbl a ∈ q.γ :=
      (congrArg (fun μ => o.lbl a ∈ μ) o.2).mp (Multiset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩)
    have ha := hblack _ hm
    rcases hl : o.lbl a with b | u
    · exact ⟨b, rfl⟩
    · simp [hl] at ha
  choose i hi using hcolour
  exact ⟨i, fun a => (firstRed_pass_lbl q s ρ l o r hroom hbottom a).trans (hi a)⟩

/-- With a compatible bottom loading, the scalar factors contributed by the
first-red passage multiply over the outgoing weight of the Mackey datum.
This identifies the product of inverse cup scalars in the trace comparison of
Webster v3, §7.3, proof of Lemma 7.19, independently of the residual suffix word. -/
theorem prod_firstRed_pass_eq_prod_outgoing {I R M : Type*} [CommMonoid M]
    {A D ν ν' : Multiset (I ⊕ R)} (q : MackeyQuad ν ν' A D) (s : Seq (A + D))
    (ρ : List ℕ) (l : Seq q.α) (o : Seq q.γ) (r : Seq D)
    (hroom : q.α.card + q.γ.card < (A + D).card)
    (hbottom : (wordProd (A + D).card (ρ ++ List.range' q.α.card q.γ.card))⁻¹ • s =
      (seqCast q.h₃ (l.append o)).append r)
    (i : Fin q.γ.card → I)
    (hi : ∀ a, (wordProd (A + D).card ρ.reverse • s).lbl
      ⟨q.α.card + 1 + a.val, by omega⟩ = .inl (i a))
    (f : I → M) :
    (∏ a, f (i a)) = (q.γ.map (Sum.elim f (fun _ => 1))).prod := by
  have hlabel (a : Fin q.γ.card) : o.lbl a = Sum.inl (i a) :=
    (firstRed_pass_lbl q s ρ l o r hroom hbottom a).symm.trans (hi a)
  let F : I ⊕ R → M := Sum.elim f (fun _ => 1)
  calc
    (∏ a, f (i a)) = ∏ a, F (o.lbl a) :=
      Finset.prod_congr rfl fun a _ => (congrArg F (hlabel a)).symm
    _ = _ := by
      change ((Finset.univ.val : Multiset (Fin q.γ.card)).map (F ∘ o.lbl)).prod = _
      rw [← Multiset.map_map, o.2]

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

private theorem midCross_mul_on_loading (s : Seq (stendhalWeight ℓ ν)) (q : ℕ)
    (Z : Rp) (hZ : E s * Z = Z) :
    C q * Z = midCrossAt j hj Q Λ Λc ν ν₀ s q * Z ∧
      E (sadj m q • s) * (C q * Z) = C q * Z := by
  have h : C q * Z = midCrossAt j hj Q Λ Λc ν ν₀ s q * Z := by
    calc
      C q * Z = C q * (E s * Z) := congrArg (C q * ·) hZ.symm
      _ = _ := by rw [← mul_assoc, midCross_mul_eSum]
  exact ⟨h, by rw [h, ← mul_assoc, eSum_mul_midCrossAt]⟩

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
    obtain ⟨hcut, hsupport⟩ := midCross_mul_on_loading s p Z hZ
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

private theorem midCross_suffix_firstRed_pass (ρ : List ℕ) (d p : ℕ)
    (s : Seq (stendhalWeight ℓ ν)) (hpos : p = midPos j s)
    (hρ : ∀ q ∈ ρ, p < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, (wordProd m ρ.reverse • s).lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a))
    (Z : Rp) (hZ : E s * Z = Z) :
    (((ρ ++ List.range' p d).reverse.map C).prod * Z) =
      (∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
        (ψw (blockPassWord p d (N + 1)).reverse * (ψw (ρ.map (· + N)).reverse * Z)) := by
  induction ρ generalizing s Z with
  | nil =>
    simpa only [List.nil_append, List.map_nil, List.reverse_nil, ψw_nil, one_mul]
      using midCross_firstRed_pass d p s hpos i hb (by simpa using hi) Z hZ
  | cons q ρ ih =>
    obtain ⟨hq, hqm⟩ := hρ q (by simp)
    let s' := sadj m q • s
    have hpos' : p = midPos j s' := hpos.trans (midPos_sadj_of_far j s hqm (Or.inr (by omega))).symm
    have hlanding : wordProd m (q :: ρ).reverse • s = wordProd m ρ.reverse • s' := by
      rw [List.reverse_cons, wordProd_append, wordProd_singleton, mul_smul]
    obtain ⟨hcut, hsupport⟩ := midCross_mul_on_loading s q Z hZ
    have hfirst : C q * Z = ψ (q + N) * Z := by
      rw [hcut, midCrossAt_of_far s hqm (by omega) (by omega), mul_assoc, hZ,
        crossPos, ite_eq_right (by omega)]
    rw [List.cons_append, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_assoc,
      ih s' hpos' (fun a ha => hρ a (List.mem_cons_of_mem _ ha)) (by rwa [← hlanding])
        (C q * Z) hsupport,
      hfirst, List.map_cons, List.reverse_cons, ψw_append, ψw_cons, ψw_nil, mul_one, mul_assoc]

/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. After peeling off the first red,
the residual word `ρ` acts entirely to its right. On the reflected cap its crossings
are translated by the window width. Only the `d` crossings of the red with the
outgoing black strands contribute inverse cup scalars. -/
theorem hflip_midCross_suffix_firstRed_pass (ρ : List ℕ) (d p : ℕ)
    (s : Seq (stendhalWeight ℓ ν)) (hpos : p = midPos j s)
    (hρ : ∀ q ∈ ρ, p < q ∧ q + 1 < m)
    (i : Fin d → I) (hb : ∀ a : Fin d, p + 1 + a.val < m)
    (hi : ∀ a : Fin d, (wordProd m ρ.reverse • s).lbl ⟨p + 1 + a.val, hb a⟩ = .inl (i a)) :
    hflip (((ρ ++ List.range' p d).reverse.map C).prod * E s) =
      (∏ a, Ring.inverse (cupScalar Q ν₀ (i a))) •
        (E s * ψw (ρ.map (· + N)) * (ψw (List.range' (p + N) d) * ψw (blockPassWord p d N))) := by
  rw [midCross_suffix_firstRed_pass ρ d p s hpos hρ i hb hi (E s) ((KLRAlgebra.eSum_idem _).eq),
    hflip_smul, hflip_mul, hflip_mul, KLRAlgebra.hflip_ψw, KLRAlgebra.hflip_ψw,
    List.reverse_reverse, List.reverse_reverse, ψw_blockPassWord_succ]
  simp only [KLRAlgebra.eSum, hflip_sum, hflip_e]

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
  simpa only [List.nil_append, List.map_nil, ψw_nil, mul_one]
    using hflip_midCross_suffix_firstRed_pass [] d p s hpos (by simp) i hb (by simpa using hi)

end Categorification.Stendhal.CupCap
