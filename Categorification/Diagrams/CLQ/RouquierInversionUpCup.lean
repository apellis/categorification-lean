/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Diagrams.CLQ.RouquierInversionUp
import Categorification.Diagrams.CLQ.MixedR3Sl2
import Categorification.Diagrams.CLQ.BubbleSlidesEq
import Categorification.Algebra.BrundanInverseTransfer

/-!
# Brundan's leftward cup for the adjunction `E_i ⊣ F_i` in `U_Q(g)`

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.14) and (1.18),
for the downward strands `F_i` of Cautis–Lauda's `U_Q(g)` (arXiv:1111.1431v3, Definition 1.1,
`r = 1`; `CLQ.pres RD k sc`) with the cups and caps of the adjunction `E_i ⊣ F_i`
(`CLQ.sumInvTo_sigmaUp`, `CLQ.sumInvFrom_sigmaUp`). Brundan's leftward cup is the cup
`1 → F_i E_i` of the other adjunction, `cup (dn i)`:

* `CLQ.sumInvTo_sigmaUp_g'_last` (`⟨i, λ⟩ < 0`): the last entry `1 → F_i E_i` of the inverse of
  (1.8) is the cup `cup (dn i)`; the other bubbles of the triangular change of summands have
  negative degree;
* `CLQ.dg_cupUp_dots_crossl` (`⟨i, λ⟩ ≥ 0`): the cup `1 → E_i F_i` with `⟨i, λ⟩` dots on its
  upward leg followed by `crossl` is minus the cup `cup (dn i)` (the top case of Lauda's curl
  relation, Proposition 5.4; compare `CLQ.dg_cupUp_crossl_eq_zero`);
* `CLQ.cupUp_comp_neg_sumInvFrom_f'` (`⟨i, λ⟩ ≥ 0`): hence Brundan's formula (1.18),
  `σ' ∘ (x^{⟨i, λ⟩} η)`, is the cup `cup (dn i)`.
-/

noncomputable section

namespace Categorification.KL3.Diagram.CLQ

open CategoryTheory CategoryTheory.Limits StringDiagrams QuantumGroup UDot Presentation
  Categorification.TwoRep

universe w u v

variable {I : Type u} {C : CartanDatum I} {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {RD : WeightDatum C X Y} {k : Type w} [CommRing k] {sc : CL.CLScalars C k}

/-- The cup `1 → F_i E_i` (`cup (dn i)`): the unit of the adjunction `F_i ⊣ E_i`. -/
abbrev cupDn0 (lam : X) (i : I) :
    (pres RD k sc).obj (ob RD lam []) ⟶ (pres RD k sc).obj (ob RD lam [dn i, up i]) :=
  NF.dg (pres RD k sc) lam [] [dn i, up i] [([], .cup (dn i), [])]

variable (lam : X) (i : I)

/-- **The last entry of the inverse of (1.8) is the cup `1 → F_i E_i`** (Brundan,
arXiv:1501.00350v1, (1.14), in `U_Q(g)` for `E_i ⊣ F_i`, `⟨i, λ⟩ < 0`). -/
theorem sumInvTo_sigmaUp_g'_last (hn : ip RD i lam < 0) :
    (sumInvTo_sigmaUp (RD := RD) (k := k) (sc := sc) i lam hn.le).g'
      ((-ip RD i lam).toNat - 1) = cupDn0 lam i := by
  have key : ∀ {a b : (pres RD k sc).obj (ob RD lam [dn i, up i]) ⟶
      (pres RD k sc).obj (ob RD lam [up i, dn i])} (h : a = b)
      (e : SumInvTo (-b) (capUp RD k sc i lam) (-ip RD i lam).toNat =
        SumInvTo (-a) (capUp RD k sc i lam) (-ip RD i lam).toNat)
      (S : SumInvTo (-a) (capUp RD k sc i lam) (-ip RD i lam).toNat),
      (e.mpr S).g' = S.g' := by
    intro a b h e S; subst h; rfl
  unfold sumInvTo_sigmaUp
  rw [key (dg_sigmaUpLs RD k sc i lam).symm]
  change ∑ t ∈ Finset.range (-ip RD i lam).toNat,
      NF.cwU (pres RD k sc) lam i (ip RD i lam - 1 + ((t : ℤ) - ((-ip RD i lam).toNat - 1 : ℕ))) ≫
        betaFE RD k sc i lam t = _
  rw [Finset.sum_eq_single ((-ip RD i lam).toNat - 1)]
  · rw [show ip RD i lam - 1 + ((((-ip RD i lam).toNat - 1 : ℕ) : ℤ) -
        ((-ip RD i lam).toNat - 1 : ℕ)) = ip RD i lam - 1 by ring, cwU_deg0, Category.id_comp,
      betaFE, show (-ip RD i lam).toNat - 1 - ((-ip RD i lam).toNat - 1) = 0 by omega]
    rfl
  · intro t ht hne
    have ht' := Finset.mem_range.1 ht
    rw [cwU_eq_zero RD k sc lam i _ (by omega), zero_comp]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The top case of the curl relation** (Lauda, Proposition 5.4): for `n = ⟨i, λ⟩ ≥ 0`, the
cup `1 → E_i F_i` with `n` dots on its upward leg followed by `crossl` is minus the cup
`1 → F_i E_i`: the right curl with `n` dots on its loop is minus the strand (the degree-zero
bubble is `1`). -/
theorem dg_cupUp_dots_crossl (hn : 0 ≤ ip RD i lam) :
    NF.dg (pres RD k sc) lam [] [dn i, up i]
      ([([], .cup (up i), [])] ++ List.replicate (ip RD i lam).toNat ([], .dot (up i), [dn i]) ++
        crosslL i i) = -cupDn0 lam i := by
  set c := (ip RD i lam).toNat with hc
  have hP : NF.plcL (pres RD k sc) lam [dn i] [] [up i] [up i]
      (ptrR RD k sc lam i (nhDotR RD k sc (wt RD lam [dn i]) i c ≫
        nhCross RD k sc (wt RD lam [dn i]) i)) =
      NF.dg (pres RD k sc) lam [dn i, up i] [dn i, up i]
        ([([dn i, up i], .cup (up i), [])] ++
          List.replicate c ([dn i, up i], .dot (up i), [dn i]) ++
          [([dn i], .cross true i i, [dn i]), ([dn i, up i], .cap (dn i), [])]) := by
    rw [nhDotR, nhCross, NF.dg_comp (by schain) (by schain), ptrR_dg, NF.plcL_dg_nil]
    congr 1
    lnf
  have hR : ptrR RD k sc lam i (nhDotR RD k sc (wt RD lam [dn i]) i c ≫
      nhCross RD k sc (wt RD lam [dn i]) i) = -𝟙 _ := by
    rw [ptrR_nhDotR_nhCross]
    have h1 : ((c : ℤ) + -ip RD i lam + 1).toNat = 1 := by omega
    have h0 : ((c : ℤ) + -ip RD i lam - ((0 : ℕ) : ℤ)).toNat = 0 := by omega
    rw [h1, Finset.sum_range_one, h0, Nat.cast_zero, add_zero, cwU_deg0, bubRU_id,
      NF.dotsU_zero, Category.comp_id]
  have hid : NF.plcL (pres RD k sc) lam [dn i] [] [up i] [up i] (𝟙 _) = 𝟙 _ := by
    rw [← NF.dg_nil]; erw [NF.plcL_dg_nil]; exact NF.dg_nil lam _
  rw [hR] at hP
  erw [map_neg, hid] at hP
  have e : cupDn0 lam i ≫
      NF.dg (pres RD k sc) lam [dn i, up i] [dn i, up i]
        ([([dn i, up i], .cup (up i), [])] ++
          List.replicate c ([dn i, up i], .dot (up i), [dn i]) ++
          [([dn i], .cross true i i, [dn i]), ([dn i, up i], .cap (dn i), [])]) =
      NF.dg (pres RD k sc) lam [] [dn i, up i]
        ([([], .cup (dn i), [])] ++ ([([dn i, up i], .cup (up i), [])] ++
          List.replicate c ([dn i, up i], .dot (up i), [dn i]) ++
          [([dn i], .cross true i i, [dn i]), ([dn i, up i], .cap (dn i), [])])) :=
    NF.dg_comp (by schain) (by schain)
  rw [← hP, Preadditive.comp_neg] at e
  erw [Category.comp_id] at e
  simp only [crosslL]
  dstepQ [([], .cup (up i), [])]
    [([dn i], .cross true i i, [dn i]), ([dn i, up i], .cap (dn i), [])] [] []
    (NF.dg_swap_rep (pres RD k sc) lam [] [] [dn i] (.cup (dn i)) (.dot (up i)) rfl c)
  dstepQ [] (List.replicate c ([dn i, up i], .dot (up i), [dn i]) ++
      [([dn i], .cross true i i, [dn i]), ([dn i, up i], .cap (dn i), [])]) [] []
    (NF.dg_swap' (pres RD k sc) lam [] [] [] (.cup (dn i)) (.cup (up i))).symm
  refine Eq.trans ?_ e.symm
  congr 1

/-- **Brundan's formula (1.18) in `U_Q(g)`** (`⟨i, λ⟩ ≥ 0`): the cup `1 → E_i F_i` with
`⟨i, λ⟩` dots on its downward strand followed by minus the first entry of the inverse of (1.9)
is the cup `1 → F_i E_i`. -/
theorem cupUp_comp_neg_sumInvFrom_f' (hn : 0 ≤ ip RD i lam) :
    cupUp RD k sc i lam (ip RD i lam).toNat ≫
      (-(sumInvFrom_sigmaUp (RD := RD) (k := k) (sc := sc) i lam hn).f') = cupDn0 lam i := by
  have key : ∀ {a b : (pres RD k sc).obj (ob RD lam [dn i, up i]) ⟶
      (pres RD k sc).obj (ob RD lam [up i, dn i])} (h : a = b)
      (e : SumInvFrom (-b) (cupUp RD k sc i lam) (ip RD i lam).toNat =
        SumInvFrom (-a) (cupUp RD k sc i lam) (ip RD i lam).toNat)
      (S : SumInvFrom (-a) (cupUp RD k sc i lam) (ip RD i lam).toNat),
      (e.mpr S).f' = S.f' := by
    intro a b h e S; subst h; rfl
  unfold sumInvFrom_sigmaUp
  rw [key (dg_sigmaUpLs RD k sc i lam).symm]
  change cupUp RD k sc i lam _ ≫
    (-(-(-NF.dg (pres RD k sc) lam [up i, dn i] [dn i, up i] (crosslL i i)))) = _
  rw [neg_neg, Preadditive.comp_neg, cupUp, cupDotEFLs, dg_dots_cupUp,
    NF.dg_comp (by schain) (by schain), dg_cupUp_dots_crossl lam i hn, neg_neg]

end Categorification.KL3.Diagram.CLQ
