/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackRouqKaroubiQ
import Categorification.WeightedKLR.RedStrands.BlackModuleAdjunctionQ
import Categorification.Diagrams.CLQ.RouquierInversionUpCup

/-!
# Brundan's leftward cup in the completed black action is the unit of `E_i ⊣ F_i`

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.14) and (1.18),
for the black action of Cautis–Lauda's `U_Q(g)` (arXiv:1111.1431v3, Definition 1.1, `r = 1`;
`CLQ.pres RD k sc`) on the additive idempotent completions of the violating quotients
(Webster, arXiv:1309.3796v3, §4.5–4.6, Theorem 4.31).

* `homTrQ_leftUnitQ`: the unit of the second half of the biadjunction of a downward strand, in
  the 1-cell dual, is the cup `CLQ.cupDn0`;
* `blackCompletedAdjunctionOpQ_unit`: hence the unit of `blackCompletedAdjunctionOpQ` is the
  completed action of `CLQ.cupDn0`;
* `blackCompletedSigmaSumInvToQ_g'_last` (`⟨i, ν⟩ < 0`): the last entry of the inverse of (1.8)
  in the completed black action is that unit;
* `blackCompletedSigmaSumInvFromQ_cup` (`0 ≤ ⟨i, ν⟩`): the dotted cup with `⟨i, ν⟩` dots
  followed by minus the first entry of the inverse of (1.9) is that unit (Brundan (1.18)).
-/

noncomputable section

namespace Categorification.Stendhal.DoubleDiagram

open CategoryTheory Bicategory QuantumGroup QuantumGroup.UDot KL3.Diagram StringDiagrams TwoRep
  Idempotents Presentation

universe u v w

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I} {X Y : Type v}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}} {k : Type w} [CommRing k]
  {sc : KL3.Diagram.CL.CLScalars C k}

variable (i : I)

/-- **The unit of `F_i ⊣ E_i` for a downward strand, in the 1-cell dual, is the cup
`1 → F_i E_i`** (`CLQ.cupDn0`). -/
theorem homTrQ_leftUnitQ {μ ν : X} (h : wt RD μ [(false, i)] = ν) :
    homTrQ ((RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ (k := k) i h)
        ⟨dn i, μ⟩ rfl).left)).unit) = CLQ.cupDn0 (RD := RD) (k := k) (sc := sc) ν i := by
  subst h
  obtain ⟨Du, hu, hDu⟩ : ∃ D, (RevBicat.adjunction ((CLQ.biadjColour RD k sc
      (downStrandHomQ (k := k) i (rfl : wt RD μ [(false, i)] = _)) ⟨dn i, μ⟩ rfl).left)).unit =
        (CLQ.pres RD k sc).diag D ∧
      Diagram.layers D = Diagram.layers (Pivotal.cupD (KL3.Diagram.inv RD).toColourDuality
        (⟨dn i, μ⟩ : Col I X)) :=
    ⟨_, rfl, rfl⟩
  unfold homTrQ
  erw [hu]
  rw [CLQ.cupDn0, NF.dg_of (by schain)]
  refine RevBicat.diag_conj_eq' (CLQ.pres RD k sc) Du _ _ _ ?_
  rw [hDu]
  simp [Pivotal.cupD, KL3.Diagram.inv]
  erw [layers_mkD]
  simp [layList, lay, Shape.gen, Shape.dom]
  rfl

variable (P : Presentation (signature RD (fun r => (Λ r).val)) k)
  (hP : ∀ r : (CLQ.pres RD k sc).Rel,
    P.lin (blackMirrorLinear RD (fun r => (Λ r).val) ((CLQ.pres RD k sc).rel r)) = 0)
  {μ ν : X} (h₁ : wt RD μ [(false, i)] = ν) (h₁' : wt RD ν [(true, i)] = μ)

/-- **The unit of `blackCompletedAdjunctionOpQ` is the completed action of the cup
`1 → F_i E_i`** (`CLQ.cupDn0`), framed by `map_id` and `map_comp`. -/
theorem blackCompletedAdjunctionOpQ_unit :
    (blackCompletedAdjunctionOpQ P hP i h₁ h₁').unit =
      eqToHom (completionMap_blackAct_nil P hP ν).symm ≫
        completionMap₂ (blackMapQ P hP (wt_nil RD ν) (wt_dn_up RD i ν)
          (CLQ.cupDn0 (RD := RD) (k := k) (sc := sc) ν i)) ≫
        eqToHom (completionMap_blackAct_dn_up P hP i h₁ h₁').symm := by
  change ((blackActionCompletedQ sc P hP).mapAdjunction (RevBicat.adjunction
    ((CLQ.biadjColour RD k sc (downStrandHomQ (k := k) i h₁) ⟨dn i, μ⟩ rfl).left))).unit.toNatTrans
    = _
  rw [StrictPseudofunctor.mapAdjunction_unit', Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_comp,
    Cat.Hom₂.eqToHom_toNatTrans, Cat.Hom₂.eqToHom_toNatTrans]
  have hm : ((blackActionCompletedQ sc P hP).map₂ (RevBicat.adjunction
      ((CLQ.biadjColour RD k sc (downStrandHomQ (k := k) i h₁) ⟨dn i, μ⟩ rfl).left)).unit
      ).toNatTrans =
      completionMap₂ (blackMapQ P hP (wt_nil RD ν) (wt_dn_up RD i ν)
        (CLQ.cupDn0 (RD := RD) (k := k) (sc := sc) ν i)) :=
    congrArg (fun t => completionMap₂ (blackMapQ P hP (wt_nil RD ν) (wt_dn_up RD i ν) t))
      (homTrQ_leftUnitQ i h₁)
  rw [hm]
  rfl

/-- A conjugated composite with a negated second factor. -/
private theorem comp_neg_conj {D : Type*} [Category D] [Preadditive D] {A B C C' E E' : D}
    (e₀ : A ⟶ B) (a : B ⟶ C) (f : C ≅ C') (b : C ⟶ E) (e₂ : E ⟶ E') :
    (e₀ ≫ a ≫ f.hom) ≫ (-(f.inv ≫ b ≫ e₂)) = e₀ ≫ (a ≫ (-b)) ≫ e₂ := by
  simp

variable {ν₂ : X} (h₂ : wt RD ν [(false, i)] = ν₂) (h₂' : wt RD ν₂ [(true, i)] = ν)
  (x : downStrandRevQ k sc i h₁ ⟶ downStrandRevQ k sc i h₁)
  (hx : homTrQ x = dnDotQ (sc := sc) i μ)
  (τ : downStrandRevQ k sc i h₁ ≫ downStrandRevQ k sc i h₂ ⟶
    downStrandRevQ k sc i h₁ ≫ downStrandRevQ k sc i h₂)
  (hτ : homTrQ τ = dnCrossQ (sc := sc) i μ)

/-- **The last entry of the inverse of (1.8) in the completed black action is the unit of
`blackCompletedAdjunctionOpQ`** (Brundan, arXiv:1501.00350v1, (1.14), `⟨i, ν⟩ < 0`). -/
theorem blackCompletedSigmaSumInvToQ_g'_last (hn : ip RD i ν < 0) :
    (blackCompletedSigmaSumInvToQ P hP i h₁ h₁' h₂ h₂' x hx τ hτ hn.le).g'
        ((-ip RD i ν).toNat - 1) =
      (blackCompletedAdjunctionOpQ P hP i h₁ h₁').unit := by
  rw [blackCompletedAdjunctionOpQ_unit]
  change (eqToIso (completionMap_blackAct_nil P hP ν)).inv ≫
    completionMap₂ (blackMapQ P hP _ _ ((CLQ.sumInvTo_sigmaUp (RD := RD) (k := k) (sc := sc)
      i ν hn.le).g' ((-ip RD i ν).toNat - 1))) ≫
    (eqToIso (completionMap_blackAct_dn_up P hP i h₁ h₁')).inv = _
  rw [CLQ.sumInvTo_sigmaUp_g'_last ν i hn]
  simp

/-- **Brundan's formula (1.18) in the completed black action is the unit of
`blackCompletedAdjunctionOpQ`** (Brundan, arXiv:1501.00350v1, (1.18), `0 ≤ ⟨i, ν⟩`): the dotted cup
of the image adjunction with `⟨i, ν⟩` dots followed by minus the first entry of the inverse of
(1.9). -/
theorem blackCompletedSigmaSumInvFromQ_cup
    (x₂ : downStrandRevQ k sc i h₂ ⟶ downStrandRevQ k sc i h₂)
    (hx₂ : homTrQ x₂ = dnDotQ (sc := sc) i ν) (hn : 0 ≤ ip RD i ν) :
    (((blackActionCompletedQ sc P hP).mapAdjunction (downStrandAdjQ k sc i h₂)).unit ≫
        powComp ((blackActionCompletedQ sc P hP).map₂ x₂) (ip RD i ν).toNat ▷
          (blackActionCompletedQ sc P hP).map _).toNatTrans ≫
      (-(blackCompletedSigmaSumInvFromQ P hP i h₁ h₁' h₂ h₂' x₂ hx₂ τ hτ hn).f') =
      (blackCompletedAdjunctionOpQ P hP i h₁ h₁').unit := by
  have e : completionMap₂ (blackMapQ P hP (wt_nil RD ν) (wt_dn_up RD i ν)
      (CLQ.cupDn0 (RD := RD) (k := k) (sc := sc) ν i)) =
      completionMap₂ (blackMapQ P hP (wt_nil RD ν) (wt_up_dn RD i ν)
        (CLQ.cupUp RD k sc i ν (ip RD i ν).toNat)) ≫
      (-completionMap₂ (blackMapQ P hP (wt_up_dn RD i ν) (wt_dn_up RD i ν)
        (CLQ.sumInvFrom_sigmaUp (RD := RD) (k := k) (sc := sc) i ν hn).f')) := by
    rw [← CLQ.cupUp_comp_neg_sumInvFrom_f' ν i hn]
    rw [blackMap_compQ P hP _ (wt_up_dn RD i ν)]
    rw [blackMap_negQ]
    rw [completionMap₂_comp, completionMap₂_neg]
  rw [toNatTrans_blackCompletedDottedCupQ P hP i h₂ h₂' x₂ hx₂, blackCompletedAdjunctionOpQ_unit,
    e]
  change _ ≫ (-((eqToIso (completionMap_blackAct_up_dn P hP i h₂ h₂').symm).inv ≫
    completionMap₂ (blackMapQ P hP _ _ (CLQ.sumInvFrom_sigmaUp (RD := RD) (k := k) (sc := sc)
      i ν hn).f') ≫ (eqToIso (completionMap_blackAct_dn_up P hP i h₁ h₁')).inv)) = _
  exact comp_neg_conj _ _ (eqToIso (completionMap_blackAct_up_dn P hP i h₂ h₂')).symm _ _

end Categorification.Stendhal.DoubleDiagram
