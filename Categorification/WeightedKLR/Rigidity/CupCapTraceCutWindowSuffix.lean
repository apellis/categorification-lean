/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonLinear
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutResLoadingSplit

/-!
# The window comparison on suffix generators

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. Fix a red-ordered loading
`s` of `λ` whose prefix lies in the first block, a red-ordered window loading `w`, and a
suffix shuffle `u` of the cut at `midPos s` with residual word `ρ`. The plus generator is the
window loading followed by the suffix word and the rectangular passage of the outgoing head
strands across the window, applied to the plus standardization unit of a coefficient `x`. The
cut generator is the pure Mackey suffix class `cutResSuffixLayerValue` of the same `x`.

`windowCommonCornerEquivOfBlock_suffix`: the window comparison sends the class of the plus
generator to the `w`-component of the cut generator. The coefficient enters the plus side
through the loading projection of its inverse cut loading
(`windowCommon_innerUnit_projection`).

## Main results

* `Stendhal.CupCap.windowCommonCornerEquivOfBlock_suffix`.
-/

noncomputable section

namespace Categorification.KLR

open KLRAlgebra

/-- Two blocks of a mapped sequence, read in a common head weight. -/
theorem seqCast_append_map_eq_map_symm {K J P : Type*}
    {cA : K → J} {cP : K → P} {f : J → P} (hfc : f ∘ cA = cP) (hcA : Function.Injective cA)
    {H : Multiset K} {α γ : Multiset J} {αP γP : Multiset P}
    (hC3 : α + γ = H.map cA) (hα : α.map f = αP) (hγ : γ.map f = γP)
    (hP3 : αP + γP = H.map cP) (a : Seq α) (g : Seq γ) :
    seqCast hP3 ((seqCast hα (Seq.map f a)).append (seqCast hγ (Seq.map f g))) =
      Seq.map cP ((Seq.mapEquiv hcA H).symm (seqCast hC3 (a.append g))) := by
  have hαγ : (α + γ).map f = αP + γP := (Multiset.map_add _ _ _).trans (by rw [hα, hγ])
  rw [← Seq.seqCast_map_append hα hγ hαγ a g]
  set aH := (Seq.mapEquiv hcA H).symm (seqCast hC3 (a.append g))
  have hA : Seq.map cA aH = seqCast hC3 (a.append g) :=
    (Seq.mapEquiv hcA H).apply_symm_apply _
  apply Subtype.ext
  funext t
  have hc : Multiset.card (H.map cP) = Multiset.card (H.map cA) := by simp
  have hpt := congrFun (congrArg Subtype.val hA) (Fin.cast hc t)
  rw [seqCast_apply] at hpt
  rw [seqCast_apply, seqCast_apply]
  change f ((a.append g).1 _) = cP (aH.1 _)
  rw [← congrFun hfc]
  change _ = f ((Seq.map cA aH).1 (Fin.cast hc t))
  rw [hpt]
  exact congrArg (fun i => f ((a.append g).1 i)) (Fin.ext rfl)

/-- A window block followed by a mapped tail, read in the inner plus tail weight. -/
theorem seqCast_append_tail_eq {K J P R Wc : Type*}
    {cD : K → J} (hcD : Function.Injective cD) {f : J → P} {cT : R → P} {n2 : K → R}
    {cw : Wc → R} (hfc : f ∘ cD = cT ∘ n2)
    {D0 : Multiset K} {W0 : Multiset Wc} {T : Multiset R} (hW : W0.map cw + D0.map n2 = T)
    {β δ : Multiset J} {βP δP : Multiset P} (hβ0 : β = 0)
    (hC4 : β + δ = D0.map cD) (hβ : (W0.map cw).map cT = βP) (hδ : δ.map f = δP)
    (hP4 : βP + δP = T.map cT) (w : Seq W0) (b : Seq β) (d : Seq δ) :
    seqCast hP4 ((seqCast hβ (Seq.map cT (Seq.map cw w))).append (seqCast hδ (Seq.map f d))) =
      Seq.map cT (Seq.cast hW ((Seq.map cw w).append
        (Seq.map n2 ((Seq.mapEquiv hcD D0).symm (seqCast hC4 (b.append d)))))) := by
  set dT := (Seq.mapEquiv hcD D0).symm (seqCast hC4 (b.append d))
  have hD : Seq.map cD dT = seqCast hC4 (b.append d) :=
    (Seq.mapEquiv hcD D0).apply_symm_apply _
  have hcβ : Multiset.card βP = Multiset.card W0 := by rw [← hβ]; simp
  have hcb : Multiset.card β = 0 := by rw [hβ0]; rfl
  apply Subtype.ext
  funext t
  rw [seqCast_apply]
  by_cases ht : t.val < Multiset.card W0
  · rw [Seq.append_apply_lt _ _ _ (by simp only [Fin.val_cast]; omega), seqCast_apply]
    change cT (cw (w.1 _)) = cT ((Seq.cast hW ((Seq.map cw w).append _)).1 _)
    rw [Seq.cast_apply, Seq.append_apply_lt _ _ _ (by simp only [Fin.val_cast, Multiset.card_map]; omega)]
    exact congrArg (fun i => cT (cw (w.1 i))) (Fin.ext rfl)
  · rw [Seq.append_apply_ge _ _ _ (by simp only [Fin.val_cast]; omega), seqCast_apply]
    change f (d.1 _) = cT ((Seq.cast hW ((Seq.map cw w).append _)).1 _)
    rw [Seq.cast_apply, Seq.append_apply_ge _ _ _ (by simp only [Fin.val_cast, Multiset.card_map]; omega)]
    change _ = cT (n2 (dT.1 _))
    rw [← Function.comp_apply (f := cT), ← congrFun hfc]
    have hhelp (i : Fin (Multiset.card D0)) :
        cD (dT.1 i) = (seqCast hC4 (b.append d)).1 (Fin.cast (Multiset.card_map cD D0).symm i) :=
      congrFun (congrArg Subtype.val hD) (Fin.cast (Multiset.card_map cD D0).symm i)
    rw [Function.comp_apply, hhelp, seqCast_apply,
      Seq.append_apply_ge _ _ _ (by simp only [Fin.val_cast]; omega)]
    exact congrArg (fun i => f (d.1 i)) (Fin.ext (by simp only [Fin.val_cast, Multiset.card_map]; omega))

end Categorification.KLR

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

namespace CupCap

open scoped TensorProduct

private theorem cutLayerIndexCast_mk' {I k : Type*} [DecidableEq I] [CommRing k]
    {a r : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
    {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
    {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
    [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]
    {n n' c : ℕ} (hn : n = n') (x : CutStandard Q Λ θ β N)
    (hx : x ∈ cutMackeyFilt Q Λ θ β N n c)
    (hx' : x ∈ cutMackeyFilt Q Λ θ β N n' c) :
    cutLayerIndexCast Q Λ θ β N hn c (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨x, hx'⟩ := by
  subst n'
  rfl

private theorem subLayer_mk_congr {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {G F : Submodule k V} {v v' : V} (hv : v ∈ G) (hv' : v' ∈ G) (h : v = v') :
    (Submodule.Quotient.mk ⟨v, hv⟩ : SubLayer G F) = Submodule.Quotient.mk ⟨v', hv'⟩ := by
  subst h
  rfl

private theorem cutLayer_cast_eq_indexCast {I k : Type*} [DecidableEq I] [CommRing k]
    {a r : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
    {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
    {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
    [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]
    {n n' : ℕ} (hn : n = n')
    (v : SubLayer (cutMackeyFilt Q Λ θ β N n 0) (cutMackeyFiltLower Q Λ θ β N n 0)) :
    cast (congrArg (fun m => SubLayer (cutMackeyFilt Q Λ θ β N m 0)
      (cutMackeyFiltLower Q Λ θ β N m 0)) hn) v = cutLayerIndexCast Q Λ θ β N hn 0 v := by
  subst n'
  rfl

/-- The cut suffix class as an index cast of the cut Mackey layer map. -/
private theorem cutMackeySuffixLayerValue_eq_indexCast {I k : Type*} [DecidableEq I] [CommRing k]
    {a r : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
    {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
    {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
    [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]
    (l : Seq (Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ) +
      Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β))) (p : ℕ)
    (hp : p ≤ (Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ) +
      Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)).card)
    (q : MackeyQuad (Seq.prefixWt l p hp) (Seq.suffixWt l p hp)
      (Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ))
      (Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)))
    (h₀ : q.β.card = 0) (w : List ℕ)
    (u : Shuffle (Seq.card_add' (Multiset.map (Sum.map (id : I → I) (Fin.castAdd r))
      (stendhalWeight a θ)) (Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
      (stendhalWeight r β)))) (x : N) :
    cutMackeySuffixLayerValue (Q := Q) (Λ := Λ) (θ := θ) (β := β) (N := N) l p hp q h₀ w u x =
      cutLayerIndexCast Q Λ θ β N (Seq.card_prefixWt l p hp) 0
        (cutMackeyLayerMap Q Λ θ β N (Seq.prefixWt l p hp).card 0
          (indMackeyLeftMap (Q := stendhalQ Q Λ) (Seq.prefixWt_add_suffixWt l p hp).symm
            (CutInput Q Λ θ β N) q h₀
            (mackeySuffixTensor (Q := stendhalQ Q Λ) q (Seq.prefixSeq l p hp)
              (Seq.suffixSeq l p hp) w
              (concatIdem (Q := stendhalQ Q Λ) (u.1 • l) • (show CutInput Q Λ θ β N from x))))) := by
  unfold cutMackeySuffixLayerValue
  exact cutLayer_cast_eq_indexCast _ _

private theorem cutMackeyLayerMap_indLayerCastEquiv {I k : Type*} [DecidableEq I] [CommRing k]
    {a r : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
    {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
    {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
    [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] (n c : ℕ)
    (y : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c)) :
    cutMackeyLayerMap Q Λ θ β N n c (indLayerCastEquiv Q Λ θ β N n c y) =
      cutMackeyLayerMap Q Λ θ β N n c y := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

private theorem indLayerCastEquiv_symm_apply_eq' {I k : Type*} [DecidableEq I] [CommRing k]
    {a r : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
    {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
    {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
    (n c : ℕ)
    (y : IndMackeyLayer (stendhalQ Q Λ)
      (Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ))
      (Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β))
      (CutInput Q Λ θ β N) n c) :
    (indLayerCastEquiv Q Λ θ β N n c).symm y = y := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δP" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) (ν₀ + γ))
set_option hygiene false in
local notation "αC" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δC" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (ℓ - j) γ)

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Yc" => CutInput Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ
set_option hygiene false in
local notation "Rx" => PlusRes j hj Q Λ Λc θ γ ν₀ X

variable (s : Seq (stendhalWeight ℓ (θ + γ)))
  (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

set_option hygiene false in
local notation "nP" => Multiset.card (windowPrefixWt j hj ν₀ s)
set_option hygiene false in
local notation "cN" => Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "nC" => Multiset.card (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s))
set_option hygiene false in
local notation "hC" => Seq.card_prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "preC" => Seq.prefixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "sufC" => Seq.suffixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "q₁" => (cutLeadingQuad j hj θ γ s h).1
set_option hygiene false in
local notation "T'" => topOneCornerEquiv (cutLeadingQuad j hj θ γ s h).1 Yc
  (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
set_option hygiene false in
local notation "WL" => windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s
set_option hygiene false in
local notation "Ξc" => indMackeyLeftMap (Q := Sc)
  (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm Yc
  (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2
set_option hygiene false in
local notation "Cl" => cutLayerAct (Q := Q) (Λ := cutLabels j hj Λ) (θ := θ) (β := γ) hQ
  (N := Rx)
  (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
    (cutLoading j hj θ γ s)) 0
set_option hygiene false in
local notation "CW" => cutWindowCorner Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ)
  (ν₀ := ν₀) X hQ s
set_option hygiene false in
local notation "plusGen" w:max ρ:max x:max =>
  cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
    (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
      (e (windowLoading j hj θ γ ν₀ s w) * ψw (shiftWord (midPos j s + cN) ρ) *
        ψw (blockPassWord (midPos j s) (q₁).γ.card cN)))
    (plusStandardUnit (N := X) hQ x)

/-- The cut Mackey class of the identity-shuffle span element of a suffix tensor, moved
by the window corner, is the window corner of the pure suffix class. -/
theorem cutWindowCorner_suffix_topOne (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s)
    (ρ : List ℕ) (u : Shuffle (Seq.card_add' αC δC)) (x : X)
    (n : botCorner Sc q₁ Yc)
    (hn : (n : Yc) = concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • (show Yc from x)) :
    CW (tensorOfKLR Q Λc ν₀ (e w))
        (cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0
          (cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0
            ((indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0).symm
              (Ξc (T' (BalancedTensor.tmul (topSecondProj (q := q₁) (ψw ρ)) n)).1)))) =
      CW (tensorOfKLR Q Λc ν₀ (e w))
        (cutResSuffixLayerValue X ⟨s, hsr⟩ h ρ u (show Rx from x)) := by
  let l := cutLoading j hj θ γ s
  let aC := indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0
  let πC := cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0
  let bC := cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0
  have hzl := preservesMackeyFilt_e (Q := Sc) (n := nC) (n'' := Multiset.card αC) l
  have hz' := preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC) l
  let y : MackeyLeftInd Sc Yc q₁ :=
    (T' (BalancedTensor.tmul (topSecondProj (q := q₁) (ψw ρ)) n) : MackeyLeftInd Sc Yc q₁)
  let V := aC.symm (Ξc y)
  have hT := mackeySuffixTensor_eq_loaded_topOne q₁ (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
    preC sufC ρ n
  have hE := indMackeyLeftMap_cutLoading_e_smul X s (cutLeadingQuad j hj θ γ s h) y
  have hA : Ξc (mackeySuffixTensor (Q := Sc) q₁ preC sufC ρ (n : Yc)) =
      aC (indLayerAct (N := Rx) hzl 0 V) :=
    ((congrArg Ξc hT).trans hE).trans
      ((congrArg (indMackeyLayerAct Yc (e l) hzl 0) (aC.apply_symm_apply (Ξc y))).symm.trans
        (indLayerCastEquiv_act hzl 0 V).symm)
  have hR1 := cutResSuffixLayerValue_eq X ⟨s, hsr⟩ h ρ u (show Rx from x)
  have hb : cutMackeySuffixLayerValue (k := k) (Q := Q) (Λ := cutLabels j hj Λ) (N := Rx)
        (cutLoading j hj θ γ s) (midPos j s) (midPos_le_card_cut (j := j) s)
        (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2 ρ u x =
      cutMackeySuffixLayerValue (k := k) (Q := Q) (Λ := cutLabels j hj Λ) (N := Rx)
        (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut (j := j) s)
        (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2 ρ u x := rfl
  have hR2 := cutMackeySuffixLayerValue_eq_indexCast (k := k) (Q := Q) (Λ := cutLabels j hj Λ)
    (N := Rx) (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut (j := j) s)
    (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2 ρ u x
  have hR := hR1.trans (hb.trans hR2)
  have h1 : bC (πC (Ξc (mackeySuffixTensor (Q := Sc) q₁ preC sufC ρ
        (concatIdem (Q := Sc) (u.1 • l) • (show Yc from x))))) =
      bC (πC (Ξc (mackeySuffixTensor (Q := Sc) q₁ preC sufC ρ (n : Yc)))) :=
    congrArg (fun t => bC (πC (Ξc (mackeySuffixTensor (Q := Sc) q₁ preC sufC ρ t)))) hn.symm
  have h2 : bC (πC (Ξc (mackeySuffixTensor (Q := Sc) q₁ preC sufC ρ (n : Yc)))) =
      bC (πC (aC (indLayerAct (N := Rx) hzl 0 V))) :=
    congrArg (fun t => bC (πC t)) hA
  have h3 : bC (πC (aC (indLayerAct (N := Rx) hzl 0 V))) =
      bC (πC (indLayerAct (N := Rx) hzl 0 V)) :=
    congrArg bC (cutMackeyLayerMap_indLayerCastEquiv nC 0 _)
  have h4 := congrArg bC (cutMackeyLayerMap_act hQ hzl 0 V)
  have h5 := cutLayerIndexCast_act hQ hC hzl hz' 0 (πC V)
  have hR' : cutResSuffixLayerValue X ⟨s, hsr⟩ h ρ u (show Rx from x) =
      Cl (bC (πC V)) :=
    hR.trans (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  have hidem : CW (tensorOfKLR Q Λc ν₀ (e w)) (Cl (bC (πC V))) =
      CW (tensorOfKLR Q Λc ν₀ (e w)) (bC (πC V)) :=
    LinearMap.congr_arg (f := cutStandardLayerMap (plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc)
      (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X (tensorOfKLR Q Λc ν₀ (e w)))
      (midPos j s) 0)
      (cutLayerAct_e_idem (hQ := hQ) (c := 0) (l := l) (y := bC (πC V)))
  exact hidem.symm.trans (congrArg (fun z => CW (tensorOfKLR Q Λc ν₀ (e w)) z) hR'.symm)

include hs in
/-- The plus suffix generator does not change when its coefficient is replaced by the
component at its inverse cut loading. -/
theorem plusGen_eq_of_cutProjection (w : Seq (stendhalWeight 2 ν₀)) (ρ : List ℕ)
    (hρ : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s + 0)
      (midPos_le_card_cut s)).card ρ)
    (u : Shuffle (Seq.card_add' αC δC))
    (hu : u.1 = (wordProd (αC + δC).card (shiftWord (midPos j s) ρ))⁻¹) (x : X)
    (hx : concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • (show Yc from x) ≠ 0) :
    plusGen w ρ x = plusGen w ρ (show X from
      concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • (show Yc from x)) := by
  classical
  let l := cutLoading j hj θ γ s
  let hc := (Seq.prefixWt_add_suffixWt l (midPos j s + 0) (midPos_le_card_cut s)).symm
  have hload : seqCast hc.symm (Seq.append preC sufC) = l :=
    Seq.seqCast_append_prefixSeq_suffixSeq l (midPos j s + 0) (midPos_le_card_cut s)
  have hu' : u.1 = (wordProd (αC + δC).card (shiftWord nC ρ))⁻¹ := by
    rw [hC]
    exact hu
  have hx' : concatIdem (Q := Sc) (u.1 • seqCast hc.symm (Seq.append preC sufC)) •
      (show Yc from x) ≠ 0 := by
    rw [hload]
    exact hx
  have HB := cutInput_suffixShuffle_bottom_support (Q := Q) (Λ := cutLabels j hj Λ) (θ := θ)
    (β := γ) (N := Rx) hc q₁ (cutLeadingQuad_β s h) preC sufC ρ hρ u hu' (show Yc from x) hx'
  obtain ⟨a, b, g, d, H2⟩ := HB
  have hs0 := H2.1
  have hul : u.1 • l = (seqCast (q₁).h₃ (a.append g)).append (seqCast (q₁).h₄ (b.append d)) := by
    rw [hload] at hs0
    exact hs0
  have hinv : (wordProd (Multiset.card (αC + δC)) (shiftWord (midPos j s) ρ))⁻¹ • l =
      (seqCast (q₁).h₃ (a.append g)).append (seqCast (q₁).h₄ (b.append d)) := by
    rw [← hu]
    exact hul
  have HP := windowCommon_inverse_suffix_loading s hs h w ρ hρ a b g d hinv
  have hcA : Function.Injective
      (Sum.map (id : I → I) (Fin.castAdd (ℓ - j) : Fin j → Fin (j + (ℓ - j)))) :=
    Sum.map_injective.2 ⟨Function.injective_id, Fin.castAdd_injective _ _⟩
  have hcD : Function.Injective
      (Sum.map (id : I → I) (Fin.natAdd j : Fin (ℓ - j) → Fin (j + (ℓ - j)))) :=
    Sum.map_injective.2 ⟨Function.injective_id, Fin.natAdd_injective _ _⟩
  let aH := (Seq.mapEquiv hcA (stendhalWeight j θ)).symm (seqCast (q₁).h₃ (a.append g))
  let dT := (Seq.mapEquiv hcD (stendhalWeight (ℓ - j) γ)).symm (seqCast (q₁).h₄ (b.append d))
  have hCform : u.1 • cutLoading j hj θ γ s =
      (Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) aH).append
        (Seq.map (Sum.map (id : I → I) (Fin.natAdd j)) dT) :=
    hul.trans (congrArg₂ Seq.append ((Seq.mapEquiv hcA _).apply_symm_apply _).symm
      ((Seq.mapEquiv hcD _).apply_symm_apply _).symm)
  have hα := leadingQuad_α_eq_map_of_eq s w hs (windowPrefixWt_eq s w) (windowSuffixWt_eq s w)
    (windowCommonQuad j hj θ γ ν₀ s h).1 (windowCommonQuad_β s h) q₁ (cutLeadingQuad_β s h)
  have hB1 := seqCast_append_map_eq_map_symm (cutToPlusColour_comp_castAdd (I := I) (j := j)
    (hj := hj)) hcA (q₁).h₃ hα (windowCommonQuad_γ (ν₀ := ν₀) s h)
    (windowCommonQuad j hj θ γ ν₀ s h).1.h₃ a g
  have hB2 := seqCast_append_tail_eq hcD (cutToPlusColour_comp_natAdd (I := I) (j := j)
    (hj := hj)) (cutInputWeights_add (a := 2) (r := ℓ - j) (I := I) ν₀ γ)
    (cutLeadingQuad_β s h) (q₁).h₄
    ((windowWeight_eq_map j hj ν₀).symm.trans (windowCommonQuad_β s h).symm)
    (windowCommonQuad_δ (ν₀ := ν₀) s h) (windowCommonQuad j hj θ γ ν₀ s h).1.h₄ w b d
  have hPform := HP.trans (congrArg₂ Seq.append hB1 hB2)
  have hp := card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s
  have hcβ := (windowCommonQuad j hj θ γ ν₀ s h).2
  have hα' : (windowCommonQuad j hj θ γ ν₀ s h).1.α.card = midPos j s := by
    have h1 := congrArg Multiset.card (windowCommonQuad j hj θ γ ν₀ s h).1.h₁
    rw [Multiset.card_add, hcβ, ← hp] at h1
    omega
  have hγ' : (windowCommonQuad j hj θ γ ν₀ s h).1.γ.card = (q₁).γ.card := by
    rw [← windowCommonQuad_γ (ν₀ := ν₀) s h, Multiset.card_map]
  have hword : (e (windowLoading j hj θ γ ν₀ s w) : KLRAlgebra k Sp _) *
      ψw (shiftWord (midPos j s + cN) ρ) * ψw (blockPassWord (midPos j s) (q₁).γ.card cN) =
      e (windowLoading j hj θ γ ν₀ s w) * ψw (shiftWord nP ρ ++
        blockPassWord (windowCommonQuad j hj θ γ ν₀ s h).1.α.card
          (windowCommonQuad j hj θ γ ν₀ s h).1.γ.card
          (windowCommonQuad j hj θ γ ν₀ s h).1.β.card) := by
    rw [ψw_append, ← mul_assoc, hα', hγ', hcβ, ← hp]
  have hunit (y : X) : plusStandardUnit (N := X) hQ y =
      cutStandardUnit Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (cutStandardUnit Q (blocksTailLabels (plusBlockLabels Λ Λc j hj)) ν₀ γ
          (BlocksInner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X))
          (show PlusInput Q Λ Λc j hj θ ν₀ γ X from y)) :=
    (blocksIterUnit_eq_blocksStandardUnit (plusBlockLabels Λ Λc j hj) θ ν₀ γ hQ
      (show PlusInput Q Λ Λc j hj θ ν₀ γ X from y)).symm
  let Uin := fun y : X => cutStandardUnit Q (blocksTailLabels (plusBlockLabels Λ Λc j hj)) ν₀ γ
    (BlocksInner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X))
    (show PlusInput Q Λ Λc j hj θ ν₀ γ X from y)
  let W := shiftWord nP ρ ++ blockPassWord (windowCommonQuad j hj θ γ ν₀ s h).1.α.card
    (windowCommonQuad j hj θ γ ν₀ s h).1.γ.card (windowCommonQuad j hj θ γ ν₀ s h).1.β.card
  let x' : X := (show X from
    concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • (show Yc from x))
  have hxy : concatIdem (Q := Sp)
      ((wordProd (Multiset.card (αP + δP)) W)⁻¹ • windowLoading j hj θ γ ν₀ s w) •
        (show CutInput Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp from Uin x) =
      concatIdem (Q := Sp)
      ((wordProd (Multiset.card (αP + δP)) W)⁻¹ • windowLoading j hj θ γ ν₀ s w) •
        (show CutInput Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp from Uin x') := by
    rw [hPform]
    dsimp only [x']
    rw [hCform]
    exact windowCommon_innerUnit_projection X hQ aH w dT x
  have hfin := cutStandardAction_loadedWord_unit_eq_of_projection
    (Λ := plusBlockLabels Λ Λc j hj) (θ := θ) (β := ν₀ + γ) (N := Bp) hQ
    (windowLoading j hj θ γ ν₀ s w) W (Uin x) (Uin x') hxy
  refine (congrArg (fun t => cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
    (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) t)
      (plusStandardUnit (N := X) hQ x)) hword).trans ?_
  refine (congrArg (cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
    (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) _)) (hunit x)).trans ?_
  refine hfin.trans ?_
  refine (congrArg (cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
    (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) _)) (hunit x').symm).trans ?_
  exact (congrArg (fun t => cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
    (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) t)
      (plusStandardUnit (N := X) hQ x')) hword).symm

/-- **The window comparison on a suffix generator** (Webster v3, §7.3, proof of
Lemma 7.19, trace half). -/
theorem windowCommonCornerEquivOfBlock_suffix (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hsr : IsRedOrdered s) (w : Seq (stendhalWeight 2 ν₀)) (hwr : IsRedOrdered w)
    (ρ : List ℕ)
    (hρ : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s + 0)
      (midPos_le_card_cut s)).card ρ)
    (u : Shuffle (Seq.card_add' αC δC))
    (hu : u.1 = (wordProd (αC + δC).card (shiftWord (midPos j s) ρ))⁻¹) (x : X)
    (hx : concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • (show Yc from x) ≠ 0) :
    ∃ hup : plusGen w ρ x ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (midPos j s + cN) cN,
      (windowCommonCornerEquivOfBlock X hQ s hs h hsc hsp w hsr hwr
        ⟨WL (e w) cN (Submodule.Quotient.mk ⟨plusGen w ρ x, hup⟩),
          LinearMap.mem_range_self _ _⟩).1 =
        CW (tensorOfKLR Q Λc ν₀ (e w))
          (cutResSuffixLayerValue X ⟨s, hsr⟩ h ρ u (show Rx from x)) := by
  classical
  let l := cutLoading j hj θ γ s
  let hc := (Seq.prefixWt_add_suffixWt l (midPos j s + 0) (midPos_le_card_cut s)).symm
  have hload : seqCast hc.symm (Seq.append preC sufC) = l :=
    Seq.seqCast_append_prefixSeq_suffixSeq l (midPos j s + 0) (midPos_le_card_cut s)
  have hu' : u.1 = (wordProd (αC + δC).card (shiftWord nC ρ))⁻¹ := by
    rw [hC]
    exact hu
  have hx' : concatIdem (Q := Sc) (u.1 • seqCast hc.symm (Seq.append preC sufC)) •
      (show Yc from x) ≠ 0 := by
    rw [hload]
    exact hx
  have HB := cutInput_suffixShuffle_bottom_support (Q := Q) (Λ := cutLabels j hj Λ) (θ := θ)
    (β := γ) (N := Rx) hc q₁ (cutLeadingQuad_β s h) preC sufC ρ hρ u hu' (show Yc from x) hx'
  obtain ⟨_iα, _iβ, _iγ, _iδ, H2⟩ := HB
  have hleft0 := H2.2.1
  have hleft : (quadBot (Q := Sc) q₁ 1 : TensorKLR Sc αC δC) * concatIdem (Q := Sc) (u.1 • l) =
      concatIdem (Q := Sc) (u.1 • l) := by
    rw [hload] at hleft0
    exact hleft0
  let x' : Yc := concatIdem (Q := Sc) (u.1 • l) • (show Yc from x)
  have hmem : x' ∈ botCorner Sc q₁ Yc := by
    rw [mem_botCorner]
    change (quadBot (Q := Sc) q₁ 1 : TensorKLR Sc αC δC) •
      (concatIdem (Q := Sc) (u.1 • l) • (show Yc from x)) = _
    rw [smul_smul, hleft]
  let n : botCorner Sc q₁ Yc := ⟨x', hmem⟩
  let lw := windowLoading j hj θ γ ν₀ s w
  let hpw := midPos_add_le_card (ν₀ := ν₀) (hj := hj) s
  let ip := seqCast (windowPrefixWt_eq (hj := hj) s w).symm
    (Seq.prefixSeq lw (midPos j s + cN) hpw)
  let jp := seqCast (windowSuffixWt_eq (hj := hj) s w).symm
    (Seq.suffixSeq lw (midPos j s + cN) hpw)
  have hl : seqCast (windowPrefixWt_add_windowSuffixWt (ν₀ := ν₀) (hj := hj) s).symm
      (ip.append jp) = lw := windowCommonLoading_eq_append s w
  have hγ := windowCommonQuad_γ (ν₀ := ν₀) s h
  have hδ := windowCommonQuad_δ (ν₀ := ν₀) s h
  have hγδ := map_add_eq_of_map_eq j hj hγ hδ
  have hcards : ((q₁).γ + (q₁).δ).card =
      ((windowCommonQuad j hj θ γ ν₀ s h).1.γ + (windowCommonQuad j hj θ γ ν₀ s h).1.δ).card :=
    (Multiset.card_map (cutToPlusColour (I := I) j hj) _).symm.trans
      (congrArg Multiset.card hγδ)
  have hrs : (Seq.suffixWt l (midPos j s + 0) (midPos_le_card_cut s)).card =
      (windowSuffixWt j hj s).card :=
    ((congrArg Multiset.card (q₁).h₂).symm.trans hcards).trans
      (congrArg Multiset.card (windowCommonQuad j hj θ γ ν₀ s h).1.h₂)
  have hρ' : ValidWord (windowSuffixWt j hj s).card ρ := hrs ▸ hρ
  have HS := windowCommonSpanMap_cutWindowSpanEnd_suffix_unit X hQ s hs h hsc hsp w ip jp hl
    ρ hρ' n
  have hun : plusGen w ρ (show X from (n : Yc)) ∈
      cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN := HS.fst
  have hS : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
      ((indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN).symm
        (windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
          (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h)
            (cutLeadingQuad_β s h)
            (T' (BalancedTensor.tmul (topSecondProj (q := q₁) (ψw ρ)) n))))) =
      Submodule.Quotient.mk ⟨_, hun⟩ := HS.snd
  have hgen : plusGen w ρ x = plusGen w ρ (show X from (n : Yc)) :=
    plusGen_eq_of_cutProjection X hQ s hs h w ρ hρ u hu x hx
  have hN := card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s
  have hun' : plusGen w ρ x ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN := by
    rw [hgen]
    exact hun
  have hup : plusGen w ρ x ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (midPos j s + cN) cN :=
    (congrArg (fun m => plusGen w ρ x ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
      Bp m cN) hN).mpr hun'
  refine ⟨hup, ?_⟩
  let Z : KLRAlgebra k Sp _ := e lw * ψw (shiftWord (midPos j s + cN) ρ) *
    ψw (blockPassWord (midPos j s) (q₁).γ.card cN)
  have hZ : (e lw : KLRAlgebra k Sp _) * Z = Z := by
    simp only [Z, ← mul_assoc, e_mul_self]
  have hact : cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
      (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) (e lw)) (plusGen w ρ x) =
      plusGen w ρ x := by
    have h1 := map_mul (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)) (e lw) Z
    have h2 := map_mul (cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ)
      (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) (e lw))
      (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Z)
    exact (LinearMap.congr_fun h2 (plusStandardUnit (N := X) hQ x)).symm.trans
      ((congrArg (fun t => cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ t
        (plusStandardUnit (N := X) hQ x)) h1.symm).trans
        (congrArg (fun t => cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
          (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) t)
          (plusStandardUnit (N := X) hQ x)) hZ))
  have hWL : WL (e w) cN (Submodule.Quotient.mk ⟨plusGen w ρ x, hup⟩) =
      Submodule.Quotient.mk ⟨plusGen w ρ x, hup⟩ :=
    (LinearMap.congr_fun (windowLayerAct_e X hQ s w cN) _).trans
      (congrArg Submodule.Quotient.mk (Subtype.ext hact))
  have hpuW : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
      ((indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN).symm
        (windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
          (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h)
            (cutLeadingQuad_β s h)
            (T' (BalancedTensor.tmul (topSecondProj (q := q₁) (ψw ρ)) n))))) =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hN cN
        (WL (e w) cN (Submodule.Quotient.mk ⟨plusGen w ρ x, hup⟩)) := by
    refine hS.trans ?_
    refine (subLayer_mk_congr hun hun' hgen.symm).trans ?_
    refine (cutLayerIndexCast_mk' hN _ hup hun').symm.trans ?_
    exact congrArg (cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hN cN)
      hWL.symm
  have key := windowCommonCornerEquivOfBlock_of_span_window X hQ s hs h hsc hsp hsr w hwr
    (T' (BalancedTensor.tmul (topSecondProj (q := q₁) (ψw ρ)) n))
    (Submodule.Quotient.mk ⟨plusGen w ρ x, hup⟩) _ hpuW rfl
  exact key.trans (cutWindowCorner_suffix_topOne X hQ s h w hsr ρ u x n rfl)

end CupCap

end Categorification.Stendhal
