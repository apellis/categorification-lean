/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendIotaSurjCap

/-!
# `K^{λ⁺}_λ e(X) = 0` when the last strand of `X` is black of a colour absent from `λ`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21, the part for `𝔈_i`, on the blocks outside the image of `β ↦ β + ν₀`. Let
`X` be a red-ordered loading of `λ⁺` with black content `β + ν₀` whose last strand is black of
colour `i`, with `i ∉ β`. Then `K_β e(X) = 0`: in a diagram of `K_β` ending in `X` at the bottom,
the last strand comes either from the top (a strand of colour in `β`) or from the maximum of the
cap, where it is the red strand `μ*` because the coefficient module is supported on the
cap-good loadings. So `𝔈⁺_i 𝕂_β = 0` whenever `i ∉ β`, the right side `𝕂_{β - i} 𝔈_i` of
Proposition 7.21 being zero there.

The proof runs through the block generators `γ_g` of the model of `K̃^{λ⁺}_λ`
(`CupCap.midThetaBlock_surjective`): the bottom of `γ_g` is `g.bot`, and its last strand is
black of colour `i` only if `i ∈ β` (`CupCap.MidGen.mem_of_bot_lbl_last`).

## Main results

* `CupCap.MidGen.mem_of_bot_lbl_last`.
* `CupCap.midModel_e_smul_eq_zero`: `y e(X) = 0` in the model.
* `CupCap.capBimodule_e_smul_eq_zero`: `c e(X) = 0` in `K^{λ⁺}_λ`.

Route hypotheses (tracked), those of `CupCap.capModelRightEquiv`: `hL`, `hP`, `hPL`, `hκ`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA Equiv MulOpposite InductionAlong TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν ν₀ : Multiset I} {i : I}

local notation "M" => Multiset.card (stendhalWeight (ℓ + 2) (ν + ν₀))
local notation "Tp" => StendhalAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀)

omit [DecidableEq I] in
/-- **The last strand at the bottom of a block generator**: if it is black of colour `i` and the
loading at the maximum is cap-good, then `i` occurs in the black content `ν` of `λ`. -/
theorem MidGen.mem_of_bot_lbl_last (g : MidGen j hj ν ν₀) (ht : IsCapGood ν₀ g.t) (c : Fin M)
    (hc : c.val + 1 = M) (hb : g.bot.lbl c = .inl i) : i ∈ ν := by
  have hlbl : g.bot.lbl c = (midSeq j hj g.s g.t).lbl (g.u c) := rfl
  rcases hz : g.shuffle.symm c with b | q
  · have hcb : g.shuffle (.inl b) = c := by rw [← hz, Equiv.apply_symm_apply]
    have hu : g.u c = outPos j ν₀ g.s (g.perm b) := by
      rw [← hcb, MidGen.u_shuffle_inl]
    rw [hlbl, hu, midSeq_lbl_outPos] at hb
    cases hx : g.s.lbl (g.perm b) with
    | inl x =>
      rw [hx] at hb
      simp only [oldColour, Sum.map_inl, id, Sum.inl.injEq] at hb
      subst hb
      have hm := Seq.mem g.s (g.perm b)
      change g.s.lbl (g.perm b) ∈ _ at hm
      rw [hx] at hm
      simp only [stendhalWeight, Multiset.mem_add, Multiset.mem_map, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at hm
      exact hm
    | inr r =>
      rw [hx] at hb
      simp [oldColour] at hb
  · exfalso
    have hcq : g.shuffle (.inr q) = c := by rw [← hz, Equiv.apply_symm_apply]
    have hu : g.u c = winPos (midPos_add_N_le j ν₀ g.s) q := by
      rw [← hcq, MidGen.u_shuffle_inr]
    have hq2 := q.2
    have hq : q.val + 1 = Multiset.card (stendhalWeight 2 ν₀) := by
      by_contra hne
      have hlt : q < ⟨Multiset.card (stendhalWeight 2 ν₀) - 1, by omega⟩ := by
        rw [Fin.lt_def]; simp only; omega
      have h1 := g.hu hlt
      simp only at h1
      rw [← MidGen.shuffle_inr, hcq, Fin.lt_def] at h1
      have h2 := (g.u⁻¹ (winPos (midPos_add_N_le j ν₀ g.s)
        ⟨Multiset.card (stendhalWeight 2 ν₀) - 1, by omega⟩)).isLt
      omega
    rw [hlbl, hu, midSeq_lbl_winPos] at hb
    have hlast : g.t.lbl q = .inr 1 := by
      have := ht.2
      convert this using 2
      exact Fin.ext (by simp only; omega)
    rw [hlast] at hb
    simp [cupColour] at hb

/-- `γ_g e(X) = 0` when the last strand of `X` is black of a colour absent from `ν` and the
loading at the maximum of `g` is cap-good. -/
theorem midGenElt_mul_e_eq_zero {ρ₃ : Perm (Fin M) → List ℕ} (g : MidGen j hj ν ν₀)
    (ht : IsCapGood ν₀ g.t) (X : Seq (stendhalWeight (ℓ + 2) (ν + ν₀))) (hX : IsRedOrdered X)
    (c : Fin M) (hc : c.val + 1 = M) (hXc : X.lbl c = .inl i) (hi : i ∉ ν) :
    midGenElt Q Λ Λc ρ₃ g * StendhalAlgebra.e (k := k) (Q := Q) (Λ := plusLabels Λ Λc j hj)
      X hX = 0 := by
  rw [← topMap_e_of_isRedOrdered X hX, midGenElt, ← map_mul, midGenKLR, mul_assoc,
    KLRAlgebra.e_mul_e]
  have hne : g.bot ≠ X := by
    rintro rfl
    exact hi (g.mem_of_bot_lbl_last ht c hc hXc)
  rw [ite_eq_right_iff.2 (fun h => absurd h hne), mul_zero, map_zero]

variable {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]

/-- **`y e(X) = 0` in the model of `K̃^{λ⁺}_λ`** (Webster, arXiv:1309.3796v3, §7.3), for `X` a
red-ordered loading of `λ⁺` whose last strand is black of a colour `i ∉ ν`, when `L` is
supported on the cap-good loadings, the cup scalars are units and `L` satisfies the pull-off
identities. -/
theorem midModel_e_smul_eq_zero
    (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
      op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
    (hR : MidKLRRel j hj Q Λ Λc ν ν₀ L hL) (hP : PullOff k Q Λc ν₀ L)
    (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (X : Seq (stendhalWeight (ℓ + 2) (ν + ν₀)))
    (hX : IsRedOrdered X) (c : Fin M) (hc : c.val + 1 = M) (hXc : X.lbl c = .inl i)
    (hi : i ∉ ν) (y : MidModel j hj Q Λ Λc ν ν₀ L) :
    op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := plusLabels Λ Λc j hj) X hX) • y = 0 := by
  classical
  set b : Tpᵐᵒᵖ := op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := plusLabels Λ Λc j hj) X hX)
  let toM : MidLeftModel L hL hR →+ MidModel j hj Q Λ Λc ν ν₀ L :=
    { toFun := fun z => z, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨Z, hZ⟩ := midThetaBlock_surjective hR (canWord M)
    (fun w => ⟨isReduced_canWord M w, wordProd_canWord M w⟩) hP hκ (y : MidLeftModel L hL hR)
  change b • toM (y : MidLeftModel L hL hR) = 0
  rw [← hZ]
  clear hZ
  induction Z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | of g w =>
    induction w using TensorProduct.inductionOn with
    | tmul a v =>
      rw [← DirectSum.lof_eq_of (StendhalAlgebra k Q Λ ν), midThetaBlock_lof, midTheta_of_tmul]
      change b • midLeftAlg L hL hR (a : StendhalAlgebra k Q Λ ν)
        (Ind.tmul (midGenCorner Q Λ Λc (canWord M) g.1.1) (v : L)) = 0
      rw [← midLeftAlg_smul, Ind.smul_tmul]
      by_cases htc : IsCapGood ν₀ g.1.1.t
      · have h0 : b • midGenCorner Q Λ Λc (canWord M) g.1.1 = 0 := by
          apply Subtype.ext
          apply MulOpposite.unop_injective
          exact midGenElt_mul_e_eq_zero g.1.1 htc X hX c hc hXc hi
        rw [h0, Ind.zero_tmul, map_zero]
      · have hv : (v : L) = 0 := by
          have hbot := idemPart_eq_bot_of_not_isCapGood L hL g.1.1.t g.1.1.ht htc
          have hx : (v : L) ∈ (⊥ : Submodule k L) := hbot ▸ v.2
          exact (Submodule.mem_bot k).1 hx
        rw [hv, Ind.tmul_zero, map_zero]
    | add w w' hw hw' => rw [map_add, map_add, map_add, smul_add, hw, hw', add_zero]
  | add Z Z' hZ hZ' => rw [map_add, map_add, smul_add, hZ, hZ', add_zero]

/-- **`c e(X) = 0` in `K^{λ⁺}_λ`** (Webster, arXiv:1309.3796v3, §7.3), for `X` a red-ordered
loading of `λ⁺` whose last strand is black of a colour `i ∉ ν`, under the hypotheses of
Lemma 7.17 (`hL`, `hP`, `hPL`, `hκ`). -/
theorem capBimodule_e_smul_eq_zero
    (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
      op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
    (hP : PullOff k Q Λc ν₀ L) (hPL : PullOffLeft k Q Λc ν₀ L)
    (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (X : Seq (stendhalWeight (ℓ + 2) (ν + ν₀)))
    (hX : IsRedOrdered X) (c : Fin M) (hc : c.val + 1 = M) (hXc : X.lbl c = .inl i)
    (hi : i ∉ ν) (z : CapBimodule k Q Λ Λc j hj ν ν₀ L) :
    (op (TensorProductAlgebra.mk Q (plusLabels Λ Λc j hj) (ν + ν₀)
      (StendhalAlgebra.e (k := k) (Q := Q) (Λ := plusLabels Λ Λc j hj) X hX)) :
        (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀))ᵐᵒᵖ) • z = 0 := by
  have hR := midKLRRel (j := j) (hj := hj) (Λ := Λ) (ν := ν) (hL := hL) hκ hP hPL
  set b : Tpᵐᵒᵖ := op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := plusLabels Λ Λc j hj) X hX)
  change b • z = 0
  apply (capModelRightEquiv hR hP hPL hκ).injective
  rw [map_smul, map_zero]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (capModelRightEquiv hR hP hPL hκ z)
  rw [← hy, ← Submodule.Quotient.mk_smul, midModel_e_smul_eq_zero hL hR hP hκ X hX c hc hXc hi,
    Submodule.Quotient.mk_zero]

end Categorification.Stendhal.CupCap
