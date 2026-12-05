/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerWindowSuffix
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowConcatAffine

/-!
# The window as a concatenation of three blocks

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: at a loading `s`
with `p = midPos s`, the window `ι_s(g)` of an element `g` of the affine KLR algebra of
`(μ, μ*)` is the concatenation of the idempotent of the first `p` strands of `s`, the element
`g` read on the window strands, and the idempotent of the strands of `s` right of `p`:

  `ι_s(g) = ι_{ν,ν'}(ι_{π,W}(e(pre s) ⊗ ρ(g)) ⊗ e(t₀))`

(`windowThreeBlock_eq_windowAffine`), with `π` the weight of the first `p` strands of `s` and
`W` the weight of the window, both read in `λ⁺`. Unlike `windowConcatElement_eq_windowAffine`,
this needs no leading Mackey datum.

Webster's proof does not spell this out. No new hypothesis.

## Main definitions

* `Stendhal.CupCap.windowPrefixLoading`, `Stendhal.CupCap.windowElement`,
  `Stendhal.CupCap.windowThreeBlock`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δP" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) (ν₀ + γ))
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "oC" => Sum.map (id : I → I) (Fin.cast (plusBlock_card j hj).symm) ∘ oldColour j hj
set_option hygiene false in
local notation "πW" => (Seq.prefixWt s (midPos j s) (midPos_le j s)).map oC
set_option hygiene false in
local notation "WW" => (stendhalWeight 2 ν₀).map (windowColour j hj)

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

variable (j hj) in
/-- **The first `p = midPos s` strands of `s`, read in `λ⁺`.** -/
def windowPrefixLoading : Seq πW :=
  Seq.map oC (Seq.prefixSeq s (midPos j s) (midPos_le j s))

variable (Q Λ Λc) in
/-- The relabelling of the window strands into the middle block of `λ⁺`. -/
abbrev windowRelabelW :=
  subfamilyRelabel Q (plusBlockLabels Λ Λc j hj) (Fin.natAdd_injective _ j)
    (windowWeight_eq_map j hj ν₀).symm

variable (j hj Q Λ Λc ν₀) in
/-- **An element of the affine KLR algebra of `(μ, μ*)` read on the window strands of `λ⁺`.** -/
def windowElement : Rw →ₐ[k] KLRAlgebra k Sp WW :=
  (relabelHom (windowRelabelW (j := j) (hj := hj) (ν₀ := ν₀) Q Λ Λc)).comp
    ((relabelEquiv (redSubfamilyRelabel Q (blocksTailLabels (plusBlockLabels Λ Λc j hj))
      (Fin.castAdd (ℓ - j)) (Fin.castAdd_injective 2 (ℓ - j)) ν₀)).toAlgHom.comp
      (relabelLabelsKLR Q (plusBlockLabels_cup Λ Λc j hj).symm ν₀))

theorem windowElement_apply (g : Rw) :
    windowElement j hj Q Λ Λc ν₀ g =
      relabelHom (windowRelabelW (j := j) (hj := hj) (ν₀ := ν₀) Q Λ Λc)
        (windowBlockElement j hj Q Λ Λc ν₀ g) := rfl

theorem windowElement_e (w : Seq (stendhalWeight 2 ν₀)) :
    windowElement j hj Q Λ Λc ν₀ (e w) = e (Seq.map (windowColour j hj) w) := by
  rw [windowElement_apply, windowBlockElement_e, relabelHom_e]
  refine congrArg e (Subtype.ext (funext fun b => ?_))
  rw [subfamilyRelabel_equiv, seqCast_apply]
  simp only [Seq.map, Function.comp_apply, windowColour_eq_comp]
  rfl

set_option hygiene false in
local notation "hπW" => (show πW + WW = windowPrefixWt j hj ν₀ s from rfl)

variable (j hj Q Λ Λc θ γ ν₀) in
/-- **The window as a concatenation of three blocks**:
`g ↦ ι_{ν,ν'}(ι_{π,W}(e(pre s) ⊗ ρ(g)) ⊗ e(t₀))`. -/
def windowThreeBlock : Rw →ₗ[k] KLRAlgebra k Sp (αP + δP) where
  toFun g := concatSuffix (windowPrefixWt_add_windowSuffixWt s).symm
    (windowSuffixLoading j hj θ γ ν₀ s) (castAlg Sp hπW (concat Sp πW WW
      (e (windowPrefixLoading j hj s) ⊗ₜ windowElement j hj Q Λ Λc ν₀ g)))
  map_add' g g' := by simp only [map_add, TensorProduct.tmul_add]
  map_smul' c g := by
    simp only [map_smul, TensorProduct.tmul_smul, RingHom.id_apply]

theorem windowThreeBlock_apply (g : Rw) :
    windowThreeBlock j hj Q Λ Λc θ γ ν₀ s g =
      concatSuffix (windowPrefixWt_add_windowSuffixWt s).symm
        (windowSuffixLoading j hj θ γ ν₀ s) (castAlg Sp hπW (concat Sp πW WW
          (e (windowPrefixLoading j hj s) ⊗ₜ windowElement j hj Q Λ Λc ν₀ g))) := rfl

theorem windowThreeBlock_mul (g g' : Rw) :
    windowThreeBlock j hj Q Λ Λc θ γ ν₀ s (g * g') =
      windowThreeBlock j hj Q Λ Λc θ γ ν₀ s g * windowThreeBlock j hj Q Λ Λc θ γ ν₀ s g' := by
  rw [windowThreeBlock_apply, windowThreeBlock_apply, windowThreeBlock_apply, map_mul,
    castAlg_concat_tmul_mul_right _ (e_mul_self _), concatSuffix_mul]

omit [DecidableEq I] in
theorem card_windowPrefixLoading :
    Multiset.card πW = midPos j s := by
  rw [Multiset.card_map, Seq.card_prefixWt]

omit [DecidableEq I] in
/-- The window loading left of the end of the window is the first `p` strands of `s` followed
by the window loading. -/
theorem windowPrefixLoading_append (w : Seq (stendhalWeight 2 ν₀)) :
    seqCast hπW ((windowPrefixLoading j hj s).append (Seq.map (windowColour j hj) w)) =
      seqCast (windowPrefixWt_eq (θ := θ) (γ := γ) s w).symm
        (Seq.prefixSeq (windowLoading j hj θ γ ν₀ s w) _ (midPos_add_le_card (hj := hj) s)) := by
  have hc := card_windowPrefixLoading (hj := hj) s
  have hcw := card_windowPrefixWt (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) s
  have hcl := card_windowLoading_weight (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)
  refine Subtype.ext (funext fun a => ?_)
  rw [seqCast_apply, seqCast_apply, Seq.prefixSeq_apply]
  have ha : a.val < midPos j s + Multiset.card (stendhalWeight 2 ν₀) := by
    have := a.2; omega
  have hy : a.val < Multiset.card (stendhalWeight (ℓ + 2) ((θ + γ) + ν₀)) := by
    have := midPos_add_le_card (ν₀ := ν₀) (hj := hj) s
    omega
  rw [windowLoading_lbl (hj := hj) s w _ ⟨a.val, hy⟩ rfl]
  by_cases hlt : a.val < Multiset.card πW
  · rw [Seq.append_apply_lt _ _ _ (by simpa using hlt)]
    have hm : a.val < Multiset.card (stendhalWeight ℓ (θ + γ)) := by
      have := midPos_le j s; omega
    rw [insertSeq_lbl_lt s (midPos_le j s) _ ⟨a.val, hm⟩ (by simp only; omega) rfl]
    rfl
  · rw [Seq.append_apply_ge _ _ _ (by simp only [Fin.val_cast]; omega)]
    rw [insertSeq_lbl_win s (midPos_le j s) _
      ⟨a.val - midPos j s, by rw [Multiset.card_map]; omega⟩ (by simp only; omega), Seq.map_lbl]
    simp only [Seq.map, Function.comp_apply, Fin.val_cast]
    congr 3
    refine congrArg w.1 (Fin.ext ?_)
    simp only [Fin.val_cast, Multiset.card_map, Seq.card_prefixWt]

theorem windowThreeBlock_e (w : Seq (stendhalWeight 2 ν₀)) :
    windowThreeBlock j hj Q Λ Λc θ γ ν₀ s (e w) = windowAffine j hj Q Λ Λc θ γ ν₀ s (e w) := by
  rw [windowThreeBlock_apply, windowElement_e, concat_e_tmul_e, castAlg_e,
    windowPrefixLoading_append, windowAffine_e_eq_concatSuffix]

theorem windowThreeBlock_one :
    windowThreeBlock j hj Q Λ Λc θ γ ν₀ s 1 = windowAffine j hj Q Λ Λc θ γ ν₀ s 1 := by
  rw [← sum_e, map_sum, ← windowAffineLinear_apply, map_sum]
  exact Finset.sum_congr rfl fun w _ => windowThreeBlock_e s w

theorem windowThreeBlock_x (b : Fin (Multiset.card (stendhalWeight 2 ν₀))) :
    windowThreeBlock j hj Q Λ Λc θ γ ν₀ s (x b) =
      windowAffine j hj Q Λ Λc θ γ ν₀ s (x b) := by
  have hc := card_windowPrefixLoading (hj := hj) s
  rw [windowAffine_x, ← windowThreeBlock_one, windowThreeBlock_apply, windowThreeBlock_apply,
    windowElement_apply, windowBlockElement_x, relabelHom_x, map_one,
    ← mul_one (x _ : KLRAlgebra k Sp WW), castAlg_concat_tmul_x_mul, ← x_mul_concatSuffix]
  exact congrArg (fun c => (x c : KLRAlgebra k Sp (αP + δP)) * _)
    (Fin.ext (by simp only [Fin.val_cast, Seq.posL_val, Seq.posR_val]; omega))

theorem windowThreeBlock_ψ {p : ℕ} (hp : p + 1 < Multiset.card (stendhalWeight 2 ν₀)) :
    windowThreeBlock j hj Q Λ Λc θ γ ν₀ s (ψ p) =
      windowAffine j hj Q Λ Λc θ γ ν₀ s (ψ p) := by
  have hc := card_windowPrefixLoading (hj := hj) s
  have hcw := card_windowPrefixWt (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) s
  have hW : p + 1 < Multiset.card WW := by rw [Multiset.card_map]; exact hp
  rw [windowAffine_ψ s hp, ← windowThreeBlock_one, windowThreeBlock_apply, windowThreeBlock_apply,
    windowElement_apply, windowBlockElement_ψ, relabelHom_ψ, map_one,
    ← mul_one (ψ p : KLRAlgebra k Sp WW), castAlg_concat_tmul_ψ_mul _ _ hW,
    ψ_mul_concatSuffix _ _ (by omega), hc]

/-- **The window is the concatenation of the prefix idempotent, the window element and the
suffix idempotent** (Webster v3, §7.3, proof of Lemma 7.19, trace half). -/
theorem windowThreeBlock_eq_windowAffine (hQ : KLRSymm Q) (g : Rw) :
    windowThreeBlock j hj Q Λ Λc θ γ ν₀ s g = windowAffine j hj Q Λ Λc θ γ ν₀ s g :=
  eq_of_mul_of_generators (stendhalQ_symm Q Λc hQ) (windowThreeBlock j hj Q Λ Λc θ γ ν₀ s)
    (windowAffineLinear j hj Q Λ Λc θ γ ν₀ s) (windowThreeBlock_mul s)
    (fun a b => windowAffine_mul s a b) (windowThreeBlock_e s) (windowThreeBlock_x s)
    (fun _ hp => windowThreeBlock_ψ s hp) g

end Categorification.Stendhal.CupCap
