/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockLeftInduced
import Categorification.WeightedKLR.RedStrands.BlackLeftInducedBaseChange
import Categorification.WeightedKLR.Rigidity.CupCapLeftDescent
import Categorification.KLR.BlockEmbRelabel
import Categorification.KLR.ReindexCompose
import Categorification.KLR.ReindexConcat
import Categorification.KLR.MackeySubquot

/-!
# The black block beside the window is the concatenation (KLR level)

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, Claim B, step (B-d), KLR
level. For the window (`ℓ = 0`, so `λ⁺ = (μ, μ*)`, `plusLabels_zero_eq`) with a black block `γ`
on the left and black strands `η` at the maximum, the concatenation
`R(γ) ⊗ R(μ,μ*,η) → R(γ ⊔ (μ,μ*,η))` of Khovanov–Lauda, relabelled to the colours of `λ⁺`
(`windowRelabel`), is the product of the prefix block `prefixMapKLR` (after relabelling the
black block to the colours of `λ`, `windowBlackRelabel`) and the end block `endMapKLR`
(`windowRelabel_concat`). Both sides are block embeddings, compared on generators by
`KLRAlgebra.BlockEmb.relabelHom_hom_val_eq`; the sequence identity behind it is
`seqCast_append_eq_insertSeq`.

Descending to `T̃^{λ⁺}` (the identity `windowQuot ∘ concat = blockTensor ∘ (π_γ ⊗ π_η)`, i.e.
`hcomp` of `Stendhal.isRightOrthogonal_ind_of_baseChange`) is not in this file.

## Main definitions

* `CupCap.windowRelabel`, `CupCap.windowBlackRelabel`.

## Main results

* `CupCap.seqCast_append_eq_insertSeq`, `CupCap.windowRelabel_blockL`,
  `CupCap.windowRelabel_blockR`, `CupCap.windowRelabel_concat`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {γ η : Multiset I}

/-! ### Colours for `ℓ = 0` -/

omit [DecidableEq I] in
/-- For `ℓ = 0` the labels `λ⁺` are `(μ, μ*)`. -/
theorem plusLabels_zero_eq (Λ : Fin 0 → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ) :
    plusLabels Λ Λc 0 le_rfl = Λc := by
  funext r
  have h : cupRed 0 le_rfl r = r := Fin.ext (by rw [cupRed_val]; simp)
  conv_lhs => rw [← h]
  exact plusLabels_cupRed Λ Λc 0 le_rfl r

omit [DecidableEq I] in
theorem cupColour_zero (a : I ⊕ Fin 2) : cupColour (I := I) (ℓ := 0) 0 le_rfl a = a := by
  rcases a with a | r
  · rfl
  · exact congrArg Sum.inr (Fin.ext (by rw [cupRed_val]; simp))

omit [DecidableEq I] in
theorem stendhalQ_oldColour_zero (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin 0 → I →₀ ℕ)
    (Λc : Fin 2 → I →₀ ℕ) (a b : I ⊕ Fin 0) :
    stendhalQ Q Λc (oldColour 0 le_rfl a) (oldColour 0 le_rfl b) = stendhalQ Q Λ a b := by
  rcases a with a | a
  · rcases b with b | b
    · rfl
    · exact b.elim0
  · exact a.elim0

omit [DecidableEq I] in
theorem stendhalWeight_zero_map_oldColour (γ : Multiset I) :
    (stendhalWeight 0 γ).map (oldColour (I := I) 0 le_rfl) = γ.map Sum.inl := by
  simp [stendhalWeight, Multiset.map_map, Function.comp_def]

omit [DecidableEq I] in
theorem windowWeight_eq (γ η : Multiset I) :
    (γ.map Sum.inl + stendhalWeight 2 η : Multiset (I ⊕ Fin 2)) =
      stendhalWeight (0 + 2) (γ + η) := by
  simp [stendhalWeight, Multiset.map_add, add_assoc]

/-! ### The relabellings -/

variable (Q Λ Λc γ) in
/-- The black block with the colours of `λ` (no red strands) read with the colours of the window
`(μ, μ*)`. -/
def windowBlackRelabelMap :
    SeqRelabel k (stendhalQ Q Λ) (stendhalQ Q Λc) (stendhalWeight 0 γ)
      ((stendhalWeight 0 γ).map (oldColour (I := I) 0 le_rfl)) where
  card_eq := (SeqRelabel.ofInjective (oldColour_injective (I := I) 0 le_rfl)
    (stendhalQ Q Λc) (stendhalWeight 0 γ)).card_eq
  equiv := Seq.mapEquiv (oldColour_injective 0 le_rfl) _
  equiv_smul := (SeqRelabel.ofInjective (oldColour_injective (I := I) 0 le_rfl)
    (stendhalQ Q Λc) (stendhalWeight 0 γ)).equiv_smul
  lbl_eq_iff := (SeqRelabel.ofInjective (oldColour_injective (I := I) 0 le_rfl)
    (stendhalQ Q Λc) (stendhalWeight 0 γ)).lbl_eq_iff
  Q_eq i a b _ := by
    simp only [Seq.mapEquiv_apply, Seq.map_lbl, Fin.cast_cast, Fin.cast_eq_self]
    exact stendhalQ_oldColour_zero Q Λ Λc _ _

variable (Q Λ Λc γ) in
/-- `R^λ(γ) ≅ R^{(μ,μ*)}(γ)` for a black block `γ`. -/
def windowBlackRelabelCast :
    SeqRelabel k (stendhalQ Q Λ) (stendhalQ Q Λc) (stendhalWeight 0 γ) (γ.map Sum.inl) :=
  (windowBlackRelabelMap Q Λ Λc γ).castRight (stendhalWeight_zero_map_oldColour γ)

variable (Q Λ Λc γ) in
/-- The black block with the colours of the window read with the colours of `λ` (`ℓ = 0`). -/
def windowBlackRelabel :
    SeqRelabel k (stendhalQ Q Λc) (stendhalQ Q Λ) (γ.map Sum.inl) (stendhalWeight 0 γ) :=
  (windowBlackRelabelCast Q Λ Λc γ).symm

omit [DecidableEq I] in
theorem windowBlackRelabelCast_equiv (s : Seq (stendhalWeight 0 γ)) :
    (windowBlackRelabelCast Q Λ Λc γ).equiv s =
      seqCast (stendhalWeight_zero_map_oldColour γ) (Seq.map (oldColour 0 le_rfl) s) := by
  rw [windowBlackRelabelCast, SeqRelabel.castRight_equiv]
  rfl

omit [DecidableEq I] in
theorem windowBlackRelabel_equiv_windowBlackRelabelCast (s : Seq (stendhalWeight 0 γ)) :
    (windowBlackRelabel Q Λ Λc γ).equiv ((windowBlackRelabelCast Q Λ Λc γ).equiv s) = s :=
  (windowBlackRelabelCast Q Λ Λc γ).equiv.symm_apply_apply s

omit [DecidableEq I] in
theorem stendhalQ_plusLabels_zero (a b : I ⊕ Fin 2) (_ : a ≠ b) :
    stendhalQ Q (plusLabels Λ Λc 0 le_rfl) a b = stendhalQ Q Λc a b := by
  rw [plusLabels_zero_eq]

variable (Q Λ Λc γ η) in
/-- The KLR algebra of the window with the black block first, `R(γ ⊔ (μ,μ*,η))`, with the
colours of `λ⁺ = (μ, μ*)`. -/
def windowRelabel :
    SeqRelabel k (stendhalQ Q Λc) (stendhalQ Q (plusLabels Λ Λc 0 le_rfl))
      (γ.map Sum.inl + stendhalWeight 2 η) (stendhalWeight (0 + 2) (γ + η)) :=
  (SeqRelabel.ofParams (Q₁ := stendhalQ Q Λc) (stendhalQ_plusLabels_zero (Λ := Λ))
    (γ.map Sum.inl + stendhalWeight 2 η)).castRight (windowWeight_eq γ η)

omit [DecidableEq I] in
theorem windowRelabel_equiv (u : Seq (γ.map Sum.inl + stendhalWeight 2 η)) :
    (windowRelabel Q Λ Λc γ η).equiv u = seqCast (windowWeight_eq γ η) u := by
  rw [windowRelabel, SeqRelabel.castRight_equiv]
  rfl

/-! ### Sequences: the concatenation is the insertion at the right end -/

set_option hygiene false in
local notation "m" => Multiset.card (stendhalWeight 0 γ)

omit [DecidableEq I] in
/-- **The concatenation of a black block and a loading of the window is the insertion of the
window at the right end.** -/
theorem seqCast_append_eq_insertSeq (s : Seq (stendhalWeight 0 γ))
    (t : Seq (stendhalWeight 2 η)) :
    seqCast (windowWeight_eq γ η) (((windowBlackRelabelCast Q Λ Λc γ).equiv s).append t) =
      insertSeq (j := 0) (hj := le_rfl) (ν₀ := η) s m le_rfl
        (Seq.map (cupColour 0 le_rfl) t) := by
  have hm : Multiset.card (γ.map (Sum.inl : I → I ⊕ Fin 2)) = m := by
    simp [stendhalWeight]
  apply Subtype.ext
  funext c
  by_cases hc : c.val < m
  · rw [seqCast_append_apply_lt _ _ _ _ (by omega)]
    rw [show (insertSeq (j := 0) (hj := le_rfl) (ν₀ := η) s m le_rfl
        (Seq.map (cupColour 0 le_rfl) t)).1 c = _ from
      insertSeq_lbl_lt s le_rfl _ ⟨c.val, hc⟩ hc rfl]
    rw [windowBlackRelabelCast_equiv, seqCast_apply]
    rfl
  · rw [seqCast_append_apply_ge _ _ _ _ (by omega)]
    rw [show (insertSeq (j := 0) (hj := le_rfl) (ν₀ := η) s m le_rfl
        (Seq.map (cupColour 0 le_rfl) t)).1 c = _ from
      insertSeq_lbl_win s le_rfl _
        ⟨c.val - m, by have := c.2; simp [stendhalWeight] at this ⊢; omega⟩ (by simp; omega)]
    rw [Seq.map_lbl, cupColour_zero]
    exact congrArg t.1 (Fin.ext (by simp [hm]))

omit [DecidableEq I] in
theorem exists_windowBlackRelabelCast (i : Seq (γ.map (Sum.inl : I → I ⊕ Fin 2))) :
    ∃ s, (windowBlackRelabelCast Q Λ Λc γ).equiv s = i :=
  (windowBlackRelabelCast Q Λ Λc γ).equiv.surjective i

omit [DecidableEq I] in
theorem exists_map_cupColour (t : Seq ((stendhalWeight 2 η).map (cupColour (I := I) 0 le_rfl))) :
    ∃ t', Seq.map (cupColour 0 le_rfl) t' = t :=
  (Seq.map_bijective (cupColour_injective 0 le_rfl) _).2 t

/-! ### The idempotents of the two block embeddings -/

theorem concatSet_image_windowRelabel :
    (concatSet (γ.map Sum.inl) (stendhalWeight 2 η)).image (windowRelabel Q Λ Λc γ η).equiv =
      endSet (ℓ := 0) γ η := by
  ext u
  simp only [Finset.mem_image, mem_concatSet, windowRelabel_equiv, mem_endSet]
  constructor
  · rintro ⟨v, ⟨i, t, rfl⟩, rfl⟩
    obtain ⟨s, rfl⟩ := exists_windowBlackRelabelCast (Q := Q) (Λ := Λ) (Λc := Λc) i
    exact ⟨s, _, (seqCast_append_eq_insertSeq s t).symm⟩
  · rintro ⟨s, t, rfl⟩
    obtain ⟨t, rfl⟩ := exists_map_cupColour t
    exact ⟨_, ⟨_, t, rfl⟩, seqCast_append_eq_insertSeq (Q := Q) (Λ := Λ) (Λc := Λc) s t⟩

theorem blockL_F_image_windowRelabel (s : Seq (stendhalWeight 0 γ)) :
    ((blockL (γ.map Sum.inl) (stendhalWeight 2 η)).F
        ((windowBlackRelabelCast Q Λ Λc γ).equiv s)).image (windowRelabel Q Λ Λc γ η).equiv =
      insertSet (j := 0) (hj := le_rfl) (ν₀ := η) s m le_rfl := by
  ext u
  simp only [blockL, Finset.mem_image, Finset.mem_univ, true_and, windowRelabel_equiv,
    insertSet]
  constructor
  · rintro ⟨v, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, (seqCast_append_eq_insertSeq s t).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := exists_map_cupColour t
    exact ⟨_, ⟨t, rfl⟩, seqCast_append_eq_insertSeq (Q := Q) (Λ := Λ) (Λc := Λc) s t⟩

theorem blockR_F_image_windowRelabel (t : Seq (stendhalWeight 2 η)) :
    ((blockR (γ.map Sum.inl) (stendhalWeight 2 η)).F t).image (windowRelabel Q Λ Λc γ η).equiv =
      (endWindow (ℓ := 0) γ η).F (Seq.map (cupColour 0 le_rfl) t) := by
  ext u
  simp only [blockR, Finset.mem_image, Finset.mem_univ, true_and, windowRelabel_equiv]
  constructor
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    obtain ⟨s, rfl⟩ := exists_windowBlackRelabelCast (Q := Q) (Λ := Λ) (Λc := Λc) i
    rw [seqCast_append_eq_insertSeq]
    have h := insertSet_inter_endWindow_F (ℓ := 0) (ν₀ := η) s (Seq.map (cupColour 0 le_rfl) t)
    exact (Finset.mem_inter.1 (h ▸ Finset.mem_singleton_self _)).2
  · intro hu
    obtain ⟨s, t', rfl⟩ := mem_endSet.1 ((endWindow (ℓ := 0) γ η).subset_T _ hu)
    have h := insertSet_inter_endWindow_F (ℓ := 0) (ν₀ := η) s (Seq.map (cupColour 0 le_rfl) t)
    have hm : insertSeq (j := 0) (hj := le_rfl) (ν₀ := η) s m le_rfl t' ∈
        insertSet (j := 0) (hj := le_rfl) (ν₀ := η) s m le_rfl ∩
          (endWindow (ℓ := 0) γ η).F (Seq.map (cupColour 0 le_rfl) t) :=
      Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hu⟩
    rw [h, Finset.mem_singleton] at hm
    rw [hm]
    exact ⟨_, ⟨(windowBlackRelabelCast Q Λ Λc γ).equiv s, rfl⟩, seqCast_append_eq_insertSeq s t⟩

/-! ### The concatenation is the juxtaposition of the two blocks, on the KLR level -/

/-- **The black block of the concatenation is the prefix block** of the window. -/
theorem windowRelabel_blockL (a : KLRAlgebra k (stendhalQ Q Λc) (γ.map Sum.inl)) :
    relabelHom (windowRelabel Q Λ Λc γ η)
        ((blockL (γ.map Sum.inl) (stendhalWeight 2 η)).hom _ a).val =
      prefixMapKLR Q Λ Λc γ η (relabelHom (windowBlackRelabel Q Λ Λc γ) a) := by
  refine BlockEmb.relabelHom_hom_val_eq (blockL _ _) (prefixWindow (ℓ := 0) γ η) _
    ((relabelHom (oldRelabel Q Λ Λc γ)).comp (relabelHom (windowBlackRelabel Q Λ Λc γ)))
    (fun i => Seq.map (oldColour 0 le_rfl) ((windowBlackRelabel Q Λ Λc γ).equiv i))
    (by simp [stendhalWeight]) (fun i => ?_) (fun b => ?_) (fun j => ?_)
    concatSet_image_windowRelabel (fun i => ?_) rfl a
  · simp only [AlgHom.comp_apply, relabelHom_e]
    rfl
  · simp only [AlgHom.comp_apply, relabelHom_x, Fin.cast_cast]
  · simp only [AlgHom.comp_apply, relabelHom_ψ]
  · obtain ⟨s, rfl⟩ := exists_windowBlackRelabelCast (Q := Q) (Λ := Λ) (Λc := Λc) i
    rw [blockL_F_image_windowRelabel, windowBlackRelabel_equiv_windowBlackRelabelCast,
      prefixWindow_F]

/-- **The window block of the concatenation is the end block** of the window. -/
theorem windowRelabel_blockR (b : KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 η)) :
    relabelHom (windowRelabel Q Λ Λc γ η)
        ((blockR (γ.map Sum.inl) (stendhalWeight 2 η)).hom _ b).val =
      endMapKLR Q Λ Λc γ η b := by
  refine BlockEmb.relabelHom_hom_val_eq (blockR _ _) (endWindow (ℓ := 0) γ η) _
    (relabelHom (cupRelabel (j := 0) (hj := le_rfl) (ν₀ := η) k Q Λ Λc))
    (fun t => Seq.map (cupColour 0 le_rfl) t) (Multiset.card_map _ _).symm (fun i => ?_)
    (fun c => ?_) (fun j => ?_) concatSet_image_windowRelabel
    (fun t => blockR_F_image_windowRelabel t) ?_ b
  · rw [relabelHom_e]; rfl
  · rw [relabelHom_x]
  · rw [relabelHom_ψ]
  · change m = Multiset.card (γ.map Sum.inl)
    simp [stendhalWeight]

/-- **The concatenation, relabelled to `λ⁺`, is the juxtaposition** of a diagram of the black
block on the first strands and a diagram of the window on the last strands. -/
theorem windowRelabel_concat (a : KLRAlgebra k (stendhalQ Q Λc) (γ.map Sum.inl))
    (b : KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 η)) :
    relabelHom (windowRelabel Q Λ Λc γ η) (concat _ _ _ (a ⊗ₜ b)) =
      prefixMapKLR Q Λ Λc γ η (relabelHom (windowBlackRelabel Q Λ Λc γ) a) *
        endMapKLR Q Λ Λc γ η b := by
  rw [concat_tmul, map_mul, windowRelabel_blockL, windowRelabel_blockR]

end Categorification.Stendhal.CupCap

