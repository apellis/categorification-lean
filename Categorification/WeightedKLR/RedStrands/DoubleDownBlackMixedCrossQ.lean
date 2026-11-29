/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.DoubleDownBlackNewStrandQ
import Categorification.WeightedKLR.RedStrands.BlackModuleCross

/-!
# The black action of the crossing of two downward strands of different colours

Webster, arXiv:1309.3796v3, §4.5, Theorem 4.31, and §4.6. For colours `a`, `b`, the downward
crossing `F_a F_b ⟶ F_b F_a` of Cautis–Lauda's `U_Q(g)` (arXiv:1111.1431v3, Definition 1.1,
`r = 1`; `KL3.Diagram.downCross`) acts on the violating quotient by placing its mirror image to the
right of every boundary (`blackMapQ`). At an all-down boundary of content `ν`, the strands `b`,
then `a` are appended on the right; the component of the action is the crossing of the last two
strands, from the loading with `b`, `a` appended to the loading with `a`, `b` appended
(`DoubleDiagram.blackMapQ_downCross_app`). The two contents `a + (b + ν)` and `b + (a + ν)` are
equal but not definitionally, so both loadings are transported to a common content `δ`
(`downIdxCast`).

This is the analogue for different colours of `DoubleDiagram.natEntry_blackMapQ_cross`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.DoubleDiagram

open CategoryTheory QuantumGroup QuantumGroup.UDot KL3.Diagram StringDiagrams
open scoped Classical

universe u v

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I} {X Y : Type v}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}} {k : Type*} [CommRing k]
  {sc : KL3.Diagram.CL.CLScalars C k}
  (P : Presentation (signature RD (fun r => (Λ r).val)) k)
  (hP : ∀ r : (CLQ.pres RD k sc).Rel,
    P.lin (blackMirrorLinear RD (fun r => (Λ r).val) ((CLQ.pres RD k sc).rel r)) = 0)

section Cast

variable {ν ν' : Multiset I}

theorem downIdxCast_val (h : ν = ν') (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    (downIdxCast h s).val = KLR.Seq.cast (congrArg (stendhalWeight ℓ) h) s.val := by
  subst h
  rfl

theorem word_downIdxCast (h : ν = ν') (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    KLR.Diagram.word (downIdxCast h s).val = KLR.Diagram.word s.val := by
  subst h
  rfl

theorem downTriple_downIdxCast (h : ν = ν')
    (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    HEq (downTriple RD Λ (downIdxCast h s)) (downTriple RD Λ s) := by
  subst h
  rfl

end Cast

section MixedCross

variable (a b : I) (ν : Multiset I)

/-- Appending `F_a F_b` (first `b`, then `a`) to an all-down triple gives the all-down triple of
the twice appended loading, transported to the content `δ`. -/
theorem appendRight_downTriple_mixed {δ : Multiset I}
    (hc : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
    (hw : wt RD (downRightWeight RD Λ ν) [(false, a), (false, b)] = downRightWeight RD Λ δ)
    (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    appendRight (blackWord [(false, a), (false, b)]) (blackWord_redFree _)
        ((endWeight_blackWord RD _ _ _).trans hw) (downTriple RD Λ s) =
      downTriple RD Λ (downIdxCast hc (appendDown a (appendDown b s))) := by
  subst hc
  apply Subtype.ext
  apply DoubleBoundary.ext
  change (List.ofFn s.val.lbl).map DoubleStrand.down ++ _ =
    (List.ofFn (appendBlackLoading a _ (appendBlackLoading b ν s.val)).lbl).map DoubleStrand.down
  rw [ofFn_appendBlackLoading, ofFn_appendBlackLoading]
  simp [blackWord, DoubleStrand.down]

/-- The action of `F_a F_b` on an all-down boundary object. -/
theorem blackAct₂_downObj_mixed {δ : Multiset I}
    (hc : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
    (hw : wt RD (downRightWeight RD Λ ν) [(false, a), (false, b)] = downRightWeight RD Λ δ)
    (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    (blackAct P [(false, a), (false, b)] hw).obj (downObj P s) =
      downObj P (downIdxCast hc (appendDown a (appendDown b s))) :=
  congrArg (violatingFunctor P _).obj (appendRight_downTriple_mixed a b ν hc hw s)

/-- The labels of a loading with `c₁`, then `c₂` appended. -/
theorem appendBlackLoading₂_lbl (c₁ c₂ : I) (s : KLR.Seq (stendhalWeight ℓ ν))
    (y : Fin (Multiset.card (stendhalWeight ℓ (({c₂} : Multiset I) + (({c₁} : Multiset I) + ν))))) :
    (appendBlackLoading c₂ _ (appendBlackLoading c₁ ν s)).lbl y =
      if h : y.val < Multiset.card (stendhalWeight ℓ ν) then s.lbl ⟨y.val, h⟩
      else if y.val = Multiset.card (stendhalWeight ℓ ν) then .inl c₁ else .inl c₂ := by
  have h1 := card_stendhalWeight_cons (ℓ := ℓ) c₁ ν
  have h2 := card_stendhalWeight_cons (ℓ := ℓ) c₂ ({c₁} + ν)
  have hy := y.isLt
  split_ifs with h h'
  · rw [appendBlackLoading_lbl_of_lt c₂ _ _ _ (by omega), appendBlackLoading_lbl_of_lt c₁ ν _ _ h]
  · rw [appendBlackLoading_lbl_of_lt c₂ _ _ _ (by omega)]
    exact appendBlackLoading_lbl_of_eq c₁ ν _ _ h'
  · exact appendBlackLoading_lbl_of_eq c₂ _ _ _ (by omega)

/-- Swapping the last two strands of the loading with `b`, then `a` appended gives the loading
with `a`, then `b` appended, both transported to the content `δ`. -/
theorem downIdxCast_appendDown₂_swap {δ : Multiset I}
    (hc : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
    (hc' : ({b} : Multiset I) + (({a} : Multiset I) + ν) = δ)
    (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    (downIdxCast hc' (appendDown b (appendDown a s))).val =
      TypeA.sadj (Multiset.card (stendhalWeight ℓ δ)) (Multiset.card (stendhalWeight ℓ ν)) •
        (downIdxCast hc (appendDown a (appendDown b s))).val := by
  subst hc
  have hcard : Multiset.card (stendhalWeight ℓ ({a} + ({b} + ν))) =
      Multiset.card (stendhalWeight ℓ ν) + 2 := by
    rw [card_stendhalWeight_cons, card_stendhalWeight_cons]
  have hj : Multiset.card (stendhalWeight ℓ ν) + 1 <
      Multiset.card (stendhalWeight ℓ ({a} + ({b} + ν))) := by omega
  rw [downIdxCast_val]
  apply Subtype.ext
  funext x
  rw [KLR.Seq.cast_apply, KLR.KLRAlgebra.sadj_smul_apply]
  have e1 := appendBlackLoading₂_lbl ν a b s.val
    (Fin.cast (congrArg Multiset.card (congrArg (stendhalWeight ℓ) hc')).symm x)
  have e2 := appendBlackLoading₂_lbl ν b a s.val
    (TypeA.sadj (Multiset.card (stendhalWeight ℓ ({a} + ({b} + ν))))
      (Multiset.card (stendhalWeight ℓ ν)) x)
  simp only [KLR.Seq.lbl] at e1 e2
  change (appendBlackLoading b _ (appendBlackLoading a ν s.val)).1 _ =
    (appendBlackLoading a _ (appendBlackLoading b ν s.val)).1 _
  rw [e1, e2]
  have hv := KLR.KLRAlgebra.sadj_apply_val hj x
  simp only [Fin.val_cast]
  have hx := x.isLt
  split_ifs at hv ⊢ <;>
    first | omega | rfl | (exact congrArg s.val.1 (Fin.ext (by dsimp only; omega)))

theorem downΨ_apply (j : ℕ) (s t : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    downΨ P j s t = downCross P s t j :=
  rfl

/-- The crossing of the last two strands vanishes between the transported loadings with the two
strands appended to different loadings `s ≠ t`. -/
theorem downCross_appendDown₂_of_ne {δ : Multiset I}
    (hc : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
    (hc' : ({b} : Multiset I) + (({a} : Multiset I) + ν) = δ)
    {s t : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}} (hts : t ≠ s) :
    downCross P (((downIdxCast hc ∘ appendDown a) ∘ appendDown b) s)
      (((downIdxCast hc' ∘ appendDown b) ∘ appendDown a) t)
      (Multiset.card (stendhalWeight ℓ ν)) = 0 := by
  refine downCross_of_not_adj P _ _ _ fun h => hts ?_
  simp only [Function.comp_apply] at h
  rw [← downIdxCast_appendDown₂_swap a b ν hc hc' s] at h
  exact (appendDown_injective b).comp (appendDown_injective a)
    ((downIdxCast_injective hc') (Subtype.ext h))

/-- **The black-action crossing of different colours on the appended strands is the crossing of
the last two strands**: at an all-down boundary of content `ν`, the component of the action of
`downCross a b : F_a F_b ⟶ F_b F_a` is the crossing from the loading with `b`, then `a` appended
to the loading with `a`, then `b` appended, both transported to the content `δ`. -/
theorem blackMapQ_downCross_app {δ : Multiset I}
    (hc : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
    (hc' : ({b} : Multiset I) + (({a} : Multiset I) + ν) = δ)
    (hw : wt RD (downRightWeight RD Λ ν) [(false, a), (false, b)] = downRightWeight RD Λ δ)
    (hw' : wt RD (downRightWeight RD Λ ν) [(false, b), (false, a)] = downRightWeight RD Λ δ)
    (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    eqToHom (blackAct₂_downObj_mixed P a b ν hc hw s).symm ≫
        (blackMapQ P hP hw hw' ((CLQ.pres RD k sc).diag
          (KL3.Diagram.downCross RD a b (downRightWeight RD Λ ν)))).app (downObj P s) ≫
        eqToHom (blackAct₂_downObj_mixed P b a ν hc' hw' s) =
      downCross P (downIdxCast hc (appendDown a (appendDown b s)))
        (downIdxCast hc' (appendDown b (appendDown a s))) (Multiset.card (stendhalWeight ℓ ν)) := by
  subst hc
  set t' := appendDown a (appendDown b s) with ht'_def
  set t := downIdxCast hc' (appendDown b (appendDown a s)) with ht_def
  have hcard : Multiset.card (stendhalWeight ℓ ({a} + ({b} + ν))) =
      Multiset.card (stendhalWeight ℓ ν) + 2 := by
    rw [card_stendhalWeight_cons, card_stendhalWeight_cons]
  have hj : Multiset.card (stendhalWeight ℓ ν) + 1 <
      Multiset.card (stendhalWeight ℓ ({a} + ({b} + ν))) := by omega
  have h1 : t'.val.lbl ⟨Multiset.card (stendhalWeight ℓ ν), by omega⟩ = .inl b := by
    rw [ht'_def, appendBlackLoading_lbl_of_lt a _ _ _
      (by have := card_stendhalWeight_cons (ℓ := ℓ) b ν; dsimp only; omega)]
    exact appendBlackLoading_lbl_of_eq b ν _ _ rfl
  have h2 : t'.val.lbl ⟨Multiset.card (stendhalWeight ℓ ν) + 1, hj⟩ = .inl a :=
    appendBlackLoading_lbl_of_eq a _ _ _
      (by have := card_stendhalWeight_cons (ℓ := ℓ) b ν; dsimp only; omega)
  have hts : t.val = TypeA.sadj (Multiset.card (stendhalWeight ℓ ({a} + ({b} + ν))))
      (Multiset.card (stendhalWeight ℓ ν)) • t'.val :=
    downIdxCast_appendDown₂_swap a b ν rfl hc' s
  have hg : downCrossMove (t'.val.lbl ⟨Multiset.card (stendhalWeight ℓ ν), by omega⟩)
      (t'.val.lbl ⟨Multiset.card (stendhalWeight ℓ ν) + 1, hj⟩) =
        some (.black (.cross false b a)) := by
    rw [h1, h2]
    rfl
  change _ = downCross P t' t _
  rw [downCross_of_move P t' t _ hj hts _ hg]
  unfold downCrossLayer downLayer
  have happ : (blackMapQ P hP hw hw' ((CLQ.pres RD k sc).diag
      (KL3.Diagram.downCross RD a b (downRightWeight RD Λ ν)))).app (downObj P s) =
      (violatingFunctor P _).map ((whiskerLeft P _ _ _ _ (blackMirrorHomQ P hP
        ((CLQ.pres RD k sc).diag (KL3.Diagram.downCross RD a b (downRightWeight RD Λ ν))))).app
          (downTriple RD Λ s)) :=
    rfl
  rw [happ, show eqToHom (blackAct₂_downObj_mixed P a b ν rfl hw s).symm =
      (violatingFunctor P _).map (eqToHom (appendRight_downTriple_mixed a b ν rfl hw s).symm) from
      (eqToHom_map _ _).symm,
    show eqToHom (blackAct₂_downObj_mixed P b a ν hc' hw' s) = (violatingFunctor P _).map
      (eqToHom (appendRight_downTriple_mixed b a ν hc' hw' s)) from (eqToHom_map _ _).symm,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext
  simp only [InducedCategory.comp_hom, inducedCategory_eqToHom_hom, InducedCategory.homMk_hom]
  rw [blackMirrorHomQ_diag, whiskerLeft_app_hom_diag]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Presentation.layer]
  rw [← Category.id_comp (P.diag (Diagram.layer _ _ _ _)),
    ← Category.comp_id (P.diag (Diagram.layer _ _ _ _)), ← eqToHom_refl _ rfl]
  apply diag_conj_eq
  case h₂' => rfl
  simp only [Diagram.layers_lwhisker, Diagram.layers_cast, LayerMap.layers_map,
    KL3.Diagram.downCross, layers_mkD, layList, Diagram.layers_layer, List.map_cons,
    List.map_nil, List.cons.injEq, and_true]
  have hw₀ : (KLR.Diagram.word t'.val).map DoubleStrand.down =
      (KLR.Diagram.word s.val).map DoubleStrand.down ++
        [.inl (false, b), .inl (false, a)] := by
    rw [ht'_def, word_appendDown, word_appendDown, List.append_assoc]
    rfl
  have hn : ((KLR.Diagram.word s.val).map DoubleStrand.down).length =
      Multiset.card (stendhalWeight ℓ ν) := by
    simp [KLR.Diagram.word]
  rw [List.map_take, List.map_drop, hw₀, List.take_left' hn, List.drop_eq_nil_of_le
    (by simp [hn])]
  have hr := endWeight_word (downTriple RD Λ s)
  apply Layer.ext
  · rfl
  · change (obj RD (fun r => (Λ r).val) 0 (downTriple RD Λ s).val.word).word ++ [] = _
    rw [List.append_nil]
    rfl
  · exact Prod.ext hr.symm rfl
  · rfl

end MixedCross

end Categorification.Stendhal.DoubleDiagram
