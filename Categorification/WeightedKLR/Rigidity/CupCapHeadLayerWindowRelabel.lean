/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerWindowImage
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerWindowPrefix

/-!
# Ordered images of window-induced modules, read in the labels of `λ⁺`

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the window-induced
pieces of the inner Mackey layers are modules induced from a black block `b` and the rest of the
window `(η, μ, μ*)`, with all strands read in the labels of `λ⁺`, and the affine KLR algebra of
the window acts through `windowElement`. The relabelling `𝐢 ↦ c ∘ 𝐢` along the window colours
`c` (`windowColourRelabel`) gives `windowElement` (`relabelHom_windowColourRelabel`), and it
identifies these inductions with inductions in the labels of `(μ, μ*)`. So the criterion
`isRightOrthogonal_of_windowInd_image` applies to them
(`isRightOrthogonal_of_windowInd_relabel_image`), also with the kernel of the window loadings of
an inner Mackey piece (`isRightOrthogonal_of_windowInd_relabel_loadings`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

/- See `CupCapHeadLayerMackeyInnerPieces`: declarations with a `CupCap` name component are kept out
of premise selection, whose triggers are slow to compute for these statements. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "CupCap"

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}

set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "S" => stendhalQ Q Λc
set_option hygiene false in
local notation "C" => I ⊕ Fin (j + (2 + (ℓ - j)))

omit [DecidableEq I] in
theorem windowColour_injective : Function.Injective (windowColour (I := I) j hj) := by
  rw [windowColour_eq_comp]
  exact (subfamilyColour_injective (Fin.natAdd_injective _ j)).comp
    (subfamilyColour_injective (Fin.castAdd_injective 2 (ℓ - j)))

omit [DecidableEq I] in
/-- The parameters of `λ⁺` on the window colours are those of `(μ, μ*)`. -/
theorem stendhalQ_windowColour (a b : I ⊕ Fin 2) :
    Sp (windowColour j hj a) (windowColour j hj b) = S a b := by
  rw [windowColour_eq_comp, Function.comp_apply, Function.comp_apply, stendhalQ_sumMap,
    stendhalQ_sumMap]
  exact congrArg (fun L => stendhalQ Q L a b) (plusBlockLabels_cup Λ Λc j hj)

variable (j hj Q Λ Λc) in
/-- **Relabelling the window strands into `λ⁺`**: `𝐢 ↦ c ∘ 𝐢` for the window colours `c`. -/
def windowColourRelabel (μ : Multiset (I ⊕ Fin 2)) :
    SeqRelabel k S Sp μ (μ.map (windowColour j hj)) :=
  SeqRelabel.ofInjectiveOf windowColour_injective Sp S (fun a b _ => stendhalQ_windowColour a b) μ

omit [DecidableEq I] in
theorem windowColourRelabel_equiv (μ : Multiset (I ⊕ Fin 2)) (i : Seq μ) :
    (windowColourRelabel j hj Q Λ Λc μ).equiv i = Seq.map (windowColour j hj) i := rfl

/-- **`windowElement` is the relabelling along the window colours.** -/
theorem relabelHom_windowColourRelabel (ν₀ : Multiset I)
    (g : KLRAlgebra k S (stendhalWeight 2 ν₀)) :
    relabelHom (windowColourRelabel j hj Q Λ Λc (stendhalWeight 2 ν₀)) g =
      windowElement j hj Q Λ Λc ν₀ g := by
  have hc : relabelHom (windowColourRelabel j hj Q Λ Λc (stendhalWeight 2 ν₀)) =
      windowElement j hj Q Λ Λc ν₀ :=
    algHom_ext_of_gen (fun i => by rw [relabelHom_e, windowElement_e]; rfl)
      (fun a => by
        rw [relabelHom_x, windowElement_apply, windowBlockElement_x, relabelHom_x]
        rfl)
      (fun p => by rw [relabelHom_ψ, windowElement_apply, windowBlockElement_ψ, relabelHom_ψ])
  exact DFunLike.congr_fun hc g

/-- A relabelling along the window colours, read through casts of both weights, is
`windowElement`. -/
theorem castAlg_relabelHom_eq_windowElement {ν₀ : Multiset I} {μ₁ : Multiset (I ⊕ Fin 2)}
    {μ₂ : Multiset C} (hw : μ₁ = stendhalWeight 2 ν₀)
    (h₂ : μ₂ = (stendhalWeight 2 ν₀).map (windowColour j hj)) (R : SeqRelabel k S Sp μ₁ μ₂)
    (hR : ∀ i, seqCast h₂ (R.equiv i) = Seq.map (windowColour j hj) (seqCast hw i))
    (a : KLRAlgebra k S μ₁) :
    castAlg Sp h₂ (relabelHom R a) = windowElement j hj Q Λ Λc ν₀ (castAlg S hw a) := by
  subst hw h₂
  exact (relabelHom_eq_of_equiv R (windowColourRelabel j hj Q Λ Λc (stendhalWeight 2 ν₀))
    (fun i => hR i) a).trans (relabelHom_windowColourRelabel _ a)

open Classical in
/-- The red-ordered idempotent, read on the window weight of a black block and the rest. -/
theorem castAlg_symm_redOrderedKLR (b η : Multiset I) :
    (castAlg S (windowWeight_eq b η)).symm (redOrderedKLR k Q Λc (b + η)) =
      eSum S (Finset.univ.filter (IsRedOrdered (μ := b.map Sum.inl + stendhalWeight 2 η))) := by
  have key : ∀ {μ₁ μ₂ : Multiset (I ⊕ Fin 2)} (h : μ₁ = μ₂),
      castAlg S h (eSum S (Finset.univ.filter (IsRedOrdered (μ := μ₁)))) =
        eSum S (Finset.univ.filter (IsRedOrdered (μ := μ₂))) := by
    intro μ₁ μ₂ h
    subst h
    rfl
  refine (AlgEquiv.symm_apply_eq _).2 ((key (windowWeight_eq b η)).symm.trans ?_)
  simp only [eSum]

omit [DecidableEq I] in
/-- The window colours keep a loading red-ordered. -/
theorem isRedOrdered_map_windowColour {μ : Multiset (I ⊕ Fin 2)} (t : Seq μ)
    (ht : IsRedOrdered t) : IsRedOrdered (Seq.map (windowColour j hj) t) := by
  intro a b' r r' hab ha hb
  rw [Seq.map_lbl, congrFun (windowColour_eq_comp (I := I) (j := j) (hj := hj)),
    Function.comp_apply] at ha hb
  rcases hta : t.lbl (Fin.cast (Multiset.card_map _ μ) a) with i | r₀ <;> rw [hta] at ha
  · simp at ha
  rcases htb : t.lbl (Fin.cast (Multiset.card_map _ μ) b') with i | r₀' <;> rw [htb] at hb
  · simp at hb
  have h₀ := ht _ _ r₀ r₀' hab hta htb
  simp only [Sum.map_inr, Sum.inr.injEq] at ha hb
  subst ha hb
  rw [Fin.lt_def] at h₀ ⊢
  simp only [Fin.val_natAdd, Fin.val_castAdd]
  omega

open Classical in
/-- The window element of the red-ordered idempotent is a sum of red-ordered idempotents. -/
theorem eSum_redOrdered_mul_windowElement {ν₀ : Multiset I} {μ : Multiset C}
    (h₂ : μ = (stendhalWeight 2 ν₀).map (windowColour j hj)) :
    eSum Sp (Finset.univ.filter (IsRedOrdered (μ := μ))) *
        (castAlg Sp h₂).symm (windowElement j hj Q Λ Λc ν₀ (redOrderedKLR k Q Λc ν₀)) =
      (castAlg Sp h₂).symm (windowElement j hj Q Λ Λc ν₀ (redOrderedKLR k Q Λc ν₀)) := by
  subst h₂
  change eSum Sp _ * windowElement j hj Q Λ Λc ν₀ (redOrderedKLR k Q Λc ν₀) =
    windowElement j hj Q Λ Λc ν₀ (redOrderedKLR k Q Λc ν₀)
  rw [redOrderedKLR, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [windowElement_e, eSum_mul_e]
  exact ite_eq_left_iff.2 fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    isRedOrdered_map_windowColour t (Finset.mem_filter.1 ht).2⟩)).elim

variable (b η ν₀ : Multiset I) {γ' δ' : Multiset C}
  (hγ' : b.map Sum.inl = γ') (hδ' : (stendhalWeight 2 η).map (windowColour j hj) = δ')
  (h₂ : γ' + δ' = (stendhalWeight 2 ν₀).map (windowColour j hj))
  (N : Type) [AddCommGroup N] [Module k N] [Module (TensorKLR Sp γ' δ') N]
  [IsScalarTower k (TensorKLR Sp γ' δ') N]
  (hQ : KLRSymm Q) {P : Type} [AddCommGroup P] [Module (StendhalAlgebra k Q Λc ν₀) P]
  (φ : Ind Sp γ' δ' N →+ P) (hφs : Function.Surjective φ)
  (hφ : ∀ (g : KLRAlgebra k S (stendhalWeight 2 ν₀)) (x : Ind Sp γ' δ' N),
    φ ((castAlg Sp h₂).symm (windowElement j hj Q Λ Λc ν₀ g) • x) =
      stendhalOfKLR Q Λc ν₀ g • φ x)
  (hker : ∀ x : Ind Sp γ' δ' N, φ x = 0 ↔
    (castAlg Sp h₂).symm (windowElement j hj Q Λ Λc ν₀ (redOrderedKLR k Q Λc ν₀)) • x = 0)
  {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc ν₀) L']

include hγ' hδ' hQ hφs hφ hker in
/-- **The ordered image of a window-induced module in the labels of `λ⁺` is right orthogonal to
the cap coefficients** (Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half). The
module is induced from a nonempty black block `b` and the rest `(η, μ, μ*)` of the window, read
along the window colours, and the affine KLR algebra of the window acts through
`windowElement`. -/
theorem isRightOrthogonal_of_windowInd_relabel_image (hb : b ≠ 0) (hν : b + η = ν₀)
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    IsRightOrthogonal (StendhalAlgebra k Q Λc ν₀) (WindowCoef Q Λc ν₀ L') P := by
  subst hν hγ' hδ'
  have hb1 : (b.map (Sum.inl : I → I ⊕ Fin 2)).map (windowColour j hj) = b.map Sum.inl := by
    rw [Multiset.map_map]
    rfl
  have hR : (b.map (Sum.inl : I → I ⊕ Fin 2) + stendhalWeight 2 η).map (windowColour j hj) =
      b.map Sum.inl + (stendhalWeight 2 η).map (windowColour j hj) := by
    rw [Multiset.map_add, hb1]
  let R₁ := (windowColourRelabel j hj Q Λ Λc (b.map Sum.inl)).castRight hb1
  let R₂ := windowColourRelabel j hj Q Λ Λc (stendhalWeight 2 η)
  let R := (windowColourRelabel j hj Q Λ Λc (b.map Sum.inl + stendhalWeight 2 η)).castRight hR
  have happ : ∀ (i : Seq (b.map (Sum.inl : I → I ⊕ Fin 2))) (i' : Seq (stendhalWeight 2 η)),
      R.equiv (i.append i') = (R₁.equiv i).append (R₂.equiv i') := by
    intro i i'
    rw [SeqRelabel.castRight_equiv, SeqRelabel.castRight_equiv, windowColourRelabel_equiv,
      windowColourRelabel_equiv, windowColourRelabel_equiv]
    exact Seq.seqCast_map_append hb1 rfl hR i i'
  have hRR : ∀ i, seqCast h₂ (R.equiv i) =
      Seq.map (windowColour j hj) (seqCast (windowWeight_eq b η) i) := by
    intro i
    apply Subtype.ext
    funext a
    rw [seqCast_apply, SeqRelabel.castRight_equiv, seqCast_apply, windowColourRelabel_equiv]
    simp only [Seq.map, Function.comp_apply]
    rw [seqCast_apply]
    rfl
  have hkey : ∀ a, relabelHom R a = (castAlg Sp h₂).symm
      (windowElement j hj Q Λ Λc (b + η) (castAlg S (windowWeight_eq b η) a)) := fun a =>
    (AlgEquiv.eq_symm_apply _).2
      (castAlg_relabelHom_eq_windowElement (windowWeight_eq b η) h₂ R hRR a)
  let _ : Module (TensorKLR S (b.map Sum.inl) (stendhalWeight 2 η)) N :=
    Module.compHom N (tensorRelabel R₁ R₂).toRingHom
  have _ : IsScalarTower k (TensorKLR S (b.map Sum.inl) (stendhalWeight 2 η)) N :=
    ⟨fun c d n => by
      change tensorRelabel R₁ R₂ (c • d) • n = c • (tensorRelabel R₁ R₂ d • n)
      rw [map_smul, smul_assoc]⟩
  let rI := relabelInd R₁ R₂ R happ (LinearEquiv.refl k N) (fun _ _ => rfl)
  refine isRightOrthogonal_of_windowInd_image N hQ (φ.comp rI.toAddMonoidHom)
    (hφs.comp rI.surjective) (fun a x => ?_) (fun x => ?_) hb hL'
  · have hs : rI (a • x) = relabelHom R a • rI x :=
      relabelInd_smul R₁ R₂ R happ (LinearEquiv.refl k N) (fun _ _ => rfl) a x
    change φ (rI (a • x)) = _ • φ (rI x)
    rw [hs, hkey, hφ, windowStendhalQuot_apply]
  · let a := (castAlg S (windowWeight_eq b η)).symm (redOrderedKLR k Q Λc (b + η))
    have hs : rI (a • x) = relabelHom R a • rI x :=
      relabelInd_smul R₁ R₂ R happ (LinearEquiv.refl k N) (fun _ _ => rfl) a x
    have ha : castAlg S (windowWeight_eq b η) a = redOrderedKLR k Q Λc (b + η) :=
      AlgEquiv.apply_symm_apply _ _
    change φ (rI x) = 0 ↔ _
    rw [hker, ← castAlg_symm_redOrderedKLR, ← ha, ← hkey, ← hs, AlgEquiv.symm_apply_apply]
    exact LinearEquiv.map_eq_zero_iff rI

open Classical in
include hγ' hδ' hQ hφs hφ in
/-- **The criterion with the window loadings of an inner Mackey piece**: the kernel may be
given by a set `T` of loadings applied after the window element of the red-ordered idempotent,
as long as `T` is empty or consists of all red-ordered loadings. -/
theorem isRightOrthogonal_of_windowInd_relabel_loadings (T : Finset (Seq (γ' + δ')))
    (hT : T.Nonempty → T = Finset.univ.filter (IsRedOrdered (μ := γ' + δ')))
    (hkerT : ∀ x : Ind Sp γ' δ' N, φ x = 0 ↔ eSum Sp T •
      ((castAlg Sp h₂).symm (windowElement j hj Q Λ Λc ν₀ (redOrderedKLR k Q Λc ν₀)) • x) = 0)
    (hb : b ≠ 0) (hν : b + η = ν₀)
    (hL' : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L'), ¬ IsCapGood ν₀ w →
      TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (e w)) • v = 0) :
    IsRightOrthogonal (StendhalAlgebra k Q Λc ν₀) (WindowCoef Q Λc ν₀ L') P := by
  rcases T.eq_empty_or_nonempty with hT0 | hTn
  · have : Subsingleton P := ⟨fun y y' => by
      obtain ⟨x, rfl⟩ := hφs y
      obtain ⟨x', rfl⟩ := hφs y'
      rw [(hkerT x).2 (by rw [hT0, eSum_empty, zero_smul]),
        (hkerT x').2 (by rw [hT0, eSum_empty, zero_smul])]⟩
    exact IsRightOrthogonal.of_subsingleton
  refine isRightOrthogonal_of_windowInd_relabel_image b η ν₀ hγ' hδ' h₂ N hQ φ hφs hφ
    (fun x => (hkerT x).trans ?_) hb hν hL'
  rw [smul_smul, hT hTn, eSum_redOrdered_mul_windowElement]

end Categorification.Stendhal.CupCap
