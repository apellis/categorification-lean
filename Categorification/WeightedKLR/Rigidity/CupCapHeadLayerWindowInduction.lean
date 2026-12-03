/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CornerCoinducedExt
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockConcatStendhal
import Categorification.WeightedKLR.Rigidity.CupCapWindowCoefRightOrthogonal

/-!
# Descent of induction across the window

For the head-strand filtration in the trace half of Webster, arXiv:1309.3796v3, §7.3,
Lemma 7.19, consider a term induced with a nonempty black block to the left of the window.
The action descends to the Stendhal quotient. The opposite corner idempotent kills the
cap coefficients because every loading contributing to it ends in a black strand.
Base change preserves right orthogonality, which the window trace proves for the corner-induced
module with these coefficients. The finite dual basis of the opposite corner gives vanishing
in every Ext degree after the same base change.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type}
  {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ} {γ η : Multiset I}

set_option hygiene false in
local notation "S" => stendhalQ Q Λc
set_option hygiene false in
local notation "D" => TensorKLR S (Multiset.map Sum.inl γ) (stendhalWeight 2 η)
set_option hygiene false in
local notation "B" => StendhalAlgebra k Q Λ γ ⊗[k] StendhalAlgebra k Q Λc η
set_option hygiene false in
local notation "Λp" => plusLabels Λ Λc 0 le_rfl
set_option hygiene false in
local notation "A" => StendhalAlgebra k Q Λp (γ + η)
set_option hygiene false in
local notation "J" => Ind S (Multiset.map Sum.inl γ) (stendhalWeight 2 η)

private theorem frontLoading_last_ne (hγ : γ ≠ 0) (w : Seq (stendhalWeight 2 (γ + η)))
    (hw : w ∈ frontSet (ℓ := 0) γ η) :
    w.lbl ⟨Multiset.card (stendhalWeight 2 (γ + η)) - 1,
      Nat.sub_lt (lt_of_lt_of_le (by norm_num) (two_le_card_stendhalWeight (γ + η))) one_pos⟩ ≠
      .inr 1 := by
  obtain ⟨s, t, rfl⟩ := mem_frontSet.1 hw
  have hpos : 0 < Multiset.card (stendhalWeight 0 γ) := by
    simpa [stendhalWeight] using Multiset.card_pos.2 hγ
  let a : Fin (Multiset.card (stendhalWeight 0 γ)) :=
    ⟨Multiset.card (stendhalWeight 0 γ) - 1, Nat.sub_lt hpos one_pos⟩
  rw [insertSeq_lbl_ge s (Nat.zero_le _) t a (Nat.zero_le _) (by
    have h := card_plus' (I := I) (ℓ := 0) (ν := γ) (ν₀ := η)
    change Multiset.card (stendhalWeight 2 (γ + η)) =
      Multiset.card (stendhalWeight 0 γ) + Multiset.card (stendhalWeight 2 η) at h
    change Multiset.card (stendhalWeight 2 (γ + η)) - 1 =
      Multiset.card (stendhalWeight 0 γ) - 1 + Multiset.card (stendhalWeight 2 η)
    omega)]
  cases s.lbl a with
  | inl b => exact Sum.inl_ne_inr
  | inr r => exact r.elim0

section Coefficients

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λp (γ + η)) L']

/-- The right black-block corner kills coefficients supported at the cap loadings: its
loadings end in black, while cap loadings end in `μ*`. -/
theorem blockTensorR_one_smul_windowCoef (hγ : γ ≠ 0)
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λp (γ + η) (cupMap k Q Λp (γ + η) (e w)) • v = 0)
    (v : WindowCoef Q Λp (γ + η) L') : blockTensorR Q Λ Λc γ η 1 • v = 0 := by
  have hfront (y : WindowCoef Q Λp (γ + η) L') :
      frontIdem Q Λ Λc γ η • y = 0 := by
    change botMap k Q Λ Λc 0 le_rfl γ η (eSum _ (frontSet γ η)) • y = 0
    rw [eSum, map_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun w hw => ?_
    exact e_smul_windowCoef_of_last_ne hL' w (frontLoading_last_ne hγ w hw) y
  rw [blockTensorR_one]
  obtain ⟨b, hb⟩ := frontStendhal_eq Q Λ Λc (ν := γ) (ν₀ := η) 1
  rw [hb, ← frontIdem_mul_frontBot Q Λ Λc b, mul_smul, hfront]

end Coefficients

section Induction

variable [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}

variable (Q Λ Λc γ η) in
/-- Induction from the two Stendhal factors, with the black factor at the left of the window. -/
abbrev WindowCornerInduced (N : Type) [AddCommGroup N] [Module k N] [Module B N] :=
  BalancedTensor k A B (CornerLeftIdeal (k := k) («A» := A) («D» := B)
    (blockTensor Q Λ Λc γ η)) N

variable (N : Type) [nAdd : AddCommGroup N] [nD : Module D N] [nB : Module B N]
  (hN : ∀ (d : D) (n : N), windowFactorQuot Q Λ Λc γ η d • n = d • n)

include hN in
private theorem windowFactor_e_smul (i : Seq (Multiset.map (Sum.inl : I → I ⊕ Fin 2) γ))
    (w : Seq (stendhalWeight 2 η)) (hw : ¬ IsRedOrdered w) (n : N) :
    (e i ⊗ₜ e w : D) • n = 0 := by
  rw [← hN, windowFactorQuot, Algebra.TensorProduct.map_tmul]
  have hzero : cupMap k Q Λc η (e w) = 0 := stendhalOfKLR_e_of_not hw
  rw [hzero, TensorProduct.tmul_zero, zero_smul]

include hN in
private theorem windowFactor_redDot_smul (r : Fin 2) (n : N) :
    (1 ⊗ₜ klrRedDotSum Q Λc (stendhalWeight 2 η) r : D) • n = 0 := by
  rw [← hN, windowFactorQuot, Algebra.TensorProduct.map_tmul, klrRedDotSum_stendhalWeight]
  have hzero : cupMap k Q Λc η (redDotSum Q Λc η r) = 0 := stendhalOfKLR_redDotSum r
  rw [hzero, TensorProduct.tmul_zero, zero_smul]

omit [DecidableEq I] in
private theorem mem_blackBlock_isLeft (x : I ⊕ Fin 2)
    (hx : x ∈ Multiset.map (Sum.inl : I → I ⊕ Fin 2) γ) : x.isLeft := by
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
  rfl

variable [nk : Module k N] [nTower : IsScalarTower k D N] (hQ : KLRSymm Q)

/-- The module induced with a black block on the left of the window, with scalars descended
to the Stendhal algebra. -/
abbrev windowIndModule : Module A (J N) :=
  indQuotModule (windowWeight_eq γ η) (stendhalQ_symm (Q := Q) (Λ := Λc) hQ) mem_blackBlock_isLeft
    (windowQuot_surjective Q Λ Λc γ η) (fun a => (windowQuot_eq_zero_iff Q Λ Λc γ η a).1)
    N (windowFactor_e_smul N hN) (windowFactor_redDot_smul N hN)

/-- Base change for the square of window quotient maps, with the inducing module
and its scalar actions as parameters. -/
private def windowFactorBaseChange :=
  @indQuotBaseChangeEquiv I inferInstance k inferInstance 2 Q Λc
    (Multiset.map Sum.inl γ) (stendhalWeight 2 η) (γ + η)
    (windowWeight_eq γ η) (stendhalQ_symm (Q := Q) (Λ := Λc) hQ)
    (mem_blackBlock_isLeft (γ := γ))
    A B (inferInstanceAs (Ring A)) (inferInstanceAs (Algebra k A))
    (inferInstanceAs (Ring B)) (inferInstanceAs (Algebra k B))
    (windowQuot Q Λ Λc γ η) (windowQuot_surjective Q Λ Λc γ η)
    (fun a => (windowQuot_eq_zero_iff Q Λ Λc γ η a).1)
    (windowFactorQuot Q Λ Λc γ η)
    (windowFactorQuot_surjective (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η))
    (blockTensor Q Λ Λc γ η)
    (windowRelabel_concat_stendhal (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η))

/-- Descended window induction is the module induced from the Stendhal corner over the
two-red Stendhal algebra. -/
private def windowIndCornerEquiv :=
  let changeScalars := windowFactorBaseChange (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) hQ
  @changeScalars N nAdd nk nD nTower nB hN
    (windowFactor_e_smul (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N hN)
    (windowFactor_redDot_smul (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N hN)

/-- Right orthogonality of induction from the Stendhal factors passes to the descended
induction from the KLR factors. -/
theorem isRightOrthogonal_windowInd_of_corner {L : Type} [AddCommGroup L] [Module A L]
    (hcorner : IsRightOrthogonal A L
      (WindowCornerInduced (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N)) :
    let _ := windowIndModule (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N hN hQ
    IsRightOrthogonal A L (J N) := by
  let _ := windowIndModule (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N hN hQ
  exact IsRightOrthogonal.of_linearEquiv (C := A) (L := L) (G' := J N) hcorner
    (windowIndCornerEquiv (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N hN hQ).symm

end Induction

section CapOrthogonal

open CategoryTheory CategoryTheory.Abelian

private theorem subsingleton_ext_of_iso_target {R : Type} [Ring R] {L X Y : ModuleCat R}
    (e : X ≅ Y) (n : ℕ) (h : Subsingleton (Ext L Y n)) : Subsingleton (Ext L X n) :=
  @Function.Injective.subsingleton _ _ _ (AddCommGrpCat.injective_of_mono
    ((extFunctorObj L n).mapIso e).hom) h

private def HasCornerDualBasis {R T : Type} [Ring R] [Ring T] (δ : T →ₙ+* R)
    (ι : Type) [Fintype ι] : Prop :=
  ∃ (gen : ι → R) (coord : ι → R →+ T),
    (∀ i d y, coord i (δ d * y) = d * coord i y) ∧
    (∀ y, δ 1 * y = ∑ i, δ (coord i y) * gen i)

private theorem subsingleton_ext_of_cornerDualBasis {R T : Type} [Ring R] [Ring T]
    (δ : T →ₙ+* R) {ι : Type} [Fintype ι] (hBasis : HasCornerDualBasis δ ι)
    (L : ModuleCat R) (V : ModuleCat T) (hL : ∀ x : L, δ 1 • x = 0) (n : ℕ) :
    Subsingleton (Ext L ((CornerCoindAlong.functor δ).obj V) n) := by
  obtain ⟨gen, coord, hcoord, hsum⟩ := hBasis
  exact CornerCoindAlong.subsingleton_ext δ gen coord hcoord hsum L V hL n

section CornerExt

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

private def windowOppositeCorner (Q : I → I → MvPolynomial (Fin 2) k)
    (Λ : Fin 0 → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ) (γ η : Multiset I) : B →ₙ+* A :=
  NonUnitalRingHomClass.toNonUnitalRingHom (blockTensorSwap Q Λ Λc γ η)

private theorem canWord_spec (m : ℕ) (w : Equiv.Perm (Fin m)) :
    IsReduced m (canWord m w) ∧ wordProd m (canWord m w) = w :=
  ⟨isReduced_canWord m w, wordProd_canWord m w⟩

variable [frontDec : DecidableEq (FrontGen 0 γ η)] (hQ : KLRSymm Q)

private def windowFrontCoord : FrontGen 0 γ η → A →+ B :=
  fun i => (flipFrontCoord Q Λ Λc (canWord _) hQ (canWord_spec _) (canWord_spec _)
    (canWord_spec _) i).toAddMonoidHom

private theorem windowFrontCoord_mul (i : FrontGen 0 γ η) (b : B) (y : A) :
    windowFrontCoord (Λ := Λ) (Λc := Λc) hQ i (windowOppositeCorner Q Λ Λc γ η b * y) =
      b * windowFrontCoord (Λ := Λ) (Λc := Λc) hQ i y :=
  flipFrontCoord_blockTensorSwap_mul hQ (canWord_spec _) (canWord_spec _) (canWord_spec _) i b y

variable [frontFintype : Fintype (FrontGen 0 γ η)]

private theorem windowFrontCoord_sum (y : A) :
    windowOppositeCorner Q Λ Λc γ η 1 * y = ∑ i : FrontGen 0 γ η,
      windowOppositeCorner Q Λ Λc γ η (windowFrontCoord hQ i y) *
        genEltF Q Λ Λc (canWord _) i :=
  blockTensorSwap_one_mul_eq_sum hQ (canWord_spec _) (canWord_spec _) (canWord_spec _) y

include hQ frontDec frontFintype in
private theorem windowOppositeCorner_hasDualBasis :
    @HasCornerDualBasis A B _ _ (windowOppositeCorner Q Λ Λc γ η) (FrontGen 0 γ η) _ :=
  ⟨genEltF Q Λ Λc (canWord _), windowFrontCoord hQ, windowFrontCoord_mul hQ,
    windowFrontCoord_sum hQ⟩

end CornerExt

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  (N : Type) [AddCommGroup N] [Module k N] [Module B N]
  [IsScalarTower k B N] (hQ : KLRSymm Q)
  {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λp (γ + η)) L']

include hQ in
/-- A nonempty black block gives a corner-induced module right orthogonal to cap coefficients
supported on the cap loadings, by the trace pairing on the two window corners. -/
theorem isRightOrthogonal_windowCornerCap (hγ : γ ≠ 0)
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λp (γ + η) (cupMap k Q Λp (γ + η) (e w)) • v = 0) :
    IsRightOrthogonal A (WindowCoef Q Λp (γ + η) L')
      (WindowCornerInduced (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N) := by
  classical
  let _ : Fintype (FrontGen 0 γ η) := Fintype.ofFinite _
  exact isRightOrthogonal_inducedEndCorner (Q := Q) (Λ := Λ) (Λc := Λc)
    (ν := γ) (ν₀ := η) (ρ₁ := canWord _) (ρ₂ := canWord _) (ρ₃ := canWord _)
    hQ (fun w => ⟨isReduced_canWord _ w, wordProd_canWord _ w⟩)
    (fun w => ⟨isReduced_canWord _ w, wordProd_canWord _ w⟩)
    (fun w => ⟨isReduced_canWord _ w, wordProd_canWord _ w⟩) N
    (blockTensorR_one_smul_windowCoef hγ hL')

private def windowCornerCoindIso :
    ModuleCat.of A (WindowCornerInduced (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N) ≅
      (CornerCoindAlong.functor (windowOppositeCorner Q Λ Λc γ η)).obj (ModuleCat.of B N) := by
  classical
  let _ : Fintype (FrontGen 0 γ η) := Fintype.ofFinite _
  exact (inducedEndCornerEquiv Q Λ Λc (canWord _) (canWord _) hQ
    (canWord_spec _) (canWord_spec _) (canWord_spec _) N).toModuleIso

include hQ in
private theorem subsingleton_ext_windowCornerCap (hγ : γ ≠ 0)
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λp (γ + η) (cupMap k Q Λp (γ + η) (e w)) • v = 0)
    (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of A (WindowCoef Q Λp (γ + η) L')) (ModuleCat.of A
      (WindowCornerInduced (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N)) n) := by
  classical
  let _ : Fintype (FrontGen 0 γ η) := Fintype.ofFinite _
  let L := ModuleCat.of A (WindowCoef Q Λp (γ + η) L')
  have hL (x : L) : windowOppositeCorner Q Λ Λc γ η 1 • x = 0 := by
    change blockTensorSwap Q Λ Λc γ η 1 • x = 0
    rw [blockTensorSwap_one]
    exact blockTensorR_one_smul_windowCoef hγ hL' x
  have hBasis :=
    windowOppositeCorner_hasDualBasis (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) (hQ := hQ)
  have hExt := @subsingleton_ext_of_cornerDualBasis A B _ _
    (windowOppositeCorner Q Λ Λc γ η) (FrontGen 0 γ η) _ hBasis L (ModuleCat.of B N) hL n
  exact subsingleton_ext_of_iso_target (windowCornerCoindIso N hQ) n hExt

variable [Module D N] [IsScalarTower k D N]
  (hN : ∀ (d : D) (n : N), windowFactorQuot Q Λ Λc γ η d • n = d • n)

/-- An induced window term with a nonempty left black block is right orthogonal to cap
coefficients (Webster, arXiv:1309.3796v3, proof of Lemma 7.19, trace half). -/
theorem isRightOrthogonal_windowInd (hγ : γ ≠ 0)
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λp (γ + η) (cupMap k Q Λp (γ + η) (e w)) • v = 0) :
    let _ := windowIndModule N hN hQ
    IsRightOrthogonal A (WindowCoef Q Λp (γ + η) L') (J N) :=
  isRightOrthogonal_windowInd_of_corner N hN hQ (isRightOrthogonal_windowCornerCap N hQ hγ hL')

private def windowIndCornerIso :
    let _ := windowIndModule N hN hQ
    ModuleCat.of A (J N) ≅
      ModuleCat.of A (WindowCornerInduced (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N) := by
  let _ := windowIndModule N hN hQ
  exact (windowIndCornerEquiv (Q := Q) (Λ := Λ) (Λc := Λc) (γ := γ) (η := η) N hN hQ).toModuleIso

/-- All Ext groups from the cap coefficients to an induced window term with a nonempty left
black block vanish over the Stendhal quotient. This is the window calculation for the trace
half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19. -/
theorem subsingleton_ext_windowInd (hγ : γ ≠ 0)
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λp (γ + η) (cupMap k Q Λp (γ + η) (e w)) • v = 0)
    (n : ℕ) :
    let _ := windowIndModule N hN hQ
    Subsingleton (Ext (ModuleCat.of A (WindowCoef Q Λp (γ + η) L')) (ModuleCat.of A (J N)) n) := by
  let _ := windowIndModule N hN hQ
  exact subsingleton_ext_of_iso_target (windowIndCornerIso (N := N) (hQ := hQ) (hN := hN)) n
    (subsingleton_ext_windowCornerCap N hQ hγ hL' n)

end CapOrthogonal

end Categorification.Stendhal.CupCap
