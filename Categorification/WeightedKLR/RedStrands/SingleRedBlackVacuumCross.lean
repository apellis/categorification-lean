/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedBlackVacuumDots
import Categorification.WeightedKLR.RedStrands.SingleRedBlackStepCross

set_option backward.isDefEq.respectTransparency false

/-!
# The crossings act on `F_𝐢 T^λ_∅` by the crossings of `T^λ`, one red strand

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22 (b), one red strand: under `F_{t₀} ⋯ F_{tₙ} T^λ_∅ ≅ e(tₙ ⋯ t₀) T^λ`
(`SingleRed.upWordBlockIso`) the crossing of two adjacent strands acts as the right
multiplication by `-ψ_j` (equal colours, KL III convention) or `ψ_j` (different colours).

* `SingleRed.upWordCross t d`: the crossing of the strands at depths `d`, `d + 1` of `upWord t`;
* **`SingleRed.upWordCross_block`**: its action through `upWordBlockIso`, by
  `SingleRed.crossCoeff`; the two top strands are `SingleRed.upWordCross_block_zero`, the
  induction step is `SingleRed.upWord_whiskerRight_block`;
* **`SingleRed.vacuumSeqHom_cross`**: the crossing part of the hypothesis `hgen` of
  `SingleRed.blackRegularVacuumDerivedTensorIsoId`;
* **`SingleRed.vacuumSeqHom_generators`**: `hgen` itself (dots and crossings);
* **`SingleRed.blackRegularVacuumDerivedTensorIsoIdOfEquivariant`**:
  `blackRegularVacuumDerivedTensorIsoId` with `hgen` discharged.

The hypotheses are those of `blackPresCL`, including the route hypothesis `hΛ₀` of
`blackRouqFamily`, and `hsym : KLRSymm Q`.
-/

noncomputable section

namespace Categorification.Stendhal.SingleRed

open CategoryTheory CategoryTheory.Limits MulOpposite KLR KLRAlgebra TwoRep QuantumGroup
  KL3.Diagram CyclotomicAction DoubleDiagram StringDiagrams
open scoped Classical
open Bicategory

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe w u₁

variable {I : Type} {k : Type} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 1 → I →₀ ℕ}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {hQ : IsRouquierQ C Q}
  {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{0, 0, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := 1)) 0 :
      I ⊕ Fin 1 → ℤ) P)
  (hwf : P.WFDom)
  [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin 1, (Λ r i : ℤ))
  (hsym : KLRSymm Q)

set_option hygiene false in
local notation "𝕊" β => (DerivedCategory.singleFunctor
  (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ) 0)

set_option hygiene false in
local notation "𝔹" => RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat

set_option hygiene false in
local notation "𝔽" => Stendhal.blackPresCL hP hwf hΛ₀ hsym

/-- `blackStepIso` is natural in the 1-morphism `y = tl ≫ hd` along an equality. -/
theorem blackStepIso_map₂_eqToHom {a : 𝔹} {r c : X} (tl : a ⟶ (⟨⟨r⟩⟩ : 𝔹))
    (hd : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩) (i : I)
    (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), r⟩])
    (M : ((𝔽).obj a).carrier) {μ β : Multiset I} (pμ : blockWeight RD Λ₀ μ = r)
    (pβ : blockWeight RD Λ₀ β = c) (hβ : ({i} : Multiset I) + μ = β)
    (y y' : a ⟶ ⟨⟨c⟩⟩) (h : y' = y) (hy : y = tl ≫ hd) (hy' : y' = tl ≫ hd) (s : Seq μ)
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨β, pβ⟩).map
        (((𝔽).map₂ (eqToHom h)).hom.app M) ≫
        (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W).hom =
      (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y' hy' s W).hom := by
  subst h
  rw [eqToHom_refl, PrelaxFunctor.map₂_id,
    show ((𝟙 ((𝔽).map y')) : (𝔽).map y' ⟶ (𝔽).map y').hom.app M = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- **`upWordBlockIso` through any decomposition `vacHom t ≫ hd`** of `vacHom (i :: t)`, whose
tail ends in a region `c₁` equal (not necessarily definitionally) to the left region of `t`. -/
theorem upWordBlockIso_cons_eq (i : I) (t : List I) {c₁ c : X}
    (hc₁ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c₁) (hd : (⟨⟨c₁⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩)
    (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), c₁⟩])
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: t)) = c)
    (h : vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc =
      vacHom (k := k) hQ RD Λ₀ (upWord t) hc₁ ≫ hd)
    (pμ : blockWeight RD Λ₀ (t : Multiset I) = c₁)
    (p : blockWeight RD Λ₀ ((i :: t : List I) : Multiset I) = c) :
    upWordBlockIso hP hwf hΛ₀ hsym (i :: t) hc p =
      blackStepIso hP hwf hΛ₀ hsym (vacHom (k := k) hQ RD Λ₀ (upWord t) hc₁) hd i hw
          (blackRegularVacuum Q Λ RD Λ₀) pμ p (cons_coe_eq i t) _ h (listSeq t)
          (upWordBlockIso hP hwf hΛ₀ hsym t hc₁ pμ) ≪≫
        (𝕊 _).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
          (TensorProductAlgebra k Q Λ ((i :: t : List I) : Multiset I))ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ _ s))) (appendSeq_listSeq i t))) := by
  subst hc₁
  obtain rfl : hd = (CL.presCL RD k (univScalars hQ RD)).headHom
      (LinearCat.revHom (vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc))
      ⟨up i, KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t)⟩ _ rfl :=
    Presentation.Bicat.Hom.ext (Obj.ext (LinearCat.revHom hd).start_eq hw)
  rw [upWordBlockIso, blackStepIso, Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc,
    Iso.trans_assoc]
  rfl

/-! ### Swapping two adjacent letters of a word -/

/-- The word `t` with the letters at depths `d` and `d + 1` from the top swapped (the strands at
positions `|t| - 2 - d` and `|t| - 1 - d` of `listSeq t`). -/
def swapDepthAux : ℕ → List I → List I
  | 0, i :: j :: rest => j :: i :: rest
  | d + 1, i :: t => i :: swapDepthAux d t
  | _, t => t

/-- The word `t` with the letters at depths `d` and `d + 1` from the top swapped. -/
abbrev swapDepth (t : List I) (d : ℕ) : List I := swapDepthAux d t

theorem coe_swapDepth : (t : List I) → (d : ℕ) → ((swapDepth t d : List I) : Multiset I) = t
  | i :: j :: rest, 0 => by
    change ((j :: i :: rest : List I) : Multiset I) = _
    simp only [← Multiset.cons_coe]
    exact Multiset.cons_swap _ _ _
  | i :: t, d + 1 => by
    change ((i :: swapDepth t d : List I) : Multiset I) = _
    rw [← Multiset.cons_coe, coe_swapDepth t d, Multiset.cons_coe]
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | [_], 0 => rfl

variable (RD Λ₀) in
theorem wt_upWord_swapDepth (t : List I) (d : ℕ) :
    KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (swapDepth t d)) =
      KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) := by
  rw [wt_upWord, wt_upWord, coe_swapDepth]

variable (hQ RD Λ₀) in
/-- The head `F_i` of the word `i :: t` out of the vacuum region. -/
def headOf (i : I) (t : List I) {c : X}
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: t)) = c) :
    (⟨⟨(KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) : X)⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩ :=
  (CL.presCL RD k (univScalars hQ RD)).headHom
    (LinearCat.revHom (vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc))
    ⟨up i, KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t)⟩ _ rfl

variable (hQ RD Λ₀) in
/-- The decomposition `vacHom (i :: t) = vacHom t ≫ F_i` of a word out of the vacuum region. -/
theorem vacHom_cons_eq (i : I) (t : List I) {c : X}
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: t)) = c) :
    vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc =
      vacHom (k := k) hQ RD Λ₀ (upWord t) rfl ≫ headOf RD Λ₀ hQ i t hc :=
  ((CL.presCL RD k (univScalars hQ RD)).headHom_comp_tailHom _ _ _ rfl).symm

variable (hQ RD Λ₀) in
/-- The decomposition `vacHom (i :: t) = vacHom t ≫ hd` through any upward strand `hd` whose
right region `c₁` is equal (not necessarily definitionally) to the left region of `t`. -/
theorem vacHom_cons_eq_comp (i : I) (t : List I) {c₁ c : X}
    (hc₁ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c₁) (hd : (⟨⟨c₁⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩)
    (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), c₁⟩])
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: t)) = c) :
    vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc =
      vacHom (k := k) hQ RD Λ₀ (upWord t) hc₁ ≫ hd := by
  subst hc₁
  obtain rfl : hd = headOf RD Λ₀ hQ i t hc :=
    Presentation.Bicat.Hom.ext (Obj.ext (LinearCat.revHom hd).start_eq hw)
  exact vacHom_cons_eq RD Λ₀ hQ i t hc

variable (hQ RD Λ₀) in
/-- `upWordCross`, by recursion on the depth first. -/
def upWordCrossAux : (d : ℕ) → (t : List I) → {c : X} →
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c) →
    (vacHom (k := k) hQ RD Λ₀ (upWord t) hc ⟶
      vacHom (k := k) hQ RD Λ₀ (upWord (swapDepth t d)) ((wt_upWord_swapDepth RD Λ₀ t d).trans hc))
  | 0, i :: j :: rest, _, hc =>
    eqToHom ((vacHom_cons_eq RD Λ₀ hQ i (j :: rest) hc).trans
        (congrArg (· ≫ headOf RD Λ₀ hQ i (j :: rest) hc) (vacHom_cons_eq RD Λ₀ hQ j rest rfl))) ≫
      ((α_ _ _ _).hom ≫
      (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ◁
        upCrossOfWord hQ (headOf RD Λ₀ hQ j rest rfl ≫ headOf RD Λ₀ hQ i (j :: rest) hc)
          (headOf RD Λ₀ hQ i rest rfl ≫ headOf RD Λ₀ hQ j (i :: rest)
            ((wt_upWord_swapDepth RD Λ₀ (i :: j :: rest) 0).trans hc))
          i j _ rfl rfl) ≫
      (α_ _ _ _).inv) ≫
      eqToHom ((vacHom_cons_eq RD Λ₀ hQ j (i :: rest) _).trans
        (congrArg (· ≫ _) (vacHom_cons_eq RD Λ₀ hQ i rest rfl))).symm
  | d + 1, i :: t, _, hc =>
    eqToHom (vacHom_cons_eq RD Λ₀ hQ i t hc) ≫
      (upWordCrossAux d t rfl ▷ headOf RD Λ₀ hQ i t hc) ≫
      eqToHom (vacHom_cons_eq_comp RD Λ₀ hQ i (swapDepth t d) (wt_upWord_swapDepth RD Λ₀ t d)
        (headOf RD Λ₀ hQ i t hc) rfl _).symm
  | _, _, _, _ => 0

variable (hQ RD Λ₀) in
/-- **The crossing of the strands at depths `d` and `d + 1`** of `F_{t₀} ⋯ F_{tₙ}` out of the
vacuum region (the strands at positions `n - 2 - d` and `n - 1 - d` in the order `tₙ ⋯ t₀`). -/
abbrev upWordCross (t : List I) (d : ℕ) {c : X}
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c) :
    vacHom (k := k) hQ RD Λ₀ (upWord t) hc ⟶
      vacHom (k := k) hQ RD Λ₀ (upWord (swapDepth t d))
        ((wt_upWord_swapDepth RD Λ₀ t d).trans hc) :=
  upWordCrossAux RD Λ₀ hQ d t hc

/-! ### The crossings through `upWordBlockIso` -/

/-- `upWordBlockIso` at a block `ν` equal to the content of the word. -/
def upWordBlockIsoCast (t : List I) {ν : Multiset I} (h : (t : Multiset I) = ν) {c : X}
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c) (p : blockWeight RD Λ₀ ν = c) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨ν, p⟩).obj
        (((𝔽).map (vacHom (k := k) hQ RD Λ₀ (upWord t) hc)).obj.obj
          (blackRegularVacuum Q Λ RD Λ₀)) ≅
      (𝕊 ν).obj (ModuleCat.of _
        (idemLeftIdeal (redFirstIdem Q Λ ν (Seq.cast h (listSeq t))))) := by
  subst h
  exact upWordBlockIso hP hwf hΛ₀ hsym t hc p

/-- `blackStepIso` commutes with relabelling the sequence of its input. -/
theorem blackStepIso_trans_eqToIso {a : 𝔹} {r c : X} (tl : a ⟶ (⟨⟨r⟩⟩ : 𝔹))
    (hd : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩) (i : I)
    (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), r⟩])
    (M : ((𝔽).obj a).carrier) {μ β : Multiset I} (pμ : blockWeight RD Λ₀ μ = r)
    (pβ : blockWeight RD Λ₀ β = c) (hβ : ({i} : Multiset I) + μ = β)
    (y : a ⟶ ⟨⟨c⟩⟩) (hy : y = tl ≫ hd) {s s' : Seq μ} (e : s = s')
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) :
    blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s'
        (W ≪≫ (𝕊 μ).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
          (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ μ s))) e))) =
      blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W ≪≫
        (𝕊 β).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
          (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ β (appendSeq i hβ s)))) e)) := by
  subst e
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.trans_refl]

theorem appendSeq_cast_listSeq (i : I) (t : List I) {μ ν : Multiset I}
    (h₁ : (t : Multiset I) = μ) (h : ((i :: t : List I) : Multiset I) = ν)
    (hβ : ({i} : Multiset I) + μ = ν) :
    appendSeq i hβ (Seq.cast h₁ (listSeq t)) = Seq.cast h (listSeq (i :: t)) := by
  subst h₁ h
  exact appendSeq_listSeq i t

/-- `upWordBlockIsoCast` of `i :: t` through `blackStepIso`, for any decomposition of the word
`vacHom (i :: t) = vacHom t ≫ hd`. -/
theorem upWordBlockIsoCast_cons (i : I) (t : List I) {μ ν : Multiset I}
    (h₁ : (t : Multiset I) = μ) (h : ((i :: t : List I) : Multiset I) = ν)
    (hβ : ({i} : Multiset I) + μ = ν) {c₁ c : X}
    (hc₁ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c₁) (hd : (⟨⟨c₁⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩)
    (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), c₁⟩])
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: t)) = c)
    (H : vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc =
      vacHom (k := k) hQ RD Λ₀ (upWord t) hc₁ ≫ hd)
    (pμ : blockWeight RD Λ₀ μ = c₁) (p : blockWeight RD Λ₀ ν = c) :
    upWordBlockIsoCast hP hwf hΛ₀ hsym (i :: t) h hc p =
      blackStepIso hP hwf hΛ₀ hsym (vacHom (k := k) hQ RD Λ₀ (upWord t) hc₁) hd i hw
          (blackRegularVacuum Q Λ RD Λ₀) pμ p hβ _ H (Seq.cast h₁ (listSeq t))
          (upWordBlockIsoCast hP hwf hΛ₀ hsym t h₁ hc₁ pμ) ≪≫
        (𝕊 ν).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
          (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ ν s)))
          (appendSeq_cast_listSeq i t h₁ h hβ))) := by
  subst h₁ h
  exact upWordBlockIso_cons_eq hP hwf hΛ₀ hsym i t hc₁ hd hw hc H pμ p

/-- `upWordBlockIsoCast` of `i :: j :: rest` through two applications of `blackStepIso`. -/
theorem upWordBlockIsoCast_cons_cons (i j : I) (rest : List I) {ν : Multiset I}
    (h : ((i :: j :: rest : List I) : Multiset I) = ν) {c : X}
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: j :: rest)) = c)
    (p : blockWeight RD Λ₀ ν = c)
    (hb : ({j} : Multiset I) + (rest : Multiset I) = ((j :: rest : List I) : Multiset I))
    (hδ : ({i} : Multiset I) + ((j :: rest : List I) : Multiset I) = ν)
    (hy : vacHom (k := k) hQ RD Λ₀ (upWord (i :: j :: rest)) hc =
      (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ≫ headOf RD Λ₀ hQ j rest rfl) ≫
        headOf RD Λ₀ hQ i (j :: rest) hc)
    (e : appendSeq i hδ (appendSeq j hb (listSeq rest)) =
      Seq.cast h (listSeq (i :: j :: rest))) :
    upWordBlockIsoCast hP hwf hΛ₀ hsym (i :: j :: rest) h hc p =
      blackStepIso hP hwf hΛ₀ hsym
          (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ≫ headOf RD Λ₀ hQ j rest rfl)
          (headOf RD Λ₀ hQ i (j :: rest) hc) i rfl (blackRegularVacuum Q Λ RD Λ₀)
          (wt_upWord RD Λ₀ (j :: rest)).symm p hδ _ hy (appendSeq j hb (listSeq rest))
          (blackStepIso hP hwf hΛ₀ hsym (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl)
            (headOf RD Λ₀ hQ j rest rfl) j rfl (blackRegularVacuum Q Λ RD Λ₀)
            (wt_upWord RD Λ₀ rest).symm (wt_upWord RD Λ₀ (j :: rest)).symm hb _ rfl
            (listSeq rest) (upWordBlockIso hP hwf hΛ₀ hsym rest rfl
              (wt_upWord RD Λ₀ rest).symm)) ≪≫
        (𝕊 ν).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
          (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ ν s))) e)) := by
  rw [upWordBlockIsoCast_cons hP hwf hΛ₀ hsym i (j :: rest) rfl h hδ rfl
      (headOf RD Λ₀ hQ i (j :: rest) hc) rfl hc hy (wt_upWord RD Λ₀ (j :: rest)).symm p,
    upWordBlockIsoCast_cons hP hwf hΛ₀ hsym j rest rfl rfl hb rfl
      (headOf RD Λ₀ hQ j rest rfl) rfl rfl (vacHom_cons_eq RD Λ₀ hQ j rest rfl)
      (wt_upWord RD Λ₀ rest).symm (wt_upWord RD Λ₀ (j :: rest)).symm]
  rw [blackStepIso_trans_eqToIso hP hwf hΛ₀ hsym (e := appendSeq_cast_listSeq j rest rfl rfl hb),
    Iso.trans_assoc, ← Functor.mapIso_trans, eqToIso_trans]
  rfl

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
variable (Q Λ) in
/-- The right multiplication by which the crossing of the strands at depths `d` and `d + 1` of
the word `t` acts: `-ψ_j` for strands of the same colour (KL III convention), `ψ_j` otherwise. -/
def crossCoeff (ν : Multiset I) (t : List I) (d j : ℕ) : (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ :=
  if t[d]? = t[d + 1]? then -op (insertRed Q Λ ν (KLRAlgebra.ψ j))
  else op (insertRed Q Λ ν (KLRAlgebra.ψ j))

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
theorem crossCoeff_of_eq {ν : Multiset I} {t : List I} {d : ℕ} (j : ℕ) (h : t[d]? = t[d + 1]?) :
    crossCoeff Q Λ ν t d j = -op (insertRed Q Λ ν (KLRAlgebra.ψ j)) := by
  unfold crossCoeff
  exact ite_eq_left h

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
theorem crossCoeff_of_ne {ν : Multiset I} {t : List I} {d : ℕ} (j : ℕ) (h : ¬t[d]? = t[d + 1]?) :
    crossCoeff Q Λ ν t d j = op (insertRed Q Λ ν (KLRAlgebra.ψ j)) := by
  unfold crossCoeff
  exact ite_eq_right h

omit [Field k] in
theorem idemRightMul_neg_right {T : Type} [Ring T] (e f c : T) (hf : IsIdempotentElem f) :
    idemRightMul e f (-c) hf = -idemRightMul e f c hf :=
  LinearMap.ext fun _ => Subtype.ext (by simp [idemRightMul])

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
/-- **An old crossing**, as a right multiplication on `e(𝐬 i) T^λ_β`, under the black-strand
map stays the crossing at the same position (Webster, arXiv:1309.3796v3, §4.6, one red
strand). -/
theorem idemRightMul_appendBlackOpOfEq_insertRed_ψ (i : I) {μ β : Multiset I}
    (h : ({i} : Multiset I) + μ = β) (s s' : Seq μ) {j : ℕ} (hj : j + 1 < Multiset.card μ) :
    idemRightMul (redFirstIdem Q Λ β (appendSeq i h s)) (redFirstIdem Q Λ β (appendSeq i h s'))
        (appendBlackOpOfEq Q Λ i h (op (insertRed Q Λ μ (KLRAlgebra.ψ j))))
        (redFirstIdem_isIdempotentElem Q Λ β _) =
      idemRightMul (redFirstIdem Q Λ β (appendSeq i h s)) (redFirstIdem Q Λ β (appendSeq i h s'))
        (op (insertRed Q Λ β (KLRAlgebra.ψ j))) (redFirstIdem_isIdempotentElem Q Λ β _) := by
  have hcut := redFirstIdem_appendSeq_mul_appendBlack_one Q Λ i h s
  subst h
  have h1 : insertRed Q Λ ({i} + μ) (cL Q i μ 1) = appendBlack Q Λ i μ 1 := by
    rw [← appendBlack_insertRed, map_one]
  rw [appendBlackOpOfEq_apply]
  change idemRightMul _ _ (appendBlackOp Q Λ i μ (op _)) _ = _
  rw [appendBlackOp_op, appendBlack_insertRed, cL_ψ (Q := Q) i μ hj, map_mul, h1, op_mul]
  exact idemRightMul_mul_left_of_mul_eq hcut _ _

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
/-- `idemRightMul_appendBlackOpOfEq_insertRed_ψ` with the sign of `crossCoeff`. -/
theorem idemRightMul_appendBlackOpOfEq_crossCoeff (i : I) (t : List I) (d j : ℕ)
    (hj : j + 1 < t.length) {β : Multiset I} (h : ({i} : Multiset I) + (t : Multiset I) = β)
    (s s' : Seq (t : Multiset I)) :
    idemRightMul (redFirstIdem Q Λ β (appendSeq i h s)) (redFirstIdem Q Λ β (appendSeq i h s'))
        (appendBlackOpOfEq Q Λ i h (crossCoeff Q Λ (t : Multiset I) t d j))
        (redFirstIdem_isIdempotentElem Q Λ β _) =
      idemRightMul (redFirstIdem Q Λ β (appendSeq i h s)) (redFirstIdem Q Λ β (appendSeq i h s'))
        (crossCoeff Q Λ β (i :: t) (d + 1) j) (redFirstIdem_isIdempotentElem Q Λ β _) := by
  have hj' : j + 1 < Multiset.card (t : Multiset I) := by simpa using hj
  have hP : ((i :: t)[d + 1]? = (i :: t)[d + 1 + 1]?) ↔ (t[d]? = t[d + 1]?) := by simp
  unfold crossCoeff
  by_cases h₀ : t[d]? = t[d + 1]?
  · rw [ite_eq_left h₀, ite_eq_left (hP.2 h₀), map_neg, idemRightMul_neg_right,
      idemRightMul_neg_right,
      idemRightMul_appendBlackOpOfEq_insertRed_ψ i h s s' hj']
  · rw [ite_eq_right h₀, ite_eq_right (fun h' => h₀ (hP.1 h')),
      idemRightMul_appendBlackOpOfEq_insertRed_ψ i h s s' hj']

/-- `blackStepIso_whiskerRight` followed by relabellings of the sequences, for any multiplier
`c₀` whose image under the black-strand map acts as `c₁`. -/
theorem blackStepIso_whiskerRight_eqToIso_of {a : 𝔹} {r c : X} (tl : a ⟶ (⟨⟨r⟩⟩ : 𝔹))
    (hd : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩) (i : I)
    (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), r⟩])
    (M : ((𝔽).obj a).carrier) {μ β : Multiset I} (pμ : blockWeight RD Λ₀ μ = r)
    (pβ : blockWeight RD Λ₀ β = c) (hβ : ({i} : Multiset I) + μ = β)
    (tl' : a ⟶ (⟨⟨r⟩⟩ : 𝔹)) (θ : tl ⟶ tl')
    (y y' : a ⟶ ⟨⟨c⟩⟩) (hy : y = tl ≫ hd) (hy' : y' = tl' ≫ hd) (s s₂ : Seq μ)
    (s' s₂' : Seq β) (hs : appendSeq i hβ s = s') (hs₂ : appendSeq i hβ s₂ = s₂')
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s))))
    (W' : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl').obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s₂))))
    (c₀ : (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ) (c₁ : (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)
    (hc₁ : idemRightMul (redFirstIdem Q Λ β (appendSeq i hβ s))
        (redFirstIdem Q Λ β (appendSeq i hβ s₂)) (appendBlackOpOfEq Q Λ i hβ c₀)
        (redFirstIdem_isIdempotentElem Q Λ β _) =
      idemRightMul (redFirstIdem Q Λ β (appendSeq i hβ s))
        (redFirstIdem Q Λ β (appendSeq i hβ s₂)) c₁ (redFirstIdem_isIdempotentElem Q Λ β _))
    (hθ : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).map
        (((𝔽).map₂ θ).hom.app M) ≫ W'.hom =
      W.hom ≫ (𝕊 μ).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ μ s)
        (redFirstIdem Q Λ μ s₂) c₀ (redFirstIdem_isIdempotentElem Q Λ μ s₂)))) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨β, pβ⟩).map (((𝔽).map₂
        (eqToHom hy ≫ (θ ▷ hd) ≫ eqToHom hy'.symm)).hom.app M) ≫
        (blackStepIso hP hwf hΛ₀ hsym tl' hd i hw M pμ pβ hβ y' hy' s₂ W' ≪≫
          (𝕊 β).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
            (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ β s))) hs₂))).hom =
      (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W ≪≫
          (𝕊 β).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
            (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ β s))) hs))).hom ≫
        (𝕊 β).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ β s')
          (redFirstIdem Q Λ β s₂') c₁ (redFirstIdem_isIdempotentElem Q Λ β _))) := by
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, eqToIso.hom,
    eqToIso.hom, reassoc_of% (blackStepIso_whiskerRight hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ
      tl' θ y y' hy hy' s s₂ W W' _ hθ),
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hc₁, idemRightMul_eqToHom hs hs₂]

theorem appendSeq_appendSeq_listSeq (i j : I) (rest : List I) {ν : Multiset I}
    (h : ((i :: j :: rest : List I) : Multiset I) = ν)
    (hb : ({j} : Multiset I) + (rest : Multiset I) = ((j :: rest : List I) : Multiset I))
    (hδ : ({i} : Multiset I) + ((j :: rest : List I) : Multiset I) = ν) :
    appendSeq i hδ (appendSeq j hb (listSeq rest)) = Seq.cast h (listSeq (i :: j :: rest)) := by
  have h₁ := appendSeq_cast_listSeq j rest rfl rfl hb
  simp only [Seq.cast_rfl] at h₁
  rw [h₁]
  exact appendSeq_cast_listSeq i (j :: rest) rfl h hδ

/-- `idemRightMul_eqToHom` in degree `0` of the derived category. -/
theorem single_idemRightMul_eqToHom {ν : Multiset I} {s₁ s₂ s₁' s₂' : Seq ν} (h : s₁ = s₁')
    (h' : s₂ = s₂') (y y' : (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ) (hy : y = y') :
    (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁) (redFirstIdem Q Λ ν s₂) y
        (redFirstIdem_isIdempotentElem Q Λ ν s₂))) ≫
        (𝕊 ν).map (eqToHom (congrArg (fun s => ModuleCat.of (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ ν s))) h')) =
      (𝕊 ν).map (eqToHom (congrArg (fun s => ModuleCat.of (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ ν s))) h)) ≫
        (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁')
          (redFirstIdem Q Λ ν s₂') y' (redFirstIdem_isIdempotentElem Q Λ ν s₂'))) := by
  subst hy
  rw [← Functor.map_comp, ← Functor.map_comp, idemRightMul_eqToHom h h']

/-- **The crossing of the two top strands** of `F_i F_j F_{rest}` out of the vacuum region acts
on `e(rest j i) T^λ` as the right multiplication by `crossCoeff`: `-ψ` for equal colours, `ψ`
otherwise (Webster, arXiv:1309.3796v3, Theorem 4.31, §4.6 and proof of Proposition 7.22 (b),
one red strand). -/
theorem upWordCross_block_zero (i j : I) (rest : List I) {c : X}
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: j :: rest)) = c)
    (hc₂ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (j :: i :: rest)) = c)
    (p : blockWeight RD Λ₀ ((i :: j :: rest : List I) : Multiset I) = c)
    (h₂ : ((j :: i :: rest : List I) : Multiset I) = (i :: j :: rest : List I))
    (E₁ : vacHom (k := k) hQ RD Λ₀ (upWord (i :: j :: rest)) hc =
      (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ≫ headOf RD Λ₀ hQ j rest rfl) ≫
        headOf RD Λ₀ hQ i (j :: rest) hc)
    (E₂ : (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ≫ headOf RD Λ₀ hQ i rest rfl) ≫
        headOf RD Λ₀ hQ j (i :: rest) hc₂ =
          vacHom (k := k) hQ RD Λ₀ (upWord (j :: i :: rest)) hc₂) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨_, p⟩).map (((𝔽).map₂ (eqToHom E₁ ≫
        ((α_ _ _ _).hom ≫ (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ◁
          upCrossOfWord hQ (headOf RD Λ₀ hQ j rest rfl ≫ headOf RD Λ₀ hQ i (j :: rest) hc)
            (headOf RD Λ₀ hQ i rest rfl ≫ headOf RD Λ₀ hQ j (i :: rest) hc₂) i j _ rfl rfl) ≫
          (α_ _ _ _).inv) ≫ eqToHom E₂)).hom.app (blackRegularVacuum Q Λ RD Λ₀)) ≫
        (upWordBlockIsoCast hP hwf hΛ₀ hsym (j :: i :: rest) h₂ hc₂ p).hom =
      (upWordBlockIso hP hwf hΛ₀ hsym (i :: j :: rest) hc p).hom ≫
        (𝕊 _).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ _ (listSeq (i :: j :: rest)))
          (redFirstIdem Q Λ _ (Seq.cast h₂ (listSeq (j :: i :: rest))))
          (crossCoeff Q Λ _ (i :: j :: rest) 0 (Multiset.card (rest : Multiset I)))
          (redFirstIdem_isIdempotentElem Q Λ _ _))) := by
  have hb₁ := cons_coe_eq j rest
  have hδ₁ := cons_coe_eq i (j :: rest)
  have hb₂ := cons_coe_eq i rest
  have hδ₂ := (cons_coe_eq j (i :: rest)).trans h₂
  rw [show upWordBlockIso hP hwf hΛ₀ hsym (i :: j :: rest) hc p =
      upWordBlockIsoCast hP hwf hΛ₀ hsym (i :: j :: rest) rfl hc p from rfl,
    upWordBlockIsoCast_cons_cons hP hwf hΛ₀ hsym i j rest rfl hc p hb₁ hδ₁ E₁
      (appendSeq_appendSeq_listSeq i j rest rfl hb₁ hδ₁),
    upWordBlockIsoCast_cons_cons hP hwf hΛ₀ hsym j i rest h₂ hc₂ p hb₂ hδ₂ E₂.symm
      (appendSeq_appendSeq_listSeq j i rest h₂ hb₂ hδ₂)]
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  simp only [LinearCat.vcomp_hom_app, Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, Category.assoc]
  rw [reassoc_of% (blackStepIso_map₂_eqToHom hP hwf hΛ₀ hsym
      (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ≫ headOf RD Λ₀ hQ i rest rfl)
      (headOf RD Λ₀ hQ j (i :: rest) hc₂) j rfl (blackRegularVacuum Q Λ RD Λ₀)
      (wt_upWord RD Λ₀ (i :: rest)).symm p hδ₂
      (vacHom (k := k) hQ RD Λ₀ (upWord (j :: i :: rest)) hc₂) _ E₂ E₂.symm rfl
      (appendSeq i hb₂ (listSeq rest)) _)]
  rw [← blackStepIso_map₂_eqToHom hP hwf hΛ₀ hsym
      (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl ≫ headOf RD Λ₀ hQ j rest rfl)
      (headOf RD Λ₀ hQ i (j :: rest) hc) i rfl (blackRegularVacuum Q Λ RD Λ₀)
      (wt_upWord RD Λ₀ (j :: rest)).symm p hδ₁ _
      (vacHom (k := k) hQ RD Λ₀ (upWord (i :: j :: rest)) hc) E₁ rfl E₁
      (appendSeq j hb₁ (listSeq rest)) _]
  simp only [Category.assoc]
  refine congrArg (fun g => _ ≫ g) ?_
  by_cases hij : i = j
  · subst hij
    rw [reassoc_of% (blackStepIso_cross hP hwf hΛ₀ hsym
      (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl) (headOf RD Λ₀ hQ i rest rfl)
      (headOf RD Λ₀ hQ i (i :: rest) hc) (headOf RD Λ₀ hQ i rest rfl)
      (headOf RD Λ₀ hQ i (i :: rest) hc₂) i i rfl rfl rfl rfl rfl rfl
      (blackRegularVacuum Q Λ RD Λ₀) (wt_upWord RD Λ₀ rest).symm
      (wt_upWord RD Λ₀ (i :: rest)).symm (wt_upWord RD Λ₀ (i :: rest)).symm p hb₁ hδ₁ hb₂ hδ₂
      (listSeq rest) (upWordBlockIso hP hwf hΛ₀ hsym rest rfl (wt_upWord RD Λ₀ rest).symm) _
      (derivedIndCrossOfEq_self_app_single Q Λ hQ hsym i hb₁ hδ₁ (listSeq rest)))]
    refine congrArg (fun g => _ ≫ g) ?_
    have hcc : crossCoeff Q Λ ((i :: i :: rest : List I) : Multiset I) (i :: i :: rest) 0
        (Multiset.card (rest : Multiset I)) =
        -op (insertRed Q Λ _ (KLRAlgebra.ψ (Multiset.card (rest : Multiset I)))) := by
      simp [crossCoeff]
    exact single_idemRightMul_eqToHom
      (appendSeq_appendSeq_listSeq i i rest rfl hb₁ hδ₁)
      (appendSeq_appendSeq_listSeq i i rest h₂ hb₂ hδ₂) _ _ hcc.symm
  · rw [reassoc_of% (blackStepIso_cross hP hwf hΛ₀ hsym
      (vacHom (k := k) hQ RD Λ₀ (upWord rest) rfl) (headOf RD Λ₀ hQ j rest rfl)
      (headOf RD Λ₀ hQ i (j :: rest) hc) (headOf RD Λ₀ hQ i rest rfl)
      (headOf RD Λ₀ hQ j (i :: rest) hc₂) i j rfl rfl rfl rfl rfl rfl
      (blackRegularVacuum Q Λ RD Λ₀) (wt_upWord RD Λ₀ rest).symm
      (wt_upWord RD Λ₀ (j :: rest)).symm (wt_upWord RD Λ₀ (i :: rest)).symm p hb₁ hδ₁ hb₂ hδ₂
      (listSeq rest) (upWordBlockIso hP hwf hΛ₀ hsym rest rfl (wt_upWord RD Λ₀ rest).symm) _
      (derivedIndCrossOfEq_ne_app_single Q Λ hQ hsym hij hb₁ hδ₁ hb₂ hδ₂ (listSeq rest)))]
    refine congrArg (fun g => _ ≫ g) ?_
    have hcc : crossCoeff Q Λ ((i :: j :: rest : List I) : Multiset I) (i :: j :: rest) 0
        (Multiset.card (rest : Multiset I)) =
        op (insertRed Q Λ _ (KLRAlgebra.ψ (Multiset.card (rest : Multiset I)))) := by
      simp [crossCoeff, hij]
    exact single_idemRightMul_eqToHom
      (appendSeq_appendSeq_listSeq i j rest rfl hb₁ hδ₁)
      (appendSeq_appendSeq_listSeq j i rest h₂ hb₂ hδ₂) _ _ hcc.symm

/-- **A 2-morphism `θ` of the word `t`, whiskered by the head strand `F_i`**: if `θ` acts on
`e(t) T^λ` as the right multiplication by `c₀`, then `θ ▷ F_i` acts on `e(t i) T^λ` as the right
multiplication by the image `c₁` of `c₀` under the black-strand map (Webster,
arXiv:1309.3796v3, §4.6, one red strand). -/
theorem upWord_whiskerRight_block (i : I) (t t₂ : List I)
    (h₁ : (t₂ : Multiset I) = t) (h : ((i :: t₂ : List I) : Multiset I) = (i :: t : List I))
    {c : X} (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: t)) = c)
    (hc₂ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (i :: t₂)) = c)
    (hc₁ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t₂) =
      KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t))
    (p : blockWeight RD Λ₀ ((i :: t : List I) : Multiset I) = c)
    (θ : vacHom (k := k) hQ RD Λ₀ (upWord t) rfl ⟶ vacHom (k := k) hQ RD Λ₀ (upWord t₂) hc₁)
    (H₂ : vacHom (k := k) hQ RD Λ₀ (upWord (i :: t₂)) hc₂ =
      vacHom (k := k) hQ RD Λ₀ (upWord t₂) hc₁ ≫ headOf RD Λ₀ hQ i t hc)
    (c₀ : (TensorProductAlgebra k Q Λ (t : Multiset I))ᵐᵒᵖ)
    (c₁ : (TensorProductAlgebra k Q Λ ((i :: t : List I) : Multiset I))ᵐᵒᵖ)
    (hθ : (blackBlockEval hP hwf hΛ₀ hsym _ ⟨(t : Multiset I), (wt_upWord RD Λ₀ t).symm⟩).map
        (((𝔽).map₂ θ).hom.app (blackRegularVacuum Q Λ RD Λ₀)) ≫
        (upWordBlockIsoCast hP hwf hΛ₀ hsym t₂ h₁ hc₁ (wt_upWord RD Λ₀ t).symm).hom =
      (upWordBlockIso hP hwf hΛ₀ hsym t rfl (wt_upWord RD Λ₀ t).symm).hom ≫
        (𝕊 _).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ _ (listSeq t))
          (redFirstIdem Q Λ _ (Seq.cast h₁ (listSeq t₂))) c₀
          (redFirstIdem_isIdempotentElem Q Λ _ _))))
    (hc₀₁ : idemRightMul (redFirstIdem Q Λ _ (appendSeq i (cons_coe_eq i t) (listSeq t)))
        (redFirstIdem Q Λ _ (appendSeq i (cons_coe_eq i t) (Seq.cast h₁ (listSeq t₂))))
        (appendBlackOpOfEq Q Λ i (cons_coe_eq i t) c₀) (redFirstIdem_isIdempotentElem Q Λ _ _) =
      idemRightMul (redFirstIdem Q Λ _ (appendSeq i (cons_coe_eq i t) (listSeq t)))
        (redFirstIdem Q Λ _ (appendSeq i (cons_coe_eq i t) (Seq.cast h₁ (listSeq t₂)))) c₁
        (redFirstIdem_isIdempotentElem Q Λ _ _)) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨_, p⟩).map (((𝔽).map₂
        (eqToHom (vacHom_cons_eq RD Λ₀ hQ i t hc) ≫ (θ ▷ headOf RD Λ₀ hQ i t hc) ≫
          eqToHom H₂.symm)).hom.app (blackRegularVacuum Q Λ RD Λ₀)) ≫
        (upWordBlockIsoCast hP hwf hΛ₀ hsym (i :: t₂) h hc₂ p).hom =
      (upWordBlockIso hP hwf hΛ₀ hsym (i :: t) hc p).hom ≫
        (𝕊 _).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ _ (listSeq (i :: t)))
          (redFirstIdem Q Λ _ (Seq.cast h (listSeq (i :: t₂)))) c₁
          (redFirstIdem_isIdempotentElem Q Λ _ _))) := by
  rw [upWordBlockIso_cons_eq hP hwf hΛ₀ hsym i t rfl (headOf RD Λ₀ hQ i t hc) rfl hc
      (vacHom_cons_eq RD Λ₀ hQ i t hc) (wt_upWord RD Λ₀ t).symm p,
    upWordBlockIsoCast_cons hP hwf hΛ₀ hsym i t₂ h₁ h (cons_coe_eq i t) hc₁
      (headOf RD Λ₀ hQ i t hc) rfl hc₂ H₂ (wt_upWord RD Λ₀ t).symm p]
  exact blackStepIso_whiskerRight_eqToIso_of hP hwf hΛ₀ hsym
    (vacHom (k := k) hQ RD Λ₀ (upWord t) rfl) (headOf RD Λ₀ hQ i t hc) i rfl
    (blackRegularVacuum Q Λ RD Λ₀) (wt_upWord RD Λ₀ t).symm p (cons_coe_eq i t) _ θ _ _
    (vacHom_cons_eq RD Λ₀ hQ i t hc) H₂ (listSeq t) (Seq.cast h₁ (listSeq t₂)) _ _
    (appendSeq_listSeq i t) (appendSeq_cast_listSeq i t₂ h₁ h (cons_coe_eq i t))
    (upWordBlockIso hP hwf hΛ₀ hsym t rfl (wt_upWord RD Λ₀ t).symm) _ c₀ c₁ hc₀₁ hθ

/-- **The crossing of the strands at depths `d` and `d + 1`** of `F_{t₀} ⋯ F_{tₙ}` acts on
`F_{t₀} ⋯ F_{tₙ} T^λ_∅ ≅ e(tₙ ⋯ t₀) T^λ` as the right multiplication by `crossCoeff`, that is
by `-ψ_j` (equal colours, KL III convention) or `ψ_j` (different colours), `j = n - 1 - d`
(Webster, arXiv:1309.3796v3, Theorem 4.31, §4.6 and proof of Proposition 7.22 (b), one red
strand). -/
theorem upWordCross_block : (t : List I) → (d j : ℕ) → (hj : j + d + 2 = t.length) → {c : X} →
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c) →
    (p : blockWeight RD Λ₀ (t : Multiset I) = c) →
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨(t : Multiset I), p⟩).map
        (((𝔽).map₂ (upWordCross RD Λ₀ hQ t d hc)).hom.app (blackRegularVacuum Q Λ RD Λ₀)) ≫
        (upWordBlockIsoCast hP hwf hΛ₀ hsym (swapDepth t d) (coe_swapDepth t d)
          ((wt_upWord_swapDepth RD Λ₀ t d).trans hc) p).hom =
      (upWordBlockIso hP hwf hΛ₀ hsym t hc p).hom ≫
        (𝕊 _).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ _ (listSeq t))
          (redFirstIdem Q Λ _ (Seq.cast (coe_swapDepth t d) (listSeq (swapDepth t d))))
          (crossCoeff Q Λ (t : Multiset I) t d j) (redFirstIdem_isIdempotentElem Q Λ _ _)))
  | i :: j' :: rest, 0, j, hj, _, hc, p => by
    obtain rfl : j = Multiset.card (rest : Multiset I) := by
      simp only [List.length_cons, Multiset.coe_card] at hj ⊢
      omega
    exact upWordCross_block_zero hP hwf hΛ₀ hsym i j' rest hc _ p _ _ _
  | i :: t, d + 1, j, hj, _, hc, p => by
    have hj' : j + d + 2 = t.length := by
      simp only [List.length_cons] at hj
      omega
    exact upWord_whiskerRight_block hP hwf hΛ₀ hsym i t (swapDepth t d) (coe_swapDepth t d)
      (coe_swapDepth (i :: t) (d + 1)) hc ((wt_upWord_swapDepth RD Λ₀ (i :: t) (d + 1)).trans hc)
      (wt_upWord_swapDepth RD Λ₀ t d) p (upWordCross RD Λ₀ hQ t d rfl)
      (vacHom_cons_eq_comp RD Λ₀ hQ i (swapDepth t d) (wt_upWord_swapDepth RD Λ₀ t d)
        (headOf RD Λ₀ hQ i t hc) rfl _) _ _
      (upWordCross_block t d j hj' rfl (wt_upWord RD Λ₀ t).symm)
      (idemRightMul_appendBlackOpOfEq_crossCoeff i t d j (by omega) _ _ _)
  | [], _, _, hj, _, _, _ => absurd hj (by simp)
  | [_], 0, _, hj, _, _, _ => absurd hj (by simp)

theorem length_swapDepth : (t : List I) → (d : ℕ) → (swapDepth t d).length = t.length
  | i :: j :: rest, 0 => rfl
  | i :: t, d + 1 => by
    change (i :: swapDepth t d).length = _
    rw [List.length_cons, length_swapDepth t d, List.length_cons]
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | [_], 0 => rfl

theorem getElem?_swapDepth : (t : List I) → (d k : ℕ) → d + 2 ≤ t.length →
    (swapDepth t d)[k]? = t[if k = d then d + 1 else if k = d + 1 then d else k]?
  | i :: j :: rest, 0, k, _ => by
    change (j :: i :: rest)[k]? = _
    rcases k with _ | _ | k <;> simp
  | i :: t, d + 1, k, hd => by
    change (i :: swapDepth t d)[k]? = _
    rcases k with _ | k
    · simp
    · rw [List.getElem?_cons_succ, getElem?_swapDepth t d k (by simp at hd; omega)]
      by_cases h₁ : k = d
      · subst h₁; simp
      · by_cases h₂ : k = d + 1
        · subst h₂; simp
        · simp [h₁, h₂]
  | [], _, _, hd => absurd hd (by simp)
  | [_], 0, _, hd => absurd hd (by simp)

theorem swapDepth_seqWord {ν : Multiset I} (s : Seq ν) (d j : ℕ)
    (hj : j + d + 2 = Multiset.card ν) :
    swapDepth (seqWord s) d = seqWord (TypeA.sadj (Multiset.card ν) j • s) := by
  have hlen : (seqWord s).length = Multiset.card ν := by simp [seqWord]
  apply List.ext_getElem?
  intro k
  rw [getElem?_swapDepth _ d k (by omega)]
  simp only [seqWord]
  by_cases hk : k < Multiset.card ν
  · have hσ : (if k = d then d + 1 else if k = d + 1 then d else k) < Multiset.card ν := by
      split_ifs <;> omega
    rw [List.getElem?_reverse (by simpa using hσ), List.getElem?_reverse (by simpa using hk)]
    simp only [List.length_ofFn, List.getElem?_ofFn]
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    congr 1
    show s.1 _ = (TypeA.sadj _ j • s).1 _
    rw [sadj_smul_apply]
    refine congrArg s.1 (Fin.ext ?_)
    rw [sadj_apply_val (by omega)]
    simp only
    split_ifs <;> omega
  · have h' : (if k = d then d + 1 else if k = d + 1 then d else k) = k := by
      split_ifs <;> omega
    rw [h', List.getElem?_eq_none (by simpa using hk), List.getElem?_eq_none (by simpa using hk)]

theorem upWordBlockIsoOfEq_eq_cast (t : List I) {ν : Multiset I} (h : (t : Multiset I) = ν)
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = blockWeight RD Λ₀ ν) :
    upWordBlockIsoOfEq hP hwf hΛ₀ hsym t h hc = upWordBlockIsoCast hP hwf hΛ₀ hsym t h hc rfl := by
  subst h
  rfl

/-- `upWordCross_block` at the block `ν`, for a word of content `ν`. -/
theorem upWordCross_blockOfEq (t : List I) {ν : Multiset I} (h : (t : Multiset I) = ν)
    (d j : ℕ) (hj : j + d + 2 = t.length)
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = blockWeight RD Λ₀ ν) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ : 𝔹) ⟨ν, rfl⟩).map
        (((𝔽).map₂ (upWordCross RD Λ₀ hQ t d hc)).hom.app (blackRegularVacuum Q Λ RD Λ₀)) ≫
        (upWordBlockIsoCast hP hwf hΛ₀ hsym (swapDepth t d) ((coe_swapDepth t d).trans h)
          ((wt_upWord_swapDepth RD Λ₀ t d).trans hc) rfl).hom =
      (upWordBlockIsoOfEq hP hwf hΛ₀ hsym t h hc).hom ≫
        (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν (Seq.cast h (listSeq t)))
          (redFirstIdem Q Λ ν (Seq.cast ((coe_swapDepth t d).trans h) (listSeq (swapDepth t d))))
          (crossCoeff Q Λ ν t d j) (redFirstIdem_isIdempotentElem Q Λ _ _))) := by
  subst h
  exact upWordCross_block hP hwf hΛ₀ hsym t d j hj hc rfl

variable (hQ RD Λ₀) in
theorem vacHom_congr_word {t₁ t₂ : List I} (e : t₁ = t₂) {c : X}
    (hc₁ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t₁) = c)
    (hc₂ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t₂) = c) :
    vacHom (k := k) hQ RD Λ₀ (upWord t₁) hc₁ = vacHom (k := k) hQ RD Λ₀ (upWord t₂) hc₂ := by
  subst e
  rfl

theorem cast_listSeq_congr {t₁ t₂ : List I} (e : t₁ = t₂) {ν : Multiset I}
    (h₁ : (t₁ : Multiset I) = ν) (h₂ : (t₂ : Multiset I) = ν) :
    Seq.cast h₁ (listSeq t₁) = Seq.cast h₂ (listSeq t₂) := by
  subst e
  rfl

/-- `upWordBlockIsoCast` is natural along an equality of words. -/
theorem upWordBlockIsoCast_congr {t₁ t₂ : List I} (e : t₁ = t₂) {ν : Multiset I}
    (h₁ : (t₁ : Multiset I) = ν) (h₂ : (t₂ : Multiset I) = ν) {c : X}
    (hc₁ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t₁) = c)
    (hc₂ : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t₂) = c) (p : blockWeight RD Λ₀ ν = c) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨ν, p⟩).map
        (((𝔽).map₂ (eqToHom (vacHom_congr_word RD Λ₀ hQ e hc₁ hc₂))).hom.app
          (blackRegularVacuum Q Λ RD Λ₀)) ≫
        (upWordBlockIsoCast hP hwf hΛ₀ hsym t₂ h₂ hc₂ p).hom =
      (upWordBlockIsoCast hP hwf hΛ₀ hsym t₁ h₁ hc₁ p).hom ≫
        (𝕊 ν).map (eqToHom (congrArg (fun s => ModuleCat.of (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ ν s))) (cast_listSeq_congr e h₁ h₂))) := by
  subst e
  rw [eqToHom_refl, PrelaxFunctor.map₂_id,
    show ((𝟙 ((𝔽).map (vacHom (k := k) hQ RD Λ₀ (upWord t₁) hc₁))) :
      (𝔽).map _ ⟶ (𝔽).map _).hom.app (blackRegularVacuum Q Λ RD Λ₀) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
/-- The crossings of `T^λ` move the idempotents `e(𝐬)` by the adjacent transposition. -/
theorem redFirstIdem_mul_insertRed_ψ {ν : Multiset I} (s : Seq ν) (j : ℕ) :
    redFirstIdem Q Λ ν s * op (insertRed Q Λ ν (KLRAlgebra.ψ j)) =
      op (insertRed Q Λ ν (KLRAlgebra.ψ j)) *
        redFirstIdem Q Λ ν (TypeA.sadj (Multiset.card ν) j • s) := by
  change op _ * op _ = op _ * op _
  rw [← op_mul, ← op_mul, ← map_mul, ← map_mul, KLRAlgebra.ψ_mul_e]

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
/-- Between projectives `e(𝐬) T` and `e(𝐬') T` with `𝐬' ≠ s_j 𝐬` the crossing `ψ_j` acts by
zero. -/
theorem idemRightMul_insertRed_ψ_of_ne {ν : Multiset I} {s s' : Seq ν} (j : ℕ)
    (h : TypeA.sadj (Multiset.card ν) j • s ≠ s') :
    idemRightMul (redFirstIdem Q Λ ν s) (redFirstIdem Q Λ ν s')
      (op (insertRed Q Λ ν (KLRAlgebra.ψ j))) (redFirstIdem_isIdempotentElem Q Λ ν s') = 0 := by
  ext ⟨z, hz⟩
  have hz' : z * redFirstIdem Q Λ ν s = z := hz
  change z * _ * redFirstIdem Q Λ ν s' = 0
  rw [← hz', mul_assoc z, redFirstIdem_mul_insertRed_ψ, mul_assoc, mul_assoc,
    redFirstIdem_mul_of_ne Q Λ ν h, mul_zero, mul_zero]

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
theorem idemRightMul_insertRed_ψ_of_le {ν : Multiset I} {s s' : Seq ν} {j : ℕ}
    (h : Multiset.card ν ≤ j + 1) :
    idemRightMul (redFirstIdem Q Λ ν s) (redFirstIdem Q Λ ν s')
      (op (insertRed Q Λ ν (KLRAlgebra.ψ j))) (redFirstIdem_isIdempotentElem Q Λ ν s') = 0 := by
  ext ⟨z, _⟩
  change z * op (insertRed Q Λ ν (KLRAlgebra.ψ j)) * redFirstIdem Q Λ ν s' = 0
  rw [KLRAlgebra.ψ_eq_zero j h, map_zero, MulOpposite.op_zero, mul_zero, zero_mul]

/-- The crossing at depths `d`, `d + 1` of the word of `𝐬`, as a 2-morphism
`F_𝐬 ⟶ F_{s_j 𝐬}` out of the vacuum region (`j + d + 2 = |ν|`). -/
def vacuumSeqCross {ν : Multiset I} (s : Seq ν) (d j : ℕ) (hj : j + d + 2 = Multiset.card ν) :
    vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s ⟶
      vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀)
        (TypeA.sadj (Multiset.card ν) j • s) :=
  upWordCross RD Λ₀ hQ (seqWord s) d (by rw [wt_upWord, coe_seqWord]) ≫
    eqToHom (vacHom_congr_word RD Λ₀ hQ (swapDepth_seqWord s d j hj) _ _)

/-- **The crossing `vacuumSeqCross`** acts on `F_𝐬 T^λ_∅ ≅ e(𝐬) T^λ_ν` as the right
multiplication by `crossCoeff`. -/
theorem vacuumSeqCross_block {ν : Multiset I} (s : Seq ν) (d j : ℕ)
    (hj : j + d + 2 = Multiset.card ν) :
    (blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map
        (((𝔽).map₂ (vacuumSeqCross (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s d j hj)).hom.app
          (blackRegularVacuum Q Λ RD Λ₀)) =
      (vacuumSeqBlockIso hP hwf hΛ₀ hsym s).hom ≫
        (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s)
          (redFirstIdem Q Λ ν (TypeA.sadj (Multiset.card ν) j • s))
          (crossCoeff Q Λ ν (seqWord s) d j) (redFirstIdem_isIdempotentElem Q Λ ν _))) ≫
        (vacuumSeqBlockIso hP hwf hΛ₀ hsym (TypeA.sadj (Multiset.card ν) j • s)).inv := by
  have hlen : (seqWord s).length = Multiset.card ν := by simp [seqWord]
  have hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord (seqWord s)) = blockWeight RD Λ₀ ν := by
    rw [wt_upWord, coe_seqWord]
  rw [← Category.assoc, Iso.eq_comp_inv]
  rw [vacuumSeqCross]
  rw [PrelaxFunctor.map₂_comp]
  rw [LinearCat.vcomp_hom_app, Functor.map_comp]
  rw [vacuumSeqBlockIso, vacuumSeqBlockIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [upWordBlockIsoOfEq_eq_cast hP hwf hΛ₀ hsym (seqWord (TypeA.sadj (Multiset.card ν) j • s))]
  have hK := upWordBlockIsoCast_congr hP hwf hΛ₀ hsym (swapDepth_seqWord s d j hj)
      ((coe_swapDepth (seqWord s) d).trans (coe_seqWord s))
      (coe_seqWord (TypeA.sadj (Multiset.card ν) j • s))
      ((wt_upWord_swapDepth RD Λ₀ (seqWord s) d).trans hc)
      (by rw [wt_upWord, coe_seqWord]) rfl
  rw [reassoc_of% hK]
  have hB := upWordCross_blockOfEq hP hwf hΛ₀ hsym (seqWord s) (coe_seqWord s) d j (by omega) hc
  rw [reassoc_of% hB]
  refine congrArg (fun g => _ ≫ g) ?_
  rw [← Functor.map_comp, ← Functor.map_comp, eqToHom_trans, Functor.map_comp]
  exact single_idemRightMul_eqToHom (Q := Q) (Λ := Λ) (listSeq_seqWord s)
    ((cast_listSeq_congr (swapDepth_seqWord s d j hj) _ _).trans (listSeq_seqWord _)) _ _ rfl

omit [Field k] in
theorem _root_.ModuleCat.ofHom_neg_linear {R : Type*} [Ring R] {M N : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    ModuleCat.ofHom (-f) = -ModuleCat.ofHom f := by
  ext
  rfl

theorem single_idemRightMul_neg {ν : Multiset I} (s₁ s₂ : Seq ν)
    (y : (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ) :
    (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁) (redFirstIdem Q Λ ν s₂)
        (-y) (redFirstIdem_isIdempotentElem Q Λ ν s₂))) =
      -(𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁)
        (redFirstIdem Q Λ ν s₂) y (redFirstIdem_isIdempotentElem Q Λ ν s₂))) := by
  rw [idemRightMul_neg_right, ModuleCat.ofHom_neg_linear, Functor.map_neg]

theorem single_idemRightMul_eq_zero {ν : Multiset I} (s₁ s₂ : Seq ν)
    (y : (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ)
    (h : idemRightMul (redFirstIdem Q Λ ν s₁) (redFirstIdem Q Λ ν s₂) y
      (redFirstIdem_isIdempotentElem Q Λ ν s₂) = 0) :
    (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁) (redFirstIdem Q Λ ν s₂)
        y (redFirstIdem_isIdempotentElem Q Λ ν s₂))) = 0 := by
  rw [h, ModuleCat.ofHom_zero, Functor.map_zero]

/-- **The crossings act on `F_𝐢 T^λ_∅ ≅ e(𝐢) T^λ_ν` as the crossings of `T^λ_ν`** (Webster,
arXiv:1309.3796v3, Theorem 4.31, §4.6 and proof of Proposition 7.22 (b), one red strand): the
crossing part of the hypothesis `hgen` of `SingleRed.blackRegularVacuumDerivedTensorIsoId`. For
`𝐢' = s_j 𝐢` the 2-morphism is the crossing of the strands `j`, `j + 1` (negated for equal
colours, KL III convention); otherwise `ψ_j` acts by zero and so does `η = 0`. -/
theorem vacuumSeqHom_cross {ν : Multiset I} (j : ℕ) (s₁ s₂ : Seq ν) :
    ∃ η : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ ⟶
        vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₂,
      (blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map
          (((𝔽).map₂ η).hom.app (blackRegularVacuum Q Λ RD Λ₀)) =
        (vacuumSeqBlockIso hP hwf hΛ₀ hsym s₁).hom ≫
          (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁)
            (redFirstIdem Q Λ ν s₂) (op (insertRed Q Λ ν (KLRAlgebra.ψ j)))
            (redFirstIdem_isIdempotentElem Q Λ ν s₂))) ≫
          (vacuumSeqBlockIso hP hwf hΛ₀ hsym s₂).inv := by
  by_cases hmain : j + 1 < Multiset.card ν ∧ TypeA.sadj (Multiset.card ν) j • s₁ = s₂
  · obtain ⟨hj, rfl⟩ := hmain
    have hjd : j + (Multiset.card ν - 2 - j) + 2 = Multiset.card ν := by omega
    have hB := vacuumSeqCross_block hP hwf hΛ₀ hsym (hQ := hQ) s₁ _ j hjd
    by_cases hsame : (seqWord s₁)[Multiset.card ν - 2 - j]? =
        (seqWord s₁)[Multiset.card ν - 2 - j + 1]?
    · refine ⟨-vacuumSeqCross (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ _ j hjd, ?_⟩
      have hneg := (blackPresCL_map₂Linear hP hwf hΛ₀ hsym).smul (-1 : k)
        (vacuumSeqCross (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ _ j hjd)
        (blackRegularVacuum Q Λ RD Λ₀)
      rw [neg_one_smul, neg_one_smul] at hneg
      have hBneg : ∀ {A B : ((𝔽).obj (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ : 𝔹)).carrier} (f : A ⟶ B),
          (blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map (-f) =
            -(blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map f := fun _ => rfl
      rw [hneg]
      rw [hBneg]
      rw [hB, crossCoeff_of_eq j hsame, single_idemRightMul_neg]
      simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
    · refine ⟨vacuumSeqCross (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ _ j hjd, ?_⟩
      rw [hB, crossCoeff_of_ne j hsame]
  · refine ⟨0, ?_⟩
    have h0 : ((𝔽).map₂
        (0 : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ ⟶
          vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₂)).hom.app
          (blackRegularVacuum Q Λ RD Λ₀) = 0 := by
      have := (blackPresCL_map₂Linear hP hwf hΛ₀ hsym).smul (0 : k)
        (0 : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ ⟶
          vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₂)
        (blackRegularVacuum Q Λ RD Λ₀)
      rwa [zero_smul, zero_smul] at this
    have hz : idemRightMul (redFirstIdem Q Λ ν s₁) (redFirstIdem Q Λ ν s₂)
        (op (insertRed Q Λ ν (KLRAlgebra.ψ j))) (redFirstIdem_isIdempotentElem Q Λ ν s₂) = 0 := by
      by_cases hj : j + 1 < Multiset.card ν
      · have hne : TypeA.sadj (Multiset.card ν) j • s₁ ≠ s₂ := fun h => hmain ⟨hj, h⟩
        have := idemRightMul_insertRed_ψ_of_ne (Q := Q) (Λ := Λ) j hne
        exact this
      · exact idemRightMul_insertRed_ψ_of_le (Q := Q) (Λ := Λ) (s := s₁) (s' := s₂) (by omega)
    rw [h0]
    conv_rhs => rw [single_idemRightMul_eq_zero s₁ s₂ _ hz]
    simp only [Limits.zero_comp, Limits.comp_zero]
    rfl

/-- **The dots and crossings act on `F_𝐢 T^λ_∅ ≅ e(𝐢) T^λ_ν` as the generators of `T^λ_ν`**
(Webster, arXiv:1309.3796v3, proof of Proposition 7.22 (b), one red strand): the hypothesis
`hgen` of `SingleRed.blackRegularVacuumDerivedTensorIsoId`. -/
theorem vacuumSeqHom_generators {ν : Multiset I} :
    ∀ y ∈ redFirstKLRGenerators Q Λ ν, ∀ a b : Seq ν,
      ∃ η : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) a ⟶
        vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) b,
        (blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map
            (((𝔽).map₂ η).hom.app (blackRegularVacuum Q Λ RD Λ₀)) =
          (vacuumSeqBlockIso hP hwf hΛ₀ hsym a).hom ≫
            (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν a)
              (redFirstIdem Q Λ ν b) y (redFirstIdem_isIdempotentElem Q Λ ν b))) ≫
            (vacuumSeqBlockIso hP hwf hΛ₀ hsym b).inv := by
  rintro y (⟨x, rfl⟩ | ⟨j, rfl⟩) a b
  · exact vacuumSeqHom_dot hP hwf hΛ₀ hsym x a b
  · exact vacuumSeqHom_cross hP hwf hΛ₀ hsym j a b

section Assembly

open Pseudofunctor.StrongTrans
open DG.DegreeZero
open scoped DG.DegreeZero

attribute [local instance] tensorFunctorSignCommShift homotopyTensorFunctorSignCommShift

variable {ν : Multiset I} [DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ]
  {Xb : Type} [AddCommGroup Xb] [DG.DGAddCommGroup Xb] [Module (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ Xb]
  [Module (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖᵐᵒᵖ Xb]
  [DG.DGBimodule (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ Xb]

/-- **Webster, arXiv:1309.3796v3, proof of Proposition 7.22 (b), one red strand, with the
vacuum `T^λ_∅`**: `SingleRed.blackRegularVacuumDerivedTensorIsoId` with its hypothesis `hgen`
discharged by `SingleRed.vacuumSeqHom_generators` (the dots and crossings act on `F_𝐢 T^λ_∅` as
the generators of `T^λ_ν`). The remaining inputs are `cS` (the S-move is a derived tensor
product) and `σ, eσ, hσ` (it is the block `ν` component of a strongly equivariant endofunctor
fixing `T^λ_∅`). The route hypothesis `hΛ₀` is that of `blackRouqFamily`. -/
def blackRegularVacuumDerivedTensorIsoIdOfEquivariant
    (S' : DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ) ⥤
      DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ)) [S'.Additive]
    (cS : dgDerivedTensor.{0} _ _ Xb ⋙ derivedComparison (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ ≅
      derivedComparison (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ ⋙ S')
    (σ : Stendhal.blackPresCL hP hwf hΛ₀ hsym ⟶ Stendhal.blackPresCL hP hwf hΛ₀ hsym)
    (eσ : (σ.app (vacRegion hQ RD Λ₀)).obj.obj (blackRegularVacuum Q Λ RD Λ₀) ≅
      blackRegularVacuum Q Λ RD Λ₀)
    (hσ : (σ.app (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ : 𝔹)).obj ⋙
        blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩ ≅
      blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩ ⋙ S') :
    S' ≅ 𝟭 _ :=
  blackRegularVacuumDerivedTensorIsoId hP hwf hΛ₀ hsym S' cS σ eσ hσ
    (vacuumSeqHom_generators hP hwf hΛ₀ hsym)

end Assembly

end Categorification.Stendhal.SingleRed
