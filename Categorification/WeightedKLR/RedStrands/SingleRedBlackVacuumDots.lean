/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedBlackVacuumWords
import Categorification.WeightedKLR.RedStrands.SingleRedBlackStepDots

set_option backward.isDefEq.respectTransparency false

/-!
# The dots act on `F_𝐢 T^λ_∅` by the dots of `T^λ`, one red strand

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22 (b), one red strand: under `F_{t₀} ⋯ F_{tₙ} T^λ_∅ ≅ e(tₙ ⋯ t₀) T^λ`
(`SingleRed.upWordBlockIso`) the dot on the strand at position `a` acts as the left
multiplication by `x_a` (a right multiplication in `(T^λ)ᵐᵒᵖ`).

* `SingleRed.upWordDot`: the dot 2-morphism on the strand at position `a` of `upWord t`;
* **`SingleRed.upWordDot_block`**: its action through `upWordBlockIso`;
* **`SingleRed.mem_hitSubring_dot`**: hence the dots of `T^λ_ν` are hit, which is the dot part
  of the hypothesis `hgen` of `SingleRed.blackRegularVacuumDerivedTensorIsoId`.

The hypotheses are those of `blackPresCL`, including the route hypothesis `hΛ₀` of
`blackRouqFamily`.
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

variable (hQ RD Λ₀) in
/-- **The dot on the strand at position `a`** of `F_{t₀} ⋯ F_{tₙ}` out of the vacuum region,
counting from the left in the order `tₙ ⋯ t₀` in which the strands are added. -/
def upWordDot : (t : List I) → {c : X} →
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c) →
    Fin (Multiset.card (t : Multiset I)) →
    (vacHom (k := k) hQ RD Λ₀ (upWord t) hc ⟶ vacHom (k := k) hQ RD Λ₀ (upWord t) hc)
  | [], _, _, a => absurd a.2 (by simp)
  | i :: t, c, hc, a => by
    let x := vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc
    let c₁ : Col I X := ⟨up i, KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t)⟩
    have hw : (LinearCat.revHom x).obj.word = c₁ :: wd RD (vacWt RD Λ₀) (upWord t) := rfl
    let tl : vacRegion hQ RD Λ₀ ⟶
        (⟨⟨(KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) : X)⟩⟩ : 𝔹) :=
      (CL.presCL RD k (univScalars hQ RD)).tailHom (LinearCat.revHom x) c₁ _ hw
    let hd : (⟨⟨(KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) : X)⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩ :=
      (CL.presCL RD k (univScalars hQ RD)).headHom (LinearCat.revHom x) c₁ _ hw
    have hxy : x = tl ≫ hd :=
      ((CL.presCL RD k (univScalars hQ RD)).headHom_comp_tailHom (LinearCat.revHom x) c₁ _ hw).symm
    exact if ha : (a : ℕ) = t.length then
        eqToHom hxy ≫ (tl ◁ upDotOfWord hQ hd i _ rfl) ≫ eqToHom hxy.symm
      else
        eqToHom hxy ≫ ((upWordDot t rfl ⟨a, by
          have h1 := a.2
          simp only [Multiset.coe_card, List.length_cons] at h1 ⊢
          omega⟩ : tl ⟶ tl) ▷ hd) ≫ eqToHom hxy.symm

/-- **The dot on the strand at position `a` acts on `F_{t₀} ⋯ F_{tₙ} T^λ_∅ ≅ e(tₙ ⋯ t₀) T^λ`
as the left multiplication by `x_a`** (Webster, arXiv:1309.3796v3, Theorem 4.31, §4.6 and
proof of Proposition 7.22 (b), one red strand). -/
theorem upWordDot_block : (t : List I) → {c : X} →
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = c) →
    (p : blockWeight RD Λ₀ (t : Multiset I) = c) → (a : Fin (Multiset.card (t : Multiset I))) →
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨(t : Multiset I), p⟩).map
        (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂ (upWordDot RD Λ₀ hQ t hc a)).hom.app
          (blackRegularVacuum Q Λ RD Λ₀)) ≫ (upWordBlockIso hP hwf hΛ₀ hsym t hc p).hom =
      (upWordBlockIso hP hwf hΛ₀ hsym t hc p).hom ≫
        (𝕊 (t : Multiset I)).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ (t : Multiset I) (listSeq t))
          (redFirstIdem Q Λ (t : Multiset I) (listSeq t))
          (op (insertRed Q Λ (t : Multiset I) (KLRAlgebra.x a)))
          (redFirstIdem_isIdempotentElem Q Λ _ _)))
  | [], _, _, _, a => absurd a.2 (by simp)
  | i :: t, c, hc, p, a => by
    let x := vacHom (k := k) hQ RD Λ₀ (upWord (i :: t)) hc
    let c₁ : Col I X := ⟨up i, KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t)⟩
    have hw : (LinearCat.revHom x).obj.word = c₁ :: wd RD (vacWt RD Λ₀) (upWord t) := rfl
    let tl : vacRegion hQ RD Λ₀ ⟶
        (⟨⟨(KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) : X)⟩⟩ : 𝔹) :=
      (CL.presCL RD k (univScalars hQ RD)).tailHom (LinearCat.revHom x) c₁ _ hw
    let hd : (⟨⟨(KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) : X)⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩ :=
      (CL.presCL RD k (univScalars hQ RD)).headHom (LinearCat.revHom x) c₁ _ hw
    have hxy : x = tl ≫ hd :=
      ((CL.presCL RD k (univScalars hQ RD)).headHom_comp_tailHom (LinearCat.revHom x) c₁ _ hw).symm
    have hβ : ({i} : Multiset I) + (t : Multiset I) = ((i :: t : List I) : Multiset I) :=
      cons_coe_eq i t
    have hiso : upWordBlockIso hP hwf hΛ₀ hsym (i :: t) hc p =
        blackStepIso hP hwf hΛ₀ hsym tl hd i rfl (blackRegularVacuum Q Λ RD Λ₀)
          (wt_upWord RD Λ₀ t).symm p hβ x hxy (listSeq t)
          (upWordBlockIso hP hwf hΛ₀ hsym t rfl (wt_upWord RD Λ₀ t).symm) ≪≫
        (𝕊 _).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
          (TensorProductAlgebra k Q Λ ((i :: t : List I) : Multiset I))ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ _ s))) (appendSeq_listSeq i t))) := by
      rw [upWordBlockIso, blackStepIso, Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc,
        Iso.trans_assoc]
    rw [hiso]
    by_cases ha : (a : ℕ) = t.length
    · have hdot : upWordDot RD Λ₀ hQ (i :: t) hc a =
          eqToHom hxy ≫ (tl ◁ upDotOfWord hQ hd i _ rfl) ≫ eqToHom hxy.symm := by
        simp only [upWordDot, ha, dite_true]
        rfl
      rw [hdot]
      exact blackStepIso_dot_eqToIso hP hwf hΛ₀ hsym tl hd i rfl (blackRegularVacuum Q Λ RD Λ₀)
        (wt_upWord RD Λ₀ t).symm p hβ x hxy (listSeq t) (listSeq (i :: t))
        (appendSeq_listSeq i t)
        (upWordBlockIso hP hwf hΛ₀ hsym t rfl (wt_upWord RD Λ₀ t).symm) a
        (by simpa using ha)
    · have hlt : (a : ℕ) < Multiset.card (t : Multiset I) := by
        have h1 := a.2
        simp only [Multiset.coe_card, List.length_cons] at h1 ⊢
        omega
      have hdot : upWordDot RD Λ₀ hQ (i :: t) hc a =
          eqToHom hxy ≫ ((upWordDot RD Λ₀ hQ t rfl ⟨a, hlt⟩ : tl ⟶ tl) ▷ hd) ≫
            eqToHom hxy.symm := by
        simp only [upWordDot, ha, dite_false]
        rfl
      rw [hdot]
      exact blackStepIso_whiskerRight_eqToIso hP hwf hΛ₀ hsym tl hd i rfl
        (blackRegularVacuum Q Λ RD Λ₀) (wt_upWord RD Λ₀ t).symm p hβ tl _ x x hxy hxy
        (listSeq t) (listSeq t) (listSeq (i :: t)) (listSeq (i :: t)) (appendSeq_listSeq i t)
        (appendSeq_listSeq i t) (upWordBlockIso hP hwf hΛ₀ hsym t rfl (wt_upWord RD Λ₀ t).symm)
        (upWordBlockIso hP hwf hΛ₀ hsym t rfl (wt_upWord RD Λ₀ t).symm) ⟨a, hlt⟩ a rfl
        (upWordDot_block t rfl (wt_upWord RD Λ₀ t).symm ⟨a, hlt⟩)

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
/-- The dots of `T^λ` commute with the idempotents `e(𝐬)`. -/
theorem redFirstIdem_mul_insertRed_x {ν : Multiset I} (s : Seq ν) (a : Fin (Multiset.card ν)) :
    redFirstIdem Q Λ ν s * op (insertRed Q Λ ν (KLRAlgebra.x a)) =
      op (insertRed Q Λ ν (KLRAlgebra.x a)) * redFirstIdem Q Λ ν s := by
  change op _ * op _ = op _ * op _
  rw [← op_mul, ← op_mul, ← map_mul, ← map_mul, KLRAlgebra.x_mul_e]

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
/-- Between different projectives `e(𝐬) T` and `e(𝐬') T` the dots act by zero. -/
theorem idemRightMul_insertRed_x_of_ne {ν : Multiset I} {s s' : Seq ν} (h : s ≠ s')
    (a : Fin (Multiset.card ν)) :
    idemRightMul (redFirstIdem Q Λ ν s) (redFirstIdem Q Λ ν s')
      (op (insertRed Q Λ ν (KLRAlgebra.x a))) (redFirstIdem_isIdempotentElem Q Λ ν s') = 0 := by
  ext ⟨z, hz⟩
  have hz' : z * redFirstIdem Q Λ ν s = z := hz
  change z * _ * redFirstIdem Q Λ ν s' = 0
  rw [← hz', mul_assoc z, redFirstIdem_mul_insertRed_x, mul_assoc, mul_assoc,
    redFirstIdem_mul_of_ne Q Λ ν h, mul_zero, mul_zero]

/-- `upWordDot_block` at the block `ν`, for a word of content `ν`. -/
theorem upWordDot_blockOfEq (t : List I) {ν : Multiset I} (h : (t : Multiset I) = ν)
    (hc : KL3.Diagram.wt RD (vacWt RD Λ₀) (upWord t) = blockWeight RD Λ₀ ν)
    (a : Fin (Multiset.card ν)) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ : 𝔹) ⟨ν, rfl⟩).map
        (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂
          (upWordDot RD Λ₀ hQ t hc (Fin.cast (congrArg Multiset.card h.symm) a))).hom.app
          (blackRegularVacuum Q Λ RD Λ₀)) ≫ (upWordBlockIsoOfEq hP hwf hΛ₀ hsym t h hc).hom =
      (upWordBlockIsoOfEq hP hwf hΛ₀ hsym t h hc).hom ≫
        (𝕊 ν).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ ν (Seq.cast h (listSeq t)))
          (redFirstIdem Q Λ ν (Seq.cast h (listSeq t)))
          (op (insertRed Q Λ ν (KLRAlgebra.x a))) (redFirstIdem_isIdempotentElem Q Λ _ _))) := by
  subst h
  exact upWordDot_block hP hwf hΛ₀ hsym t hc rfl a

/-- **The dots act on `F_𝐢 T^λ_∅ ≅ e(𝐢) T^λ_ν` as the dots of `T^λ_ν`** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22 (b), one red strand): the dot part of the
hypothesis `hgen` of `SingleRed.blackRegularVacuumDerivedTensorIsoId`. -/
theorem vacuumSeqHom_dot {ν : Multiset I} (a : Fin (Multiset.card ν)) (s₁ s₂ : Seq ν) :
    ∃ η : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ ⟶
        vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₂,
      (blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map
          (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂ η).hom.app
            (blackRegularVacuum Q Λ RD Λ₀)) =
        (vacuumSeqBlockIso hP hwf hΛ₀ hsym s₁).hom ≫
          (𝕊 ν).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁)
            (redFirstIdem Q Λ ν s₂) (op (insertRed Q Λ ν (KLRAlgebra.x a)))
            (redFirstIdem_isIdempotentElem Q Λ ν s₂))) ≫
          (vacuumSeqBlockIso hP hwf hΛ₀ hsym s₂).inv := by
  by_cases h : s₁ = s₂
  · subst h
    refine ⟨upWordDot RD Λ₀ hQ (seqWord s₁) _
      (Fin.cast (congrArg Multiset.card (coe_seqWord s₁).symm) a), ?_⟩
    rw [← Category.assoc, Iso.eq_comp_inv, vacuumSeqBlockIso, Iso.trans_hom, Functor.mapIso_hom,
      eqToIso.hom, reassoc_of% (upWordDot_blockOfEq hP hwf hΛ₀ hsym (seqWord s₁)
        (coe_seqWord s₁) _ a), Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      idemRightMul_eqToHom (listSeq_seqWord s₁) (listSeq_seqWord s₁)]
  · refine ⟨0, ?_⟩
    have h0 : ((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂
        (0 : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ ⟶
          vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₂)).hom.app
          (blackRegularVacuum Q Λ RD Λ₀) = 0 := by
      have := (blackPresCL_map₂Linear hP hwf hΛ₀ hsym).smul (0 : k)
        (0 : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₁ ⟶
          vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) s₂)
        (blackRegularVacuum Q Λ RD Λ₀)
      rwa [zero_smul, zero_smul] at this
    rw [h0, idemRightMul_insertRed_x_of_ne h]
    simp only [ModuleCat.ofHom_zero, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rfl

end Categorification.Stendhal.SingleRed
