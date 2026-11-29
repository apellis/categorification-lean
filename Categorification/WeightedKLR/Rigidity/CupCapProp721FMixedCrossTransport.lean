/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.DoubleDownBlackMixedCrossQ
import Categorification.WeightedKLR.RedStrands.DoubleCLNewStrandQ
import Categorification.WeightedKLR.RedStrands.BlackMixedCrossCast
import Categorification.WeightedKLR.RedStrands.BlackModuleCrossTransport
import Categorification.WeightedKLR.Rigidity.CupCapProp721FMixedCrossCyclic
import Categorification.WeightedKLR.Rigidity.CupCapProp721TraceCyclicMatTwoMixed

/-!
# The mixed crossing of `T^λ` is the rectangular matrix of the black-action mixed crossing

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6
(Theorems 4.30, 4.31) and §5.1, as used in §7.3, proof of Proposition 7.21, for the crossing of
two strands of different colours `a`, `b`. Under the repaired Lemma 4.29 on opposite rings
(`clOpEquivQ`), minus the crossing `mixedCrossElem` of the two appended strands of `T^λ` (cast to
a content `δ` equal to `a + (b + ν)`), that is, the element by which `resCrossOfEq a b` acts, is
the rectangular matrix (`KLR.Diagram.MatEnd.natEmbMixed`) of the black-action crossing
`mixedCrossNatQ a b : F_b ⋙ F_a ⟶ F_a ⋙ F_b` of Cautis–Lauda's `U_Q(g)` (arXiv:1111.1431v3,
Definition 1.1, `r = 1`; `clOpEquivQ_neg_mixedCrossElem`). The rescaling of black
crossings in `clOpEquivQ` has all scalars `1`, so no scalar enters. This is the analogue for
different colours of `clOpEquivQ_neg_appendedCross`.

## Main results

* `KLR.Diagram.MatEnd.single_one_mul_mul_single_one₂`,
  `KLR.Diagram.MatEnd.natEmbMixed_unop`: matrix computations.
* `DoubleDiagram.natEntry_mixedCrossNatQ`: the entries of the black-action mixed crossing on
  all-down boundaries are the crossings of the last two strands.
* `DoubleDiagram.natEmbMixed_mixedCrossNatQ_unop`: its rectangular matrix is `ψ_n` cut by the
  images of the unit under `F_a ⋙ F_b` and `F_b ⋙ F_a`.
* `clOpEquivQ_appendBlackAt`, `clOpEquivQ_psi`.
* `clOpEquivQ_neg_mixedCrossElem`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.KLR.Diagram.MatEnd

open CategoryTheory MulOpposite

section Generic

universe v w

variable {C : Type*} [Category.{v} C] [Preadditive C] {D : Type*} [Category.{v} D]
  [Preadditive D] {ι κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : ι → C} {Y : κ → D}

/-- Cutting a matrix by two matrix units of identities picks one entry. -/
theorem single_one_mul_mul_single_one₂ (i j : κ) (Ψ : MatEnd Y) :
    single j j (𝟙 (Y j)) * Ψ * single i i (𝟙 (Y i)) = single i j (Ψ i j) := by
  ext a b
  rw [mul_apply, Finset.sum_eq_single i]
  · by_cases ha : a = i
    · subst ha
      rw [single_apply_self, Category.id_comp, mul_apply, Finset.sum_eq_single j]
      · by_cases hb : b = j
        · subst hb
          rw [single_apply_self, single_apply_self, Category.comp_id]
        · rw [single_apply_of_ne _ (fun h => hb h.2), single_apply_of_ne _ (fun h => hb h.2),
            Limits.comp_zero]
      · intro d _ hd
        rw [single_apply_of_ne _ (fun h => hd h.1), Limits.comp_zero]
      · simp
    · rw [single_apply_of_ne _ (fun h => ha h.1), single_apply_of_ne _ (fun h => ha h.1),
        Limits.zero_comp]
  · intro c _ hc
    rw [single_apply_of_ne _ (fun h => hc h.2), Limits.zero_comp]
  · simp

variable (G G' : C ⥤ D) [G.Additive] [G'.Additive] {e e' : ι → κ}
  (he : Function.Injective e) (h : ∀ i, G.obj (X i) = Y (e i))
  (he' : Function.Injective e') (h' : ∀ i, G'.obj (X i) = Y (e' i))

/-- **The rectangular matrix of `θ : G ⟶ G'`** has the entry `θ_{X i}` at `(e i, e' i)`. -/
theorem natEmbMixed_unop (θ : G ⟶ G') :
    (natEmbMixed G G' he h he' h' θ).1.unop =
      ∑ i, single (e i) (e' i) (eqToHom (h i).symm ≫ θ.app (X i) ≫ eqToHom (h' i)) := by
  change rectCorner G' h' _ = _
  rw [rectCorner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (e i)]
  · rw [cornerEquiv_apply, InductionAlong.unitGen, mapEmbOp_apply, unop_one,
      mapEmb_apply_emb G he h, one_apply_self, conjF_id, Category.id_comp, Category.assoc]
  · intro c _ hc
    rw [cornerEquiv_apply, InductionAlong.unitGen, mapEmbOp_apply, unop_one]
    by_cases hc' : ∃ j, e j = c
    · obtain ⟨j, rfl⟩ := hc'
      rw [mapEmb_apply_emb G he h, one_apply_of_ne (fun hji => hc (congrArg e hji)), conjF_zero,
        Limits.zero_comp, Limits.zero_comp, Limits.zero_comp, single_zero]
    · push Not at hc'
      rw [mapEmb_apply_of_left G h hc', Limits.zero_comp, Limits.zero_comp, Limits.zero_comp,
        single_zero]
  · simp

end Generic

end Categorification.KLR.Diagram.MatEnd

namespace Categorification.Stendhal

open CategoryTheory QuantumGroup QuantumGroup.UDot StringDiagrams KLR KLR.KLRAlgebra MulOpposite

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Neg

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin ℓ → I →₀ ℕ) (ν : Multiset I) (i j : I)

/-- Webster's signed terminal crossing of the two appended black strands is `-ψ_n`. -/
theorem mixedBlackCrossing_eq_neg :
    mixedBlackCrossing (Q := Q) Λ ν i j =
      -affineTensorProjection (Q := Q) Λ (({i} : Multiset I) + (({j} : Multiset I) + ν))
        (ψ (Multiset.card (stendhalWeight ℓ ν))) := by
  unfold mixedBlackCrossing
  change affineTensorProjection Λ _ (castKLR _ _ (-ψ _)) = _
  rw [map_neg, castKLR_ψ, map_neg]

end Neg

-- `OrdSeq` carries a second `Fintype` instance; the matrix rings use `Subtype.fintype`.
attribute [-instance] Categorification.Stendhal.instFintypeOrdSeq

namespace DoubleDiagram

open KL3.Diagram

universe u v

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I} {X Y : Type v}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}} {k : Type*} [CommRing k]
  {sc : KL3.Diagram.CL.CLScalars C k}
  (P : Presentation (signature RD (fun r => (Λ r).val)) k)
  (hP : ∀ r : (CLQ.pres RD k sc).Rel,
    P.lin (blackMirrorLinear RD (fun r => (Λ r).val) ((CLQ.pres RD k sc).rel r)) = 0)
  (a b : I) (ν : Multiset I) {δ : Multiset I}
  (hca : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
  (hcb : ({b} : Multiset I) + (({a} : Multiset I) + ν) = δ)
  (hwa : wt RD (downRightWeight RD Λ (({b} : Multiset I) + ν)) [(false, a)] =
    downRightWeight RD Λ δ)
  (hwb : wt RD (downRightWeight RD Λ (({a} : Multiset I) + ν)) [(false, b)] =
    downRightWeight RD Λ δ)

open scoped Classical in
/-- **The entries of the black-action mixed crossing on all-down boundaries**: the component of
`mixedCrossNatQ a b : F_b ⋙ F_a ⟶ F_a ⋙ F_b` at the all-down boundary of `s` is the crossing of
the last two strands, from `s` with `b`, then `a` appended to `s` with `a`, then `b` appended. -/
theorem natEntry_mixedCrossNatQ (s : {s : KLR.Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    eqToHom (KLR.Diagram.MatEnd.compEq _ _ (blackAct_downObj P b)
        (blackAct_downObj_cast P a hca hwa) s).symm ≫
      (mixedCrossNatQ P hP a b (wt_downRightWeight b ν) hwa (wt_downRightWeight a ν) hwb).app
        (downObj P s) ≫
      eqToHom (KLR.Diagram.MatEnd.compEq _ _ (blackAct_downObj P a)
        (blackAct_downObj_cast P b hcb hwb) s) =
      downCross P (((downIdxCast hca ∘ appendDown a) ∘ appendDown b) s)
        (((downIdxCast hcb ∘ appendDown b) ∘ appendDown a) s)
        (Multiset.card (stendhalWeight ℓ ν)) := by
  refine Eq.trans ?_ (blackMapQ_downCross_app P hP a b ν hca hcb
    (wt_two_letters a b (wt_downRightWeight b ν) hwa)
    (wt_two_letters b a (wt_downRightWeight a ν) hwb) s)
  simp only [mixedCrossNatQ, NatTrans.comp_app, eqToHom_app, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

open scoped Classical in
/-- **The rectangular matrix of the black-action mixed crossing** on all-down boundaries is the
crossing `ψ_n` of the two appended strands, cut on the right by the image of the unit under
`F_b ⋙ F_a` and on the left by its image under `F_a ⋙ F_b`. -/
theorem natEmbMixed_mixedCrossNatQ_unop :
    (KLR.Diagram.MatEnd.natEmbMixed
        (blackAct P [(false, b)] (wt_downRightWeight b ν) ⋙ blackAct P [(false, a)] hwa)
        (blackAct P [(false, a)] (wt_downRightWeight a ν) ⋙ blackAct P [(false, b)] hwb)
        (((downIdxCast_injective hca).comp (appendDown_injective a)).comp
          (appendDown_injective b))
        (KLR.Diagram.MatEnd.compEq _ _ (blackAct_downObj P b)
          (blackAct_downObj_cast P a hca hwa))
        (((downIdxCast_injective hcb).comp (appendDown_injective b)).comp
          (appendDown_injective a))
        (KLR.Diagram.MatEnd.compEq _ _ (blackAct_downObj P a)
          (blackAct_downObj_cast P b hcb hwb))
        (mixedCrossNatQ P hP a b (wt_downRightWeight b ν) hwa (wt_downRightWeight a ν)
          hwb)).1.unop =
      KLR.Diagram.MatEnd.mapEmb
          (blackAct P [(false, a)] (wt_downRightWeight a ν) ⋙ blackAct P [(false, b)] hwb)
          (KLR.Diagram.MatEnd.compEq _ _ (blackAct_downObj P a)
            (blackAct_downObj_cast P b hcb hwb)) 1 *
        (downΨ P (Multiset.card (stendhalWeight ℓ ν)) *
          KLR.Diagram.MatEnd.mapEmb
            (blackAct P [(false, b)] (wt_downRightWeight b ν) ⋙ blackAct P [(false, a)] hwa)
            (KLR.Diagram.MatEnd.compEq _ _ (blackAct_downObj P b)
              (blackAct_downObj_cast P a hca hwa)) 1) := by
  rw [KLR.Diagram.MatEnd.natEmbMixed_unop, KLR.Diagram.MatEnd.mapEmb_one,
    KLR.Diagram.MatEnd.mapEmb_one, ← mul_assoc, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, KLR.Diagram.MatEnd.single_one_mul_mul_single_one₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine ((Finset.sum_eq_single s (fun t _ hts => ?_) (by simp)).trans ?_).symm
  · exact (congrArg (KLR.Diagram.MatEnd.single _ _) ((downΨ_apply P _ _ _ _).trans
      (downCross_appendDown₂_of_ne P a b ν hca hcb hts))).trans
      (KLR.Diagram.MatEnd.single_zero _ _)
  · exact congrArg (KLR.Diagram.MatEnd.single _ _) ((downΨ_apply P _ _ _ _).trans
      (natEntry_mixedCrossNatQ P hP a b ν hca hcb hwa hwb s).symm)

end DoubleDiagram

section CL

open CategoryTheory.Idempotents TwoRep CyclotomicAction DoubleDiagram KL3.Diagram InductionAlong

open scoped Classical


variable {I : Type} {ℓ : ℕ} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {hQ : IsRouquierQ C Q}

variable {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{0, 0, 0} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)

local notation "RDc" => coordinateDatum Λ C
local notation "KL" => blackScalarsQ Λ C hQ
local notation "PD" => clDownwardBlockQ Λ C hQ P
local notation "hPD" => clDownwardBlockQ_reflectedBlack P
local notation "PS" => signedCapPresentationOf (RDc) (redWeight (cyclotomicCoverWeightDatum Λ C))
  (CLQ.pres (RDc) k (KL)) P (clDownwardQ (KL)) Λ fun i j => (CL.CLScalars.t (KL) i j : k)
local notation "DW" μ:max => downRightWeight (RDc) (coordinateRedWeights Λ C) μ

theorem scaleE_stendhalScale_one {μ : Multiset (I ⊕ Fin ℓ)} {R : I ⊕ Fin ℓ → I ⊕ Fin ℓ →
    MvPolynomial (Fin 2) k} (n : ℕ) :
    (scaleE R (stendhalScale (fun _ _ => (1 : kˣ))) n : KLRAlgebra k R μ) = 1 := by
  have h1 : ∀ a b : I ⊕ Fin ℓ, stendhalScale (ℓ := ℓ) (fun _ _ => (1 : kˣ)) a b = 1 := by
    intro a b; cases a <;> cases b <;> rfl
  rw [scaleE, ← KLRAlgebra.sum_e]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold crossScale
  split_ifs
  · rw [h1, Units.val_one, one_smul]
  · rw [one_smul]

/-- **A crossing of `T^λ` is the all-down crossing matrix** under the repaired Lemma 4.29: the
rescaling of black crossings in `clOpEquivQ` has all scalars `1`. -/
theorem clOpEquivQ_psi (δ : Multiset I) (n : ℕ) :
    clOpEquivQ hP hwf δ (op (affineTensorProjection (Q := Q) Λ δ (ψ n))) =
      op (downΨ (PD) n) := by
  refine congrArg op ?_
  change ordinaryToDownwardMatrix _ _ Λ _ (tensorRescale Λ _ _ _
    (affineTensorProjection (Q := Q) Λ δ (ψ n))) = _
  rw [tensorRescale_projection, rescaleHom_ψ, rescaleψ, scaleE_stendhalScale_one, mul_one]
  have h1 := ordinaryToDownwardMatrix_ψ (RD := RDc) (Λ := coordinateRedWeights Λ C) (PS)
    (clDownwardQ (KL)) Λ (KL).t (ν := δ) n
  convert h1 using 2

/-- `clOpEquiv_appendBlackQ` for `appendBlack` on `T^λ` itself. -/
theorem clOpEquivQ_op_appendBlack (i : I) (μ : Multiset I) (z : TensorProductAlgebra k Q Λ μ) :
    clOpEquivQ hP hwf ({i} + μ) (op (appendBlack Q Λ i μ z)) =
      KLR.Diagram.MatEnd.mapEmbOp (blackAct (PD) [(false, i)] (wt_downRightWeight i μ))
        (appendDown_injective i) (blackAct_downObj (PD) i) (clOpEquivQ hP hwf μ (op z)) :=
  (clOpEquiv_appendBlackQ hP hwf i μ (op z)).symm

/-- `clOpEquivQ_op_appendBlack` with the content of the target given by an equality. -/
theorem clOpEquivQ_appendBlackAt (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β)
    (hw : wt (RDc) (DW μ) [(false, i)] = DW β) (z : TensorProductAlgebra k Q Λ μ) :
    clOpEquivQ hP hwf β (op (appendBlackAt Λ i h z)) =
      KLR.Diagram.MatEnd.mapEmbOp (blackAct (PD) [(false, i)] hw)
        ((downIdxCast_injective h).comp (appendDown_injective i))
        (blackAct_downObj_cast (PD) i h hw) (clOpEquivQ hP hwf μ (op z)) := by
  subst h
  exact clOpEquivQ_op_appendBlack hP hwf i μ z

section Mixed

variable (a b : I) (ν : Multiset I) {δ : Multiset I}
  (hca : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
  (hcb : ({b} : Multiset I) + (({a} : Multiset I) + ν) = δ)

/-- **Minus the mixed crossing of `T^λ` is the rectangular matrix of the black-action mixed
crossing** (Webster, arXiv:1309.3796v3, §5.1, through the repaired Lemma 4.29): the element
`-mixedCrossElem ν b a` (cast to `δ`), by which the crossing `resCrossOfEq a b` of different
colours acts, is the rectangular matrix of `mixedCrossNatQ a b : F_b ⋙ F_a ⟶ F_a ⋙ F_b`. -/
theorem clOpEquivQ_neg_mixedCrossElem
    (hwa : wt (RDc) (DW (({b} : Multiset I) + ν)) [(false, a)] = DW δ)
    (hwb : wt (RDc) (DW (({a} : Multiset I) + ν)) [(false, b)] = DW δ) :
    clOpEquivQ hP hwf δ (-castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a))) =
      KLR.Diagram.MatEnd.compNatEmbMixed (blackAct (PD) [(false, b)] (wt_downRightWeight b ν))
        (blackAct (PD) [(false, a)] hwa) (blackAct (PD) [(false, a)] (wt_downRightWeight a ν))
        (blackAct (PD) [(false, b)] hwb) (appendDown_injective b) (blackAct_downObj (PD) b)
        ((downIdxCast_injective hca).comp (appendDown_injective a))
        (blackAct_downObj_cast (PD) a hca hwa) (appendDown_injective a) (blackAct_downObj (PD) a)
        ((downIdxCast_injective hcb).comp (appendDown_injective b))
        (blackAct_downObj_cast (PD) b hcb hwb)
        (mixedCrossNatQ (PD) (hPD) a b (wt_downRightWeight b ν) hwa (wt_downRightWeight a ν)
          hwb) := by
  subst hcb
  have key : -castOp Q Λ (rfl : ({b} : Multiset I) + (({a} : Multiset I) + ν) = _)
      (op (mixedCrossElem (Q := Q) Λ ν b a)) =
      op (appendBlackAt Λ a (mixedSwap ν b a) (appendBlack Q Λ b ν 1)) *
        op (affineTensorProjection (Q := Q) Λ _ (ψ (Multiset.card (stendhalWeight ℓ ν)))) *
        op (appendBlackAt Λ b rfl (appendBlack Q Λ a ν 1)) := by
    change -op (mixedCrossElem (Q := Q) Λ ν b a) = _
    rw [mixedCrossElem, mixedBlackCrossing_eq_neg]
    simp only [MulOpposite.op_mul, MulOpposite.op_neg, mul_neg, neg_mul, neg_neg, mul_assoc]
    rfl
  rw [key, map_mul, map_mul, clOpEquivQ_appendBlackAt hP hwf a (mixedSwap ν b a) hwa]
  rw [clOpEquivQ_op_appendBlack hP hwf b ν 1, MulOpposite.op_one]
  have h1 : clOpEquivQ hP hwf ν 1 = 1 := map_one _
  simp only [h1, clOpEquivQ_psi hP hwf ({b} + ({a} + ν)) (Multiset.card (stendhalWeight ℓ ν)),
    clOpEquivQ_appendBlackAt hP hwf b rfl hwb, clOpEquivQ_op_appendBlack hP hwf a ν 1,
    MulOpposite.op_one]
  apply unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op, KLR.Diagram.MatEnd.mapEmbOp_apply,
    MulOpposite.unop_one]
  simp only [← KLR.Diagram.MatEnd.mapEmb_comp]
  exact (natEmbMixed_mixedCrossNatQ_unop (PD) (hPD) a b ν hca rfl hwa hwb).symm

end Mixed

end CL

end Categorification.Stendhal
