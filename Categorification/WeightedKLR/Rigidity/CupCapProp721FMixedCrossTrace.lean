/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossTrace
import Categorification.WeightedKLR.Rigidity.CupCapProp721FMixedCrossTransport
import Categorification.WeightedKLR.Rigidity.CupCapProp721FMixedCrossScalar
import Categorification.WeightedKLR.Rigidity.CupCapProp721TraceCyclicTwoMixedTransport
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendCapEMixed

/-!
# The conjugate of the mixed crossing along `𝔈_a 𝔈_b ⊣ 𝔉_b 𝔉_a`, on modules

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31
and §5.1, as used in §7.3, proof of Proposition 7.21, for the crossing of two strands of
different colours `a ≠ b`. On right `T^λ`-modules the crossing on `𝔉_b 𝔉_a = Ind Ind` is the
conjugate `indCrossOfEq`, along the composites of the adjunctions `𝔉 ⊣ 𝔈` (induction ⊣
restriction), of the crossing `resCrossOfEq` on `𝔈_a 𝔈_b`. Its conjugate along the composites of
the adjunctions `𝔈 ⊣ 𝔉` of Theorem 4.31 is `t_{ab} t_{ba}⁻¹ = ext(a,b) ext(b,a)⁻¹` times
`indCrossOfEq`, where `ext(a,b)` is the coefficient of `u^{d_ab}` in `Q_ab(u,v)`
(`CupCap.clBlackResIndAdjunctionOfEqQ_conjugate_mixedCross`).

The second strand lands in a content `δ` equal to `a + (b + ν)` and to `b + (a + ν)`, so the
adjunctions `𝔈 ⊣ 𝔉` are taken along content equalities: on the all-down matrix rings
(`DoubleDiagram.blackResIndAdjunctionOfEqQ`), and transported through the repaired Lemma 4.29
(`CupCap.clBlackResIndAdjunctionOfEqQ`). For the trivial equality these are the adjunctions
of `clBlackResIndAdjunctionQ` (`CupCap.clBlackResIndAdjunctionOfEqQ_rfl`).

The proof combines the double conjugate of the completed mixed crossing
(`DoubleDiagram.blackCompleted_mixedCross_conjugateQ`), the twisted two-step trace identity on the
matrix rings (`KLR.Diagram.MatEnd.resIndTrace₂_twisted`), its transport
(`CupCap.resIndTrace₂_transport_twisted`) through `clOpEquivQ_neg_mixedCrossElem`, and the trace
criterion `CupCap.conjugateEquiv_twisted_eq_of_trace`.

## Main definitions

* `DoubleDiagram.blackResIndAdjunctionOfEqQ`, `CupCap.clBlackResIndAdjunctionOfEqQ`.

## Main results

* `KLR.Diagram.MatEnd.natEmbMixed_smul`, `CupCap.conjugateEquiv_symm_smul_of_linear`.
* `CupCap.clBlackResIndAdjunctionOfEqQ_rfl`.
* `CupCap.clBlackResIndAdjunctionOfEqQ_trace_mixedCross`: the twisted trace identity.
* `CupCap.clBlackResIndAdjunctionOfEqQ_conjugate_mixedCross`.

Route hypotheses: none beyond the auxiliary presentation `P` of Theorem 4.30 (`hP`, `hwf`),
`hQ : IsRouquierQ C Q` (Webster's setting for Theorem 4.31) and `hsym : KLRSymm Q`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-! ### Generic lemmas -/

namespace Categorification.KLR.Diagram.MatEnd

open CategoryTheory MulOpposite Categorification.InductionAlong

section Congr

universe v w

variable {C : Type*} [Category.{v} C] [Preadditive C] {D : Type*} [Category.{v} D]
  [Preadditive D] {ι κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : ι → C} {Y : κ → D} (F : C ⥤ D) [F.Additive] {e e' : ι → κ}

/-- The matrix maps of `F` along equal embeddings are equal. -/
theorem mapEmbOp_congr (hee : e = e') (he : Function.Injective e) (h : ∀ i, F.obj (X i) = Y (e i))
    (he' : Function.Injective e') (h' : ∀ i, F.obj (X i) = Y (e' i)) :
    mapEmbOp F he h = mapEmbOp F he' h' := by
  subst hee
  rfl

/-- The adjunctions `Res ⊣ Ind` of the matrix maps of `F` along equal embeddings agree. -/
theorem resIndAdjunction_heq (hee : e = e') (he : Function.Injective e)
    (h : ∀ i, F.obj (X i) = Y (e i)) (he' : Function.Injective e')
    (h' : ∀ i, F.obj (X i) = Y (e' i))
    {E : CategoryTheory.Idempotents.Karoubi (Mat_ D) ⥤ CategoryTheory.Idempotents.Karoubi (Mat_ C)}
    [E.Additive] (adj : mapKaroubi F.mapMat_ ⊣ E) (adj' : E ⊣ mapKaroubi F.mapMat_)
    {J : Type*} [Fintype J]
    (π : J → (E.obj ((CategoryTheory.Idempotents.toKaroubi _).obj (familySum Y)) ⟶
      (CategoryTheory.Idempotents.toKaroubi _).obj (familySum X)))
    (ι' : J → ((CategoryTheory.Idempotents.toKaroubi _).obj (familySum X) ⟶
      E.obj ((CategoryTheory.Idempotents.toKaroubi _).obj (familySum Y))))
    (hπ : ∑ j, π j ≫ ι' j = 𝟙 _) :
    HEq (resIndAdjunction F he h adj adj' π ι' hπ)
      (resIndAdjunction F he' h' adj adj' π ι' hπ) := by
  subst hee
  rfl

end Congr

section Smul

universe v w

variable {k : Type*} [CommRing k] {C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type*} [Category.{v} D] [Preadditive D] [Linear k D] {ι κ : Type w} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {X : ι → C} {Y : κ → D} (G G' : C ⥤ D)
  [G.Additive] [G'.Additive] {e e' : ι → κ} (he : Function.Injective e)
  (h : ∀ i, G.obj (X i) = Y (e i)) (he' : Function.Injective e') (h' : ∀ i, G'.obj (X i) = Y (e' i))

omit [Linear k C] in
/-- **The rectangular matrix is linear in the 2-morphism.** -/
theorem natEmbMixed_smul (r : k) (θ : G ⟶ G') :
    (natEmbMixed G G' he h he' h' (r • θ)).1 = r • (natEmbMixed G G' he h he' h' θ).1 := by
  apply unop_injective
  rw [MulOpposite.unop_smul, natEmbMixed_unop, natEmbMixed_unop, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← single_smul, NatTrans.app_smul, Linear.smul_comp, Linear.comp_smul]

end Smul

end Categorification.KLR.Diagram.MatEnd

namespace Categorification.InductionAlong

open CategoryTheory

universe u w

variable {A B A' B' : Type u} [Ring A] [Ring B] [Ring A'] [Ring B'] {φ : A →ₙ+* B}
  {φ' φ'' : A' →ₙ+* B'} (a : A ≃+* A') (c : B ≃+* B')

/-- Transports of adjunctions `Res ⊣ Ind` along equal maps agree. -/
theorem resIndAdjunctionTransport_congr (e : φ' = φ'') (h : ∀ t, φ' (a t) = c (φ t))
    (h' : ∀ t, φ'' (a t) = c (φ t)) {adj : resFunctor.{u, w} φ' ⊣ functor.{u, w} φ'}
    {adj' : resFunctor.{u, w} φ'' ⊣ functor.{u, w} φ''} (hadj : HEq adj adj') :
    resIndAdjunctionTransport a c h adj = resIndAdjunctionTransport a c h' adj' := by
  subst e
  cases hadj
  rfl

end Categorification.InductionAlong

namespace Categorification.Stendhal.CupCap

open CategoryTheory

section ConjugateSmul

variable {k : Type*} [CommRing k] {C D : Type*} [Category* C] [Category* D] [Preadditive C]
  [Preadditive D] [Linear k C] [Linear k D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} [L₂.Linear k]

/-- **The inverse conjugate is linear** when the source left adjoint is linear. -/
theorem conjugateEquiv_symm_smul_of_linear (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (r : k) (β : R₁ ⟶ R₂) :
    (conjugateEquiv adj₁ adj₂).symm (r • β) = r • (conjugateEquiv adj₁ adj₂).symm β := by
  ext X
  simp only [conjugateEquiv_symm_apply_app, NatTrans.app_smul, Functor.map_smul,
    Linear.smul_comp, Linear.comp_smul]

end ConjugateSmul

end Categorification.Stendhal.CupCap

/-! ### `Eᵢ ⊣ Fᵢ` on the all-down matrix rings along a content equality -/

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Idempotents QuantumGroup QuantumGroup.UDot StringDiagrams
  KLR TwoRep CyclotomicAction DoubleDiagram KL3.Diagram InductionAlong MulOpposite

open scoped Classical

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

-- `OrdSeq` carries a second `Fintype` instance; the matrix rings use `Subtype.fintype`.
attribute [-instance] Categorification.Stendhal.instFintypeOrdSeq

namespace DoubleDiagram

section Weights

universe u v

variable {I : Type u} {C : CartanDatum I} {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {RD : WeightDatum C X Y} {ℓ : ℕ} {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}}

/-- The weight equation of `Fᵢ` between all-down weights along a content equality. -/
theorem wt_downRightWeight_ofEq (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β) :
    wt RD (downRightWeight RD Λ μ) [(false, i)] = downRightWeight RD Λ β := by
  subst h
  exact wt_downRightWeight i μ

/-- The weight equation of `Eᵢ` between all-down weights along a content equality. -/
theorem wt_upDownRightWeight_ofEq (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β) :
    wt RD (downRightWeight RD Λ β) [(true, i)] = downRightWeight RD Λ μ := by
  subst h
  exact wt_upDownRightWeight i μ

end Weights

section Block

universe w u v

variable {I : Type u} {C : CartanDatum I} {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {RD : WeightDatum C X Y} {ℓ : ℕ} {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}}
  {k : Type w} [CommRing k] {sc : KL3.Diagram.CL.CLScalars C k}
  (P : Presentation.{w, max u v} (signature RD (Subtype.val ∘ Λ)) k)
  (t : I → I → kˣ) (i : I) {μ β : Multiset I}

local notation "Q" => addRedUpRelations RD (Subtype.val ∘ Λ) k
  (addMixedBlackRelations RD (Subtype.val ∘ Λ) k t P)

/-- `Eᵢ (⊕ O_β)` is generated by the all-down sum of content `μ`, for `{i} + μ = β`. -/
theorem blackUp_downSum_generated_ofEq (h : ({i} : Multiset I) + μ = β)
    (hwu : wt RD (downRightWeight RD Λ β) [(true, i)] = downRightWeight RD Λ μ) :
    IsGeneratedBy ((toKaroubi _).obj (KLR.Diagram.MatEnd.familySum (downObj (Q) (ν := μ))))
      ((completionMap (blackAct (Q) [(true, i)] hwu)).obj
        ((toKaroubi _).obj (KLR.Diagram.MatEnd.familySum (downObj (Q) (ν := β))))) := by
  subst h
  exact blackUp_downSum_generated P t i μ

/-- **`Eᵢ ⊣ Fᵢ` on the all-down matrix rings along a content equality** `{i} + μ = β` (Webster,
arXiv:1309.3796v3, Theorem 4.31): restriction along the matrix map of `Fᵢ` into the content `β`
is left adjoint to induction along it. -/
def blackResIndAdjunctionOfEqQ (h : ({i} : Multiset I) + μ = β)
    (hP : ∀ r : (KL3.Diagram.CLQ.pres RD k sc).Rel,
      (Q).lin (blackMirrorLinear RD (Subtype.val ∘ Λ) ((KL3.Diagram.CLQ.pres RD k sc).rel r)) = 0)
    (hw : wt RD (downRightWeight RD Λ μ) [(false, i)] = downRightWeight RD Λ β)
    (hwu : wt RD (downRightWeight RD Λ β) [(true, i)] = downRightWeight RD Λ μ) :
    resFunctor.{max u v w, max u v w} (KLR.Diagram.MatEnd.mapEmbOp (blackAct (Q) [(false, i)] hw)
        ((downIdxCast_injective h).comp (appendDown_injective i))
        (blackAct_downObj_cast (Q) i h hw)) ⊣
      InductionAlong.functor.{max u v w, max u v w} (KLR.Diagram.MatEnd.mapEmbOp
        (blackAct (Q) [(false, i)] hw) ((downIdxCast_injective h).comp (appendDown_injective i))
        (blackAct_downObj_cast (Q) i h hw)) :=
  KLR.Diagram.MatEnd.resIndAdjunction (blackAct (Q) [(false, i)] hw)
    ((downIdxCast_injective h).comp (appendDown_injective i)) (blackAct_downObj_cast (Q) i h hw)
    (blackCompletedAdjunctionQ (Q) hP i hw hwu) (blackCompletedAdjunctionOpQ (Q) hP i hw hwu)
    (blackUp_downSum_generated_ofEq P t i h hwu).choose_spec.choose
    (blackUp_downSum_generated_ofEq P t i h hwu).choose_spec.choose_spec.choose
    (blackUp_downSum_generated_ofEq P t i h hwu).choose_spec.choose_spec.choose_spec

/-- Along the trivial equality, the matrix map is `blackMatrixOp`. -/
theorem mapEmbOp_ofEq_rfl
    (hw : wt RD (downRightWeight RD Λ μ) [(false, i)] = downRightWeight RD Λ ({i} + μ)) :
    KLR.Diagram.MatEnd.mapEmbOp (blackAct (Q) [(false, i)] hw)
        ((downIdxCast_injective (rfl : ({i} : Multiset I) + μ = _)).comp (appendDown_injective i))
        (blackAct_downObj_cast (Q) i rfl hw) =
      blackMatrixOp P t i μ :=
  KLR.Diagram.MatEnd.mapEmbOp_congr _ (funext fun _ => rfl) _ _ _ _

/-- Along the trivial equality, `blackResIndAdjunctionOfEqQ` is `blackResIndAdjunctionQ`. -/
theorem blackResIndAdjunctionOfEqQ_rfl (hP : ∀ r : (KL3.Diagram.CLQ.pres RD k sc).Rel,
      (Q).lin (blackMirrorLinear RD (Subtype.val ∘ Λ) ((KL3.Diagram.CLQ.pres RD k sc).rel r)) = 0)
    (hw : wt RD (downRightWeight RD Λ μ) [(false, i)] = downRightWeight RD Λ ({i} + μ))
    (hwu : wt RD (downRightWeight RD Λ ({i} + μ)) [(true, i)] = downRightWeight RD Λ μ) :
    HEq (blackResIndAdjunctionOfEqQ P t i rfl hP hw hwu) (blackResIndAdjunctionQ P t i μ hP) := by
  unfold blackResIndAdjunctionOfEqQ blackResIndAdjunctionQ
  exact KLR.Diagram.MatEnd.resIndAdjunction_heq _ (funext fun _ => rfl) _ _ _ _ _ _ _ _ _

end Block

end DoubleDiagram

namespace CupCap

section TransportFixed

variable {A₀ A₁ A₂ A₀' A₁' A₂' : Type} [Ring A₀] [Ring A₁] [Ring A₂] [Ring A₀'] [Ring A₁']
  [Ring A₂'] {φ₁ : A₀ →ₙ+* A₁} {φ₂ : A₁ →ₙ+* A₂} {φ₁' : A₀' →ₙ+* A₁'} {φ₂' : A₁' →ₙ+* A₂'}
  (a₀ : A₀ ≃+* A₀') (a₁ : A₁ ≃+* A₁') (a₂ : A₂ ≃+* A₂') (hac₁ : ∀ t, φ₁' (a₀ t) = a₁ (φ₁ t))
  (hac₂ : ∀ t, φ₂' (a₁ t) = a₂ (φ₂ t))

include hac₁ hac₂ in
/-- An element whose image is fixed on the left by `φ₂'(φ₁'(1))` is fixed by `φ₂(φ₁(1))`. -/
theorem fixed_left_of_transport {c : A₂} (h : φ₂' (φ₁' 1) * a₂ c = a₂ c) :
    φ₂ (φ₁ 1) * c = c :=
  a₂.injective (by rw [map_mul, ← hac₂, ← hac₁, map_one a₀, h])

end TransportFixed

section Scalar

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {n : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ' : Fin n → I →₀ ℕ)

/-- `appendBlackOpOfEq` is compatible with the `k`-algebra structures. -/
theorem appendBlackOpOfEq_scalarCompatible (i : I) {μ β : Multiset I}
    (h : ({i} : Multiset I) + μ = β) :
    InductionAlong.ScalarCompatible (k := k) (appendBlackOpOfEq Q Λ' i h) := by
  subst h
  exact appendBlackOp_scalarCompatible Q Λ' i μ

/-- The image of a scalar under two appended black strands, on an element fixed by the image of
the unit, is the scalar. -/
theorem appendBlack_two_algebraMap_mul (i j : I) {μ β γ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = γ) (r : k)
    {c : (TensorProductAlgebra k Q Λ' γ)ᵐᵒᵖ}
    (hc : appendBlackOpOfEq Q Λ' i h₂ (appendBlackOpOfEq Q Λ' j h₁ 1) * c = c) :
    appendBlackOpOfEq Q Λ' i h₂ (appendBlackOpOfEq Q Λ' j h₁ (algebraMap k _ r)) * c =
      algebraMap k _ r * c := by
  rw [appendBlackOpOfEq_scalarCompatible Q Λ' j h₁ r, map_mul,
    appendBlackOpOfEq_scalarCompatible Q Λ' i h₂ r, mul_assoc, mul_assoc,
    ← mul_assoc (appendBlackOpOfEq Q Λ' i h₂ 1), ← map_mul, one_mul, hc]

end Scalar

section ModuleMixed

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {n : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ' : Fin n → I →₀ ℕ) (a b : I) (ν : Multiset I)
  {δ : Multiset I} (hca : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
  (hcb : ({b} : Multiset I) + (({a} : Multiset I) + ν) = δ) (hsym : KLRSymm Q)

/-- The crossing `resCrossOfEq a b` of different colours acts by minus the cast mixed crossing
element. -/
theorem resCrossOfEq_ofEq_mixed_app_val (hab : a ≠ b)
    (M : ModuleCat.{0} (TensorProductAlgebra k Q Λ' δ)ᵐᵒᵖ)
    (x : Res (appendBlackOp Q Λ' a ν) (Res (appendBlackOpOfEq Q Λ' b hcb) M)) :
    (((resCrossOfEq Λ' hsym a b rfl hca rfl hcb).app M).hom x).val.val =
      -castOp Q Λ' hcb (op (mixedCrossElem (Q := Q) Λ' ν b a)) • x.val.val :=
  (resCrossOfEq_ne_app_val Λ' hsym hab rfl hca rfl hcb M x).trans (neg_smul _ _).symm

/-- A scalar multiple of the crossing `resCrossOfEq a b` acts by the scalar times the cast mixed
crossing element. -/
theorem smul_resCrossOfEq_ofEq_mixed_app_val (hab : a ≠ b) (r : k)
    (hcl : appendBlackOpOfEq Q Λ' a hca (appendBlackOp Q Λ' b ν 1) *
        -castOp Q Λ' hcb (op (mixedCrossElem (Q := Q) Λ' ν b a)) =
      -castOp Q Λ' hcb (op (mixedCrossElem (Q := Q) Λ' ν b a)))
    (M : ModuleCat.{0} (TensorProductAlgebra k Q Λ' δ)ᵐᵒᵖ)
    (x : Res (appendBlackOp Q Λ' a ν) (Res (appendBlackOpOfEq Q Λ' b hcb) M)) :
    (((r • resCrossOfEq Λ' hsym a b rfl hca rfl hcb).app M).hom x).val.val =
      (algebraMap k _ r * -castOp Q Λ' hcb (op (mixedCrossElem (Q := Q) Λ' ν b a))) •
        x.val.val := by
  rw [NatTrans.app_smul]
  change appendBlackOpOfEq Q Λ' a hca (appendBlackOpOfEq Q Λ' b rfl (algebraMap k _ r)) •
    (((resCrossOfEq Λ' hsym a b rfl hca rfl hcb).app M).hom x).val.val = _
  rw [resCrossOfEq_ofEq_mixed_app_val Λ' a b ν hca hcb hsym hab, smul_smul,
    appendBlack_two_algebraMap_mul Q Λ' a b rfl hca r hcl]

/-- The inverse conjugate along `𝔉 ⊣ 𝔈` of a scalar multiple of the crossing `resCrossOfEq a b`
is the multiple of `indCrossOfEq a b`. -/
theorem indCrossOfEq_smul_eq (r : k) :
    (conjugateEquiv ((InductionAlong.adjunction.{0, 0} (appendBlackOp Q Λ' a ν)).comp
          (InductionAlong.adjunction.{0, 0} (appendBlackOpOfEq Q Λ' b hcb)))
        ((InductionAlong.adjunction.{0, 0} (appendBlackOp Q Λ' b ν)).comp
          (InductionAlong.adjunction.{0, 0} (appendBlackOpOfEq Q Λ' a hca)))).symm
        (r • resCrossOfEq Λ' hsym a b rfl hca rfl hcb) =
      r • indCrossOfEq Λ' hsym a b rfl hca rfl hcb := by
  have hL : (blackFOfEq Q Λ' b (rfl : ({b} : Multiset I) + ν = _) ⋙
      blackFOfEq Q Λ' a hca).Linear k := inferInstance
  exact conjugateEquiv_symm_smul_of_linear (L₂ := blackFOfEq Q Λ' b rfl ⋙ blackFOfEq Q Λ' a hca)
    ((blackAdjOfEq Q Λ' a rfl).comp (blackAdjOfEq Q Λ' b hcb))
    ((blackAdjOfEq Q Λ' b rfl).comp (blackAdjOfEq Q Λ' a hca)) r
    (resCrossOfEq Λ' hsym a b rfl hca rfl hcb)

end ModuleMixed

section CL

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
local notation "Pin" => addDownRelations (RDc) (Subtype.val ∘ coordinateRedWeights Λ C)
  (affineCoverQ (clDownwardQ (KL)) Λ) (signedCapPresentationOf (RDc)
    (redWeight (cyclotomicCoverWeightDatum Λ C)) (CLQ.pres (RDc) k (KL)) P (clDownwardQ (KL)) Λ
    fun i j => (CL.CLScalars.t (KL) i j : k))
local notation "PD" => clDownwardBlockQ Λ C hQ P
local notation "hPD" => clDownwardBlockQ_reflectedBlack P
local notation "DW" μ:max => downRightWeight (RDc) (coordinateRedWeights Λ C) μ
local notation "hwD" i:max μ:max =>
  wt_downRightWeight (RD := RDc) (Λ := coordinateRedWeights Λ C) i μ
local notation "huD" i:max μ:max =>
  wt_upDownRightWeight (RD := RDc) (Λ := coordinateRedWeights Λ C) i μ
local notation "hwE" i:max h:max =>
  wt_downRightWeight_ofEq (RD := RDc) (Λ := coordinateRedWeights Λ C) i h
local notation "huE" i:max h:max =>
  wt_upDownRightWeight_ofEq (RD := RDc) (Λ := coordinateRedWeights Λ C) i h

theorem appendBlackOpOfEq_op_eq_appendBlackAt (i : I) {μ β : Multiset I}
    (h : ({i} : Multiset I) + μ = β)
    (z : TensorProductAlgebra k Q Λ μ) :
    appendBlackOpOfEq Q Λ i h (op z) = op (appendBlackAt Λ i h z) := by
  subst h
  rfl

/-- The repaired Lemma 4.29 intertwines `appendBlackOpOfEq` with the matrix map of `Fᵢ` into
the content `β`. -/
theorem clOpEquivQ_appendBlackOpOfEq (i : I) {μ β : Multiset I}
    (h : ({i} : Multiset I) + μ = β) (hw : wt (RDc) (DW μ) [(false, i)] = DW β)
    (z : (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ) :
    KLR.Diagram.MatEnd.mapEmbOp (blackAct (PD) [(false, i)] hw)
        ((downIdxCast_injective h).comp (appendDown_injective i))
        (blackAct_downObj_cast (PD) i h hw) (clOpEquivQ hP hwf μ z) =
      clOpEquivQ hP hwf β (appendBlackOpOfEq Q Λ i h z) := by
  induction z using MulOpposite.rec' with
  | h z => rw [appendBlackOpOfEq_op_eq_appendBlackAt, clOpEquivQ_appendBlackAt hP hwf i h hw z]

/-- **`Eᵢ ⊣ Fᵢ` on right `T^λ`-modules along a content equality** `{i} + μ = β` (Webster,
arXiv:1309.3796v3, Theorem 4.31): `DoubleDiagram.blackResIndAdjunctionOfEqQ` transported through
the repaired Lemma 4.29 (`clOpEquivQ`). -/
def clBlackResIndAdjunctionOfEqQ (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β) :
    blackEOfEq Q Λ i h ⊣ blackFOfEq Q Λ i h :=
  resIndAdjunctionTransport.{0, 0} (clOpEquivQ hP hwf μ) (clOpEquivQ hP hwf β)
    (clOpEquivQ_appendBlackOpOfEq hP hwf i h (hwE i h))
    (DoubleDiagram.blackResIndAdjunctionOfEqQ (Pin) (CL.CLScalars.t (KL)) i h (hPD) (hwE i h)
      (huE i h))

/-- Along the trivial equality, `clBlackResIndAdjunctionOfEqQ` is `clBlackResIndAdjunctionQ`. -/
theorem clBlackResIndAdjunctionOfEqQ_rfl (i : I) (μ : Multiset I) :
    clBlackResIndAdjunctionOfEqQ hP hwf i (rfl : ({i} : Multiset I) + μ = _) =
      clBlackResIndAdjunctionQ hP hwf i μ :=
  resIndAdjunctionTransport_congr _ _
    (DoubleDiagram.mapEmbOp_ofEq_rfl (Pin) (CL.CLScalars.t (KL)) i _) _ _
    (DoubleDiagram.blackResIndAdjunctionOfEqQ_rfl (Pin) (CL.CLScalars.t (KL)) i (hPD) _ _)

section Mixed

variable (a b : I) (ν : Multiset I) {δ : Multiset I}
  (hca : ({a} : Multiset I) + (({b} : Multiset I) + ν) = δ)
  (hcb : ({b} : Multiset I) + (({a} : Multiset I) + ν) = δ)

/-- The black-action mixed crossing `F_b ⋙ F_a ⟶ F_a ⋙ F_b` into the content `δ`. -/
local notation "θab" => mixedCrossNatQ (PD) (hPD) a b (hwD b ν) (hwE a hca) (hwD a ν) (hwE b hcb)

/-- Its rectangular matrix, an element of the all-down matrix ring of content `δ`. -/
local notation "cNat" θ:max => KLR.Diagram.MatEnd.compNatEmbMixed
  (blackAct (PD) [(false, b)] (hwD b ν)) (blackAct (PD) [(false, a)] (hwE a hca))
  (blackAct (PD) [(false, a)] (hwD a ν)) (blackAct (PD) [(false, b)] (hwE b hcb))
  (appendDown_injective b) (blackAct_downObj (PD) b)
  (Function.Injective.comp (downIdxCast_injective hca) (appendDown_injective a))
  (blackAct_downObj_cast (PD) a hca (hwE a hca)) (appendDown_injective a)
  (blackAct_downObj (PD) a) (Function.Injective.comp (downIdxCast_injective hcb)
    (appendDown_injective b))
  (blackAct_downObj_cast (PD) b hcb (hwE b hcb)) θ

/-- The repaired Lemma 4.29 carries scalars to scalars. -/
theorem clOpEquivQ_algebraMap (μ : Multiset I) (r : k) :
    clOpEquivQ hP hwf μ (algebraMap k (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ r) =
      algebraMap k _ r := by
  rw [MulOpposite.algebraMap_apply, MulOpposite.algebraMap_apply]
  exact congrArg op (AlgEquiv.commutes _ r)

/-- **The twisted two-step trace identity for the mixed crossing** (Webster, arXiv:1309.3796v3,
Theorem 4.31, transported through the repaired Lemma 4.29), for the composites of the
adjunctions `𝔈 ⊣ 𝔉` along `b` then `a` and along `a` then `b`: with `c` the element by which
`resCrossOfEq a b` acts and `r = t_{ab} t_{ba}⁻¹`,
`τ_{ba}(c w) = τ_{ab}(w φ₂(φ₁(1)) (r c) ψ₂(ψ₁(1)))`. -/
theorem clBlackResIndAdjunctionOfEqQ_trace_mixedCross
    (hcl : appendBlackOpOfEq Q Λ a hca (appendBlackOp Q Λ b ν 1) *
        -castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a)) =
      -castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a)))
    (w : Corner (appendBlackOpOfEq Q Λ a hca))
    (hw : appendBlackOpOfEq Q Λ b hcb (appendBlackOp Q Λ a ν 1) * w.1 = w.1) :
    resIndTrace₂ (clBlackResIndAdjunctionQ.{0, 0} hP hwf b ν)
        (clBlackResIndAdjunctionOfEqQ hP hwf a hca)
        (-castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a)) • w)
        (smul_fixed_twisted hcl w) =
      resIndTrace₂ (clBlackResIndAdjunctionQ.{0, 0} hP hwf a ν)
        (clBlackResIndAdjunctionOfEqQ hP hwf b hcb)
        (Corner.twoStepMixedRightElem (appendBlackOp Q Λ a ν) (appendBlackOpOfEq Q Λ b hcb)
          (algebraMap k _ (CLQ.mixedRatio (KL) b a) *
            -castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a))) w
          (unitGen (appendBlackOp Q Λ b ν)))
        (twoStepMixedRightElem_fixed _ w hw) := by
  have hθ := DoubleDiagram.blackCompleted_mixedCross_conjugateQ (PD) (hPD) a b (hwD b ν)
    (hwE a hca) (hwD a ν) (hwE b hcb) (huD b ν) (huE a hca) (huD a ν) (huE b hcb)
  have h2 := KLR.Diagram.MatEnd.resIndTrace₂_twisted
    (blackAct (PD) [(false, b)] (hwD b ν)) (blackAct (PD) [(false, a)] (hwE a hca))
    (blackAct (PD) [(false, a)] (hwD a ν)) (blackAct (PD) [(false, b)] (hwE b hcb))
    (appendDown_injective b) (blackAct_downObj (PD) b)
    ((downIdxCast_injective hca).comp (appendDown_injective a))
    (blackAct_downObj_cast (PD) a hca (hwE a hca)) (appendDown_injective a)
    (blackAct_downObj (PD) a) ((downIdxCast_injective hcb).comp (appendDown_injective b))
    (blackAct_downObj_cast (PD) b hcb (hwE b hcb))
    (blackCompletedAdjunctionQ (PD) (hPD) b (hwD b ν) (huD b ν))
    (blackCompletedAdjunctionOpQ (PD) (hPD) b (hwD b ν) (huD b ν))
    (blackUp_downSum_generated (Pin) (CL.CLScalars.t (KL)) b ν).choose_spec.choose
    (blackUp_downSum_generated (Pin) (CL.CLScalars.t (KL)) b ν).choose_spec.choose_spec.choose
    (blackUp_downSum_generated (Pin) (CL.CLScalars.t (KL)) b ν).choose_spec.choose_spec.choose_spec
    (blackCompletedAdjunctionQ (PD) (hPD) a (hwE a hca) (huE a hca))
    (blackCompletedAdjunctionOpQ (PD) (hPD) a (hwE a hca) (huE a hca))
    (DoubleDiagram.blackUp_downSum_generated_ofEq (Pin) (CL.CLScalars.t (KL)) a hca
      (huE a hca)).choose_spec.choose
    (DoubleDiagram.blackUp_downSum_generated_ofEq (Pin) (CL.CLScalars.t (KL)) a hca
      (huE a hca)).choose_spec.choose_spec.choose
    (DoubleDiagram.blackUp_downSum_generated_ofEq (Pin) (CL.CLScalars.t (KL)) a hca
      (huE a hca)).choose_spec.choose_spec.choose_spec
    (blackCompletedAdjunctionQ (PD) (hPD) a (hwD a ν) (huD a ν))
    (blackCompletedAdjunctionOpQ (PD) (hPD) a (hwD a ν) (huD a ν))
    (blackUp_downSum_generated (Pin) (CL.CLScalars.t (KL)) a ν).choose_spec.choose
    (blackUp_downSum_generated (Pin) (CL.CLScalars.t (KL)) a ν).choose_spec.choose_spec.choose
    (blackUp_downSum_generated (Pin) (CL.CLScalars.t (KL)) a ν).choose_spec.choose_spec.choose_spec
    (blackCompletedAdjunctionQ (PD) (hPD) b (hwE b hcb) (huE b hcb))
    (blackCompletedAdjunctionOpQ (PD) (hPD) b (hwE b hcb) (huE b hcb))
    (DoubleDiagram.blackUp_downSum_generated_ofEq (Pin) (CL.CLScalars.t (KL)) b hcb
      (huE b hcb)).choose_spec.choose
    (DoubleDiagram.blackUp_downSum_generated_ofEq (Pin) (CL.CLScalars.t (KL)) b hcb
      (huE b hcb)).choose_spec.choose_spec.choose
    (DoubleDiagram.blackUp_downSum_generated_ofEq (Pin) (CL.CLScalars.t (KL)) b hcb
      (huE b hcb)).choose_spec.choose_spec.choose_spec
    θab (CLQ.mixedRatio (KL) b a • θab) hθ
  have hA := clOpEquivQ_neg_mixedCrossElem hP hwf a b ν hca hcb (hwE a hca) (hwE b hcb)
  have hB : clOpEquivQ hP hwf δ (algebraMap k _ (CLQ.mixedRatio (KL) b a) *
      -castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a))) =
      cNat (CLQ.mixedRatio (KL) b a • θab) := by
    refine (map_mul _ _ _).trans (((congrArg₂ (· * ·) (clOpEquivQ_algebraMap hP hwf δ _)
      hA).trans (Algebra.smul_def _ _).symm).trans ?_)
    exact (KLR.Diagram.MatEnd.natEmbMixed_smul _ _ _ _ _ _ _ _).symm
  refine resIndTrace₂_transport_twisted (clOpEquivQ hP hwf ν)
    (clOpEquivQ hP hwf (({b} : Multiset I) + ν)) (clOpEquivQ hP hwf (({a} : Multiset I) + ν))
    (clOpEquivQ hP hwf δ) (clOpEquiv_appendBlackQ hP hwf b ν)
    (clOpEquivQ_appendBlackOpOfEq hP hwf a hca (hwE a hca)) (clOpEquiv_appendBlackQ hP hwf a ν)
    (clOpEquivQ_appendBlackOpOfEq hP hwf b hcb (hwE b hcb))
    (DoubleDiagram.blackResIndAdjunctionQ (Pin) (CL.CLScalars.t (KL)) b ν (hPD))
    (DoubleDiagram.blackResIndAdjunctionOfEqQ (Pin) (CL.CLScalars.t (KL)) a hca (hPD)
      (hwE a hca) (huE a hca))
    (DoubleDiagram.blackResIndAdjunctionQ (Pin) (CL.CLScalars.t (KL)) a ν (hPD))
    (DoubleDiagram.blackResIndAdjunctionOfEqQ (Pin) (CL.CLScalars.t (KL)) b hcb (hPD)
      (hwE b hcb) (huE b hcb)) hcl (fun w' hw' => ?_) w hw
  exact (resIndTrace₂_congr _ _ (congrArg (· • w') hA) _ _).trans ((h2 w' hw').trans
    (resIndTrace₂_congr _ _
      (congrArg (fun x => Corner.twoStepMixedRightElem _ _ x w' _) hB.symm) _ _))

include hP hwf in
/-- The element by which `resCrossOfEq a b` acts is fixed on the left by the image of the unit
under `𝔉_b` then `𝔉_a`. -/
theorem neg_mixedCrossElem_fixed :
    appendBlackOpOfEq Q Λ a hca (appendBlackOp Q Λ b ν 1) *
        -castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a)) =
      -castOp Q Λ hcb (op (mixedCrossElem (Q := Q) Λ ν b a)) := by
  have hA := clOpEquivQ_neg_mixedCrossElem hP hwf a b ν hca hcb (hwE a hca) (hwE b hcb)
  exact fixed_left_of_transport (clOpEquivQ hP hwf ν)
    (clOpEquivQ hP hwf (({b} : Multiset I) + ν)) (clOpEquivQ hP hwf δ)
    (clOpEquiv_appendBlackQ hP hwf b ν) (clOpEquivQ_appendBlackOpOfEq hP hwf a hca (hwE a hca))
    ((congrArg (_ * ·) hA).trans ((KLR.Diagram.MatEnd.compNatEmbMixed_fixed _ _ _ _ _ _ _ _ _
      _ _ _ θab).trans hA.symm))

/-- The conjugate of the mixed crossing along `𝔈_a 𝔈_b ⊣ 𝔉_b 𝔉_a`, as the inverse conjugate
along `𝔉 ⊣ 𝔈` of `t_{ab} t_{ba}⁻¹` times the crossing on `𝔈_a 𝔈_b`. -/
theorem clBlackResIndAdjunctionOfEqQ_conjugate_mixedCross_eq_symm (hsym : KLRSymm Q)
    (hab : a ≠ b) :
    conjugateEquiv ((clBlackResIndAdjunctionOfEqQ hP hwf a hca).comp
          (clBlackResIndAdjunctionQ.{0, 0} hP hwf b ν))
        ((clBlackResIndAdjunctionOfEqQ hP hwf b hcb).comp
          (clBlackResIndAdjunctionQ.{0, 0} hP hwf a ν))
        (resCrossOfEq Λ hsym a b rfl hca rfl hcb) =
      (conjugateEquiv ((InductionAlong.adjunction.{0, 0} (appendBlackOp Q Λ a ν)).comp
          (InductionAlong.adjunction.{0, 0} (appendBlackOpOfEq Q Λ b hcb)))
        ((InductionAlong.adjunction.{0, 0} (appendBlackOp Q Λ b ν)).comp
          (InductionAlong.adjunction.{0, 0} (appendBlackOpOfEq Q Λ a hca)))).symm
        (CLQ.mixedRatio (KL) b a • resCrossOfEq Λ hsym a b rfl hca rfl hcb) := by
  have hcl := neg_mixedCrossElem_fixed hP hwf a b ν hca hcb
  exact conjugateEquiv_twisted_eq_of_trace (clBlackResIndAdjunctionQ.{0, 0} hP hwf b ν)
    (clBlackResIndAdjunctionOfEqQ hP hwf a hca) (clBlackResIndAdjunctionQ.{0, 0} hP hwf a ν)
    (clBlackResIndAdjunctionOfEqQ hP hwf b hcb) hcl (resCrossOfEq Λ hsym a b rfl hca rfl hcb)
    (CLQ.mixedRatio (KL) b a • resCrossOfEq Λ hsym a b rfl hca rfl hcb)
    (resCrossOfEq_ofEq_mixed_app_val Λ a b ν hca hcb hsym hab)
    (smul_resCrossOfEq_ofEq_mixed_app_val Λ a b ν hca hcb hsym hab _ hcl)
    (clBlackResIndAdjunctionOfEqQ_trace_mixedCross hP hwf a b ν hca hcb hcl)

/-- **The conjugate of the mixed crossing along `𝔈_a 𝔈_b ⊣ 𝔉_b 𝔉_a` is
`t_{ab} t_{ba}⁻¹` times the crossing on `𝔉_b 𝔉_a`** (Webster, arXiv:1309.3796v3, Theorem 4.31
and §5.1), for `a ≠ b`, along the adjunctions `clBlackResIndAdjunctionQ` and
`clBlackResIndAdjunctionOfEqQ` with an auxiliary presentation `P` as in Theorem 4.30: the
conjugate of `resCrossOfEq a b` along the composites of the adjunctions `𝔈 ⊣ 𝔉` is
`CLQ.mixedRatio (blackScalarsQ Λ C hQ) b a • indCrossOfEq a b`. -/
theorem clBlackResIndAdjunctionOfEqQ_conjugate_mixedCross (hsym : KLRSymm Q) (hab : a ≠ b) :
    conjugateEquiv ((clBlackResIndAdjunctionOfEqQ hP hwf a hca).comp
          (clBlackResIndAdjunctionQ.{0, 0} hP hwf b ν))
        ((clBlackResIndAdjunctionOfEqQ hP hwf b hcb).comp
          (clBlackResIndAdjunctionQ.{0, 0} hP hwf a ν))
        (resCrossOfEq Λ hsym a b rfl hca rfl hcb) =
      CLQ.mixedRatio (KL) b a • indCrossOfEq Λ hsym a b rfl hca rfl hcb :=
  (clBlackResIndAdjunctionOfEqQ_conjugate_mixedCross_eq_symm hP hwf a b ν hca hcb hsym hab).trans
    (indCrossOfEq_smul_eq Λ a b ν hca hcb hsym _)

end Mixed

end CL

end CupCap

end Categorification.Stendhal
