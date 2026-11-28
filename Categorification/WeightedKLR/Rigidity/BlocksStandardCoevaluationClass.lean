/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.BlocksStandardWordCharacter
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadNormalization
import Categorification.WeightedKLR.RedStrands.TensorModuleRaising
import Categorification.WeightedKLR.RedStrands.TensorClassLowering
import Categorification.Algebra.Graded.DotModuleTensor

/-!
# The class of `𝕊^{λ;μ,μ*}(S^κ ⊠ L_μ)`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof
of Proposition 7.20: by Lemma 7.19, `K(S^κ) ≅ S^{λ;μ,μ*}(S^κ ⊠ L_μ)` up to shift, and the class
of the right side is `(id ⊗ coev_μ ⊗ id)[S^κ]`. This file computes the class of the three-block
partial standardization with the coefficient module `L̇_μ` in the middle, at ordinary loadings
(the word characters, which determine classes by Webster's Theorem 4.38).

* Webster's `L_μ` is a right module (Lemma 7.3, `coevaluationHeadGFin`); the standardization
  takes the left module `L̇_μ` (§5.2, `GFin.dot` for the reflection anti-involution), read over
  the labels of the middle block (`relabelGFin`, `middleDotGFin`). Its graded dimension at a
  loading is that of `L_μ` (`GFin.gdimPoly_idem_dot`, `gdimPoly_idem_middleDotGFin`).
* The class functional of a right module (Corollary 6.10 form) at the comparison
  `tensorCoproductEquiv` of the ordinary vector of a word is the graded dimension at the loading
  of the word (`classFunctional_tensorCoproductEquiv_barOrdinaryWord`), and vanishes for words of
  other black content: the class of the right word projective is that vector
  (`rightTensorModuleEquiv_rightSequence_word`, Lemma 4.35 and Theorem 4.38).
* With `blocksStandardization_word_eq_orderedFactorwise` this gives the class of
  `𝕊(X ⊠ Ṅ ⊠ Y)` when the class functional of `N` is the componentwise form against `c`
  (`blocksStandardization_middleDot_word_eq_orderedFactorwise`), and for `N = L_μ`, whose class
  functional is `qtr_μ ∘ Φ` by Proposition 7.5, the class identity of Proposition 7.20
  (`CupCap.blocksStandardization_coevaluationHead_word_eq_orderedFactorwise`).

## Main definitions

* `Graded.GFin.dot`, `relabelGFin`, `FirstWeight.middleDotGFin`.

## Main results

* `FirstWeight.classFunctional_tensorCoproductEquiv_barOrdinaryWord`.
* `FirstWeight.blocksStandardization_middleDot_word_eq_orderedFactorwise`.
* `CupCap.blocksStandardization_coevaluationHead_word_eq_orderedFactorwise`: Proposition 7.20,
  class identity of `S^{λ;μ,μ*}(S^κ ⊠ L_μ)`, under the route hypotheses `Φ`, `hΦ`, `hΦP` of
  Proposition 7.5 and the two-factor transposition `hcoev` between `qtr_μ` and the
  coevaluation vector `c`.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum MulOpposite

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- Webster's left module `Ṅ` of a finite graded right module `N` (arXiv:1309.3796v3, §5.2):
the action twisted by a graded anti-involution `ψ`, with the grading of `N`. -/
def GFin.dot (ψ : GradedAntiInvolution 𝒜) (N : GFin (oppositeGrade 𝒜)) : GFin 𝒜 :=
  { carrier := DotModule ψ N.carrier
    grading := dotGrading ψ N.grading
    finiteDimensional := inferInstanceAs (FiniteDimensional k N.carrier) }

omit [GradedAlgebra 𝒜] in
/-- The graded dimension of `Ṅ e` is that of `N e` for an idempotent fixed by `ψ`. -/
theorem GFin.gdimPoly_idem_dot (ψ : GradedAntiInvolution 𝒜) (N : GFin (oppositeGrade 𝒜))
    {e : A} (hψ : ψ e = e) :
    gdimPoly (idem (N.dot ψ).grading e) = gdimPoly (idem N.grading (op e)) := by
  have h : gdimPoly (idem (N.dot ψ).grading e) = gdimPoly (idem N.grading (op (ψ e))) := rfl
  rw [h, hψ]

end Categorification.Graded

namespace Categorification.Stendhal

open KLR KLRAlgebra Categorification.Graded

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Relabel

variable {I : Type} [DecidableEq I] {k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {m : ℕ}

omit [DecidableEq I] in
theorem gradingDatum_eq_of_deg {Λ₀ : Fin m → I →₀ ℕ} {G₁ G₂ : GradingDatum (stendhalQ Q Λ₀)}
    (hX : ∀ x, G₁.degX x = G₂.degX x) (hΨ : ∀ x y, G₁.degΨ x y = G₂.degΨ x y) : G₁ = G₂ := by
  cases G₁
  cases G₂
  simp only [GradingDatum.mk.injEq]
  exact ⟨funext hX, funext fun x => funext (hΨ x)⟩

/-- A finite graded module over `T^{Λ₂}` read over `T^{Λ₁}` for equal labels `Λ₁ = Λ₂` and
gradings with the same degrees. -/
def relabelGFin {Λ₁ Λ₂ : Fin m → I →₀ ℕ} (h : Λ₁ = Λ₂) (G₁ : GradingDatum (stendhalQ Q Λ₁))
    (G₂ : GradingDatum (stendhalQ Q Λ₂)) (hX : ∀ x, G₁.degX x = (h ▸ G₂).degX x)
    (hΨ : ∀ x y, G₁.degΨ x y = (h ▸ G₂).degΨ x y) {ν : Multiset I}
    (N : GFin (tensorProductGrade G₂ ν)) : GFin (tensorProductGrade G₁ ν) := by
  subst h
  exact (gradingDatum_eq_of_deg hX hΨ) ▸ N

theorem gdimPoly_idem_relabelGFin {Λ₁ Λ₂ : Fin m → I →₀ ℕ} (h : Λ₁ = Λ₂)
    (G₁ : GradingDatum (stendhalQ Q Λ₁)) (G₂ : GradingDatum (stendhalQ Q Λ₂))
    (hX : ∀ x, G₁.degX x = (h ▸ G₂).degX x) (hΨ : ∀ x y, G₁.degΨ x y = (h ▸ G₂).degΨ x y)
    {ν : Multiset I} (N : GFin (tensorProductGrade G₂ ν)) (s : Seq (stendhalWeight m ν))
    (hs : IsRedOrdered s) :
    gdimPoly (idem (relabelGFin h G₁ G₂ hX hΨ N).grading
        (TensorProductAlgebra.mk Q Λ₁ ν (StendhalAlgebra.e s hs))) =
      gdimPoly (idem N.grading (TensorProductAlgebra.mk Q Λ₂ ν (StendhalAlgebra.e s hs))) := by
  subst h
  obtain rfl := gradingDatum_eq_of_deg hX hΨ
  rfl

end Relabel

namespace FirstWeight

open QuantumGroup QuantumGroup.UDot KL2 LieLean LieLean.QuantumGroup
open LieLean.QuantumGroup.GrandLoop LusztigF MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
local notation "LP" => LaurentPolynomial ℤ
local notation "ev" => integralLaurentEval

section ClassWord

variable {I : Type} {k Y : Type*} [DecidableEq I] [Field k] [AddCommGroup Y] [Finite I]
    {Q : I → I → MvPolynomial (Fin 2) k} (C : CartanDatum I) (hQ : IsRouquierQ C Q)
    {R : C.toLusztig.RootDatum Y} (hR : R.IsXRegular) {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ)
    (wt : Fin ℓ → Dom R) (hwt : ∀ r i, (Λ r i : ℤ) = (wt r).1 (R.coroot i))

local notation "G" => stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hQ)
local notation "η'" => rightTensorModuleEquiv C hQ hR Λ wt hwt
local notation "Kr" => rightTensorProjectiveGroup C hQ Λ
local notation "𝒜" ν => oppositeGrade (tensorProductGrade G ν)
local notation "cf" => classFunctional C hQ hR Λ wt hwt
local notation "Θ" => tensorCoproductEquiv hR wt

/-- **The class of the right word projective** (Webster, arXiv:1309.3796v3, Lemma 4.35 and
Theorem 4.38, with the quasi-`R`-matrix comparison of the two coproducts): the class of the
right sequence projective `e(w) T^λ` at the loading of a tensor word `w` is the image of the
ordinary vector `barOrdinaryWord w` under `tensorCoproductEquiv`. -/
theorem rightTensorModuleEquiv_rightSequence_word (p : TensorWord I ℓ) :
    (η' (DirectSum.lof LP _ Kr p.content.toMultiset
      (K0.of (rightSequenceProj (G) (Seq.ofList _ p.blocks_weight) p.blocks_redOrdered))) :
        TensorSpace wt) = Θ (barOrdinaryWord p wt) := by
  rw [rightTensorModuleEquiv_rightSequence, tensorCoproductEquiv_ordinary, ← loadingVector_expand,
    ← tensorModuleEquiv_loading C hQ hR Λ wt hwt (expandDiv p.blocks) p.blocks_weight
      p.blocks_redOrdered, projectedSequenceClass_ordered]

variable [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ]

/-- **The class functional on ordinary word vectors** is the graded dimension of the right
module at the loading of the word (Webster, arXiv:1309.3796v3, Theorem 4.38 and
Corollary 6.10). -/
theorem classFunctional_tensorCoproductEquiv_barOrdinaryWord (ν : Multiset I) (N : GFin (𝒜 ν))
    (p : TensorWord I ℓ) (s : Seq (stendhalWeight ℓ ν)) (hs : List.ofFn s.1 = expandDiv p.blocks) :
    cf ν N (Θ (barOrdinaryWord p wt)) = ev (gdimPoly (idem N.grading
      (op (TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s
        (isRedOrdered_of_ofFn_eq_expandDiv s p hs)))))) := by
  have hp : p.content.toMultiset = ν := by
    have h₁ : ((List.ofFn s.1 : List _) : Multiset _) = stendhalWeight ℓ ν := by
      rw [← Fin.univ_val_map]
      exact s.2
    rw [hs, p.blocks_weight] at h₁
    exact Multiset.map_injective Sum.inl_injective (add_right_cancel h₁)
  subst hp
  obtain rfl : s = Seq.ofList _ p.blocks_weight :=
    Subtype.ext (List.ofFn_injective (hs.trans (Seq.ofFn_ofList _ _).symm))
  rw [← rightTensorModuleEquiv_rightSequence_word (Q := Q) C hQ hR Λ wt hwt p,
    classFunctional_rightSequence]

/-- The class functional vanishes on the ordinary vectors of words of other black content. -/
theorem classFunctional_tensorCoproductEquiv_barOrdinaryWord_of_ne (ν : Multiset I)
    (N : GFin (𝒜 ν)) (p : TensorWord I ℓ) (hp : p.content.toMultiset ≠ ν) :
    cf ν N (Θ (barOrdinaryWord p wt)) = 0 := by
  rw [← rightTensorModuleEquiv_rightSequence_word (Q := Q) C hQ hR Λ wt hwt p]
  exact classFunctional_lof_of_ne C hQ hR Λ wt hwt N _ hp

end ClassWord

section MiddleBlock

universe w
variable {I : Type} [DecidableEq I] {k : Type w} [Field k] {a m b : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (a + (m + (b + 1))) → I →₀ ℕ)
  (C : CartanDatum I) (hQ : IsRouquierQ C Q) (θ β γ : Multiset I)

local notation "G" => stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hQ)
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (m + (b + 1))))
  (stendhalWeight a θ)
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (m + (b + 1)) (β + γ))
local notation "α₁" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (b + 1)))
  (stendhalWeight m β)
local notation "δ₁" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd m))
  (stendhalWeight (b + 1) γ)

/-- **The middle factor `L̇` of the three-block standardization** from a finite graded right
module `N` over `T^{Λ₀}` (Webster's `L_μ` is a right module; arXiv:1309.3796v3, §5.2 and
Lemma 7.19 use `L̇`): the left module `Ṅ` for the reflection anti-involution, read over the
labels `λ_{a+1}…λ_{a+m}` of the middle block, which are `Λ₀` (`hΛ`). -/
def middleDotGFin (Λ₀ : Fin m → I →₀ ℕ) (hΛ : (Λ ∘ Fin.natAdd a) ∘ Fin.castAdd (b + 1) = Λ₀)
    (N : GFin (oppositeGrade (tensorProductGrade
      (stendhalGradingDatum Λ₀ hQ.gradingDatum (fun i => C.dot i i / 2) (dotDegree C hQ)) β))) :
    GFin (tensorProductGrade (cutPrefixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) β) :=
  relabelGFin hΛ _ _ (by subst hΛ; rintro (i | r) <;> rfl)
    (by subst hΛ; rintro (i | r) (j | s) <;> rfl)
    (N.dot (tensorReflection _ (stendhalGradingDatum_degΨ_symm C hQ Λ₀)))

theorem gdimPoly_idem_middleDotGFin (Λ₀ : Fin m → I →₀ ℕ)
    (hΛ : (Λ ∘ Fin.natAdd a) ∘ Fin.castAdd (b + 1) = Λ₀)
    (N : GFin (oppositeGrade (tensorProductGrade
      (stendhalGradingDatum Λ₀ hQ.gradingDatum (fun i => C.dot i i / 2) (dotDegree C hQ)) β)))
    (t : Seq (stendhalWeight m β)) (ht : IsRedOrdered t) :
    gdimPoly (idem (middleDotGFin Λ C hQ β Λ₀ hΛ N).grading
        (TensorProductAlgebra.mk Q ((Λ ∘ Fin.natAdd a) ∘ Fin.castAdd (b + 1)) β
          (StendhalAlgebra.e t ht))) =
      gdimPoly (idem N.grading (op (TensorProductAlgebra.mk Q Λ₀ β (StendhalAlgebra.e t ht)))) := by
  rw [middleDotGFin, gdimPoly_idem_relabelGFin]
  exact GFin.gdimPoly_idem_dot _ _ (tensorReflection_e _ _ t ht)

variable {Y' : Type*} [AddCommGroup Y'] {R : C.toLusztig.RootDatum Y'} [Finite I]
  (hR : R.IsXRegular) (wt : Fin (a + (m + (b + 1))) → Dom R)
local notation "L" => RatFunc ℚ
local notation "wtX" => fun j : Fin a => wt (Fin.castAdd (m + (b + 1)) j)
local notation "wtM" => fun j : Fin (m + (b + 1)) => wt (Fin.natAdd a j)
local notation "wtL" => fun j : Fin m => wt (Fin.natAdd a (Fin.castAdd (b + 1) j))
local notation "wtY" => fun j : Fin (b + 1) => wt (Fin.natAdd a (Fin.natAdd m j))

/-- **The class of `𝕊(X ⊠ L̇ ⊠ Y)` for a right module `N` in the middle** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.20). If the class functional of `N` (Webster's
Corollary 6.10 form of its class, on `V_{λ_{a+1}} ⊗ ⋯ ⊗ V_{λ_{a+m}}`) composed with the
comparison `tensorCoproductEquiv` of the two coproducts is the componentwise form against `c`
(`hcf`), and the word characters of `X` and `Y` are the forms against `x` and `y`, then the
word character of `𝕊(X ⊠ Ṅ ⊠ Y)` is the form against `tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))`.
The word character and the content vanishing of `Ṅ` are derived from `hcf`. -/
theorem blocksStandardization_middleDot_word_eq_orderedFactorwise (Λ₀ : Fin m → I →₀ ℕ)
    (hΛ : (Λ ∘ Fin.natAdd a) ∘ Fin.castAdd (b + 1) = Λ₀)
    [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ₀ ν)ᵐᵒᵖ]
    (N : GFin (oppositeGrade (tensorProductGrade
      (stendhalGradingDatum Λ₀ hQ.gradingDatum (fun i => C.dot i i / 2) (dotDegree C hQ)) β)))
    (hwtL : ∀ r i, (Λ₀ r i : ℤ) = ((wtL) r).1 (R.coroot i))
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ (G)) θ))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) γ))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtX) (c : TensorSpace wtL) (y : TensorSpace wtY)
    (hcf : ∀ z, classFunctional C hQ hR Λ₀ wtL hwtL β N (tensorCoproductEquiv hR wtL z) =
      TensorPairing.orderedFactorwise hR wtL c z)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (m + (b + 1)))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX))
    (hY : ∀ (p : TensorWord I (b + 1)) (t : Seq δ₁),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.natAdd m)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading
        (cutSuffixProjection Q (Λ ∘ Fin.natAdd a) γ (e t)))) =
        TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX) = 0)
    (hY0 : ∀ p : TensorWord I (b + 1), p.content.toMultiset ≠ γ →
      TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY) = 0)
    (w : TensorWord I (a + (m + (b + 1)))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (blocksStandardGFin hQ.klrSymm Λ (G) θ β γ X (middleDotGFin Λ C hQ β Λ₀ hΛ N) Y).grading
      (TensorProductAlgebra.mk Q Λ (θ + (β + γ)) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ (β + γ)) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wt ((tensorSplit wt).symm
        (x ⊗ₜ (tensorSplit wtM).symm (c ⊗ₜ y))) (barOrdinaryWord w wt) := by
  refine blocksStandardization_word_eq_orderedFactorwise Λ C hQ θ β γ hR wt X _ Y highest x c y
    hX ?_ hY hX0 ?_ hY0 w s ho hw
  · intro p t ht
    have hf : Function.Injective
        (Sum.map (id : I → I) (Fin.castAdd (b + 1) : Fin m → Fin (m + (b + 1)))) :=
      Sum.map_injective.mpr ⟨Function.injective_id, Fin.castAdd_injective _ _⟩
    obtain ⟨t₀, rfl⟩ := (Seq.map_bijective hf _).2 t
    have ht₀ : List.ofFn t₀.1 = expandDiv p.blocks := by
      rw [ofFn_map_val] at ht
      exact List.map_injective_iff.2 hf ht
    have ho₀ := isRedOrdered_of_ofFn_eq_expandDiv t₀ p ht₀
    rw [redSubfamilyProjection_e Q (Λ ∘ Fin.natAdd a) (Fin.castAdd (b + 1))
      (Fin.castAdd_injective m (b + 1)) β t₀ ho₀, gdimPoly_idem_middleDotGFin, ← hcf,
      classFunctional_tensorCoproductEquiv_barOrdinaryWord C hQ hR Λ₀ _ hwtL β N p t₀ ht₀]
  · intro p hp
    rw [← hcf]
    exact classFunctional_tensorCoproductEquiv_barOrdinaryWord_of_ne C hQ hR Λ₀ _ hwtL β N p hp

end MiddleBlock

end FirstWeight

end Categorification.Stendhal

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2 KLGamma
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance blocksCoevaluationInst : NeZero (RatFunc.X : RatFunc ℚ) := ⟨RatFunc.X_ne_zero⟩

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λc : I → ℕ)
  {Xw Yw : Type*} [AddCommGroup Xw] [AddCommGroup Yw] (RD : WeightDatum C Xw Yw)
  (highest : Xw) (hΛc : ∀ i, (Λc i : ℤ) = RD.pair (RD.iY i) highest)
  (hRD : (projectiveRootDatum RD).IsXRegular)
  {Kf H : Type*} [Field Kf] [ConditionallyCompleteLinearOrder Kf] [IsStrictOrderedRing Kf]
  [AddCommGroup H] [Module Kf H] (P : Matrix.Realization C.toLusztig.cartanMatrix Kf H)
  [FiniteDimensional Kf H] (weight : P.integralWeights)
  (hweight : P.IsDominantIntegral (weight : Dual Kf H))
  (match_weight : ∀ i, (weight : Dual Kf H) (P.coroot i) =
    (RD.pair.flip highest ((projectiveRootDatum RD).coroot i) : Kf))
  (red : List I)
  (hred : (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsReduced red.reverse)
  (hlong : ∀ i, (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).wordProd red.reverse) i)

set_option hygiene false in
local notation "dw₀" =>
  coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix) weight red
set_option hygiene false in
local notation "ν₀" => (expandDiv dw₀ : Multiset I)
set_option hygiene false in
local notation "Λ₀" => coevaluationLabels Λc RD highest ν₀

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))
  {a b : ℕ} (Λ : Fin (a + (2 + (b + 1))) → I →₀ ℕ) (θ γ : Multiset I)
  (wt : Fin (a + (2 + (b + 1))) → Dom R)

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm red hred hlong))
set_option hygiene false in
local notation "G" => stendhalGradingDatum Λ hP.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hP)
set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (b + 1))))
  (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (2 + (b + 1)) (ν₀ + γ))
set_option hygiene false in
local notation "δ₁" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd 2))
  (stendhalWeight (b + 1) γ)
set_option hygiene false in
local notation "wtX" => fun j : Fin a => wt (Fin.castAdd (2 + (b + 1)) j)
set_option hygiene false in
local notation "wtM" => fun j : Fin (2 + (b + 1)) => wt (Fin.natAdd a j)
set_option hygiene false in
local notation "wtL" => fun j : Fin 2 => wt (Fin.natAdd a (Fin.castAdd (b + 1) j))
set_option hygiene false in
local notation "wtY" => fun j : Fin (b + 1) => wt (Fin.natAdd a (Fin.natAdd 2 j))

include hΛc hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.20, class identity of
`S^{λ;μ,μ*}(S^κ ⊠ L_μ)`** (the step `[K(S^κ)] = (id ⊗ coev_μ ⊗ id)[S^κ]` of the proof, through
Lemma 7.19, at ordinary loadings, for the pair `(μ, μ*)` followed by `b + 1 ≥ 1` red strands).
Let `L_μ` be the head of the wrap projective of the coevaluation word of a reduced expression
of `w₀` (Lemma 7.3, `coevaluationHeadGFin`), used as the middle factor `L̇_μ` of the three-block
partial standardization over the red strands `λ_1…λ_a; μ, μ*; λ_{a+3}…` (`hΛ`, `hwt₀`, `hwt₁`).
If the word characters of `X` and `Y` are the componentwise forms against `x` and `y`, then the
word character of `𝕊(X ⊠ L̇_μ ⊠ Y)` is the componentwise form against
`tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))`: the class of `L_μ` enters as the vector `c` in the
slot of the pair. The class of `L_μ` is computed by Proposition 7.5
(`classFunctional_coevaluationHead_eq_quantumTrace_longest`).

**Route hypotheses.** `Φ`, `hΦ`, `hΦP` are those of Proposition 7.5 (convention point (a)); `c`
is a vector whose componentwise form represents the quantum trace through the comparison of
the two coproducts (`hcoev`): this is the two-factor transposition identity between `qtr_μ` and
`coev_μ` (the coevaluation vector with Webster's normalization), not proved here. -/
theorem blocksStandardization_coevaluationHead_word_eq_orderedFactorwise
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    (hΛ : (Λ ∘ Fin.natAdd a) ∘ Fin.castAdd (b + 1) = Λ₀)
    (hwtL : ∀ r i, ((Λ₀) r i : ℤ) = ((wtL) r).1 (R.coroot i))
    (hwt₀ : (wtL) 0 = μ) (hwt₁ : (wtL) 1 = dualWeight P μ weight hweight hm red hred hlong)
    (Φ : TensorSpace wtL ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs))
    (hΦ : ∀ (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (z : TensorSpace wtL),
      Φ (tensorRepresentation wtL u z) = u • Φ z)
    (hΦP : Φ (rightTensorModuleEquiv C hP hR (Λ₀) wtL hwtL (DirectSum.lof (LaurentPolynomial ℤ) _
        (rightTensorProjectiveGroup C hP (Λ₀)) (expandDiv dw₀)
        (K0.of (wrapProjective hP Λc RD highest dw₀)))) =
      TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight red ⊗ₜ
        IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ)
          (dualWeight P μ weight hweight hm red hred hlong).1))
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ (G)) θ))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) γ))
    (hhighest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtX) (c : TensorSpace wtL) (y : TensorSpace wtY)
    (hcoev : ∀ z, quantumTrace P hR μ weight hweight hm red hred hlong
        (Φ (tensorCoproductEquiv hR wtL z)) = TensorPairing.orderedFactorwise hR wtL c z)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (2 + (b + 1)))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX))
    (hY : ∀ (p : TensorWord I (b + 1)) (t : Seq δ₁),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.natAdd 2)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading
        (cutSuffixProjection Q (Λ ∘ Fin.natAdd a) γ (e t)))) =
        TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX) = 0)
    (hY0 : ∀ p : TensorWord I (b + 1), p.content.toMultiset ≠ γ →
      TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY) = 0)
    (w : TensorWord I (a + (2 + (b + 1)))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (blocksStandardGFin hP.klrSymm Λ (G) θ ν₀ γ X
        (middleDotGFin Λ C hP ν₀ (Λ₀) hΛ (coevaluationHeadGFin hP Λc RD highest dw₀)) Y).grading
      (TensorProductAlgebra.mk Q Λ (θ + (ν₀ + γ)) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ (ν₀ + γ)) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wt ((tensorSplit wt).symm
        (x ⊗ₜ (tensorSplit wtM).symm (c ⊗ₜ y))) (barOrdinaryWord w wt) := by
  have hcl := classFunctional_coevaluationHead_eq_quantumTrace_longest hP Λc RD highest hΛc hRD P
    weight hweight match_weight red hred hlong hR wtL hwtL μ hm hwt₀ hwt₁ Φ hΦ hΦP
  refine blocksStandardization_middleDot_word_eq_orderedFactorwise Λ C hP θ ν₀ γ hR wt (Λ₀) hΛ
    (coevaluationHeadGFin hP Λc RD highest dw₀) hwtL X Y hhighest x c y (fun z => ?_) hX hY hX0
    hY0 w s ho hw
  rw [hcl, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact hcoev z

end Categorification.Stendhal.CupCap
