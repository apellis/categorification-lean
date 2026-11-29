/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CutStandardWordCharacter
import Categorification.WeightedKLR.Rigidity.GradedBlocksStandardization
import Categorification.WeightedKLR.RedStrands.DoubleBoundary

/-!
# Word characters of the three-block partial standardization

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof
of Proposition 7.20 (with §5.1 and §4.7): the class of the three-block partial standardization
`𝕊^{λ_1…λ_a; λ_{a+1}…λ_{a+m}; λ_{a+m+1}…}(X ⊠ L ⊠ Y)` (for `m = 2`, the block `(μ, μ*)` of
`S^{λ;μ,μ*}(S^κ ⊠ L_μ)`, Lemma 7.19) is computed from the classes of `X`, `L` and `Y`: when the
word characters of the three factors are the componentwise forms against vectors `x`, `c` and
`y`, the word character of `𝕊(X ⊠ L ⊠ Y)` is the componentwise form against the iterated split
`tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))`, i.e. the pure tensor with `c` in the middle slot
(`blocksStandardization_word_eq_orderedFactorwise`). The three-block module is the nested cut
standardization `𝕊^{A; BC}(X ⊠ 𝕊^{B; C}(L ⊠ Y))` (`blocksStandardGFin`), and the proof applies the
two-block word character (`cutStandardization_word_eq_orderedFactorwise_of_degΨ_eq`) twice:
first at the inner cut, whose grading is the restriction of Webster's grading, then at the
outer cut. The content vanishing hypothesis of the outer step comes from the mask expansion
(`factorTensorTest_tensorSplit_barOrdinaryWord_eq_zero`).

The last block has `b + 1 ≥ 1` red strands; when the pair `(μ, μ*)` is the last block the
three-block module is the two-block one and `cutStandardization_word_eq_orderedFactorwise`
applies directly.

## Main results

* `content_cutLeft_add_cutRight`: the two parts of a mask have the black content of the word.
* `factorTensorTest_tensorSplit_barOrdinaryWord_eq_zero`: content vanishing on the split.
* `TensorPairing.orderedFactorwise_tensorSplit₃_right`: the three-block form, right-associated.
* `blocksStandardization_word_eq_orderedFactorwise`,
  `blocksStandardization_word_eq_factorTensorTest`.
-/

noncomputable section

namespace Categorification.Stendhal.TensorPairing

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF FirstWeight
open scoped TensorProduct

local notation "𝕂" => RatFunc ℚ
local notation "q" => (RatFunc.X : 𝕂)
private local instance blocksFormNeZero : NeZero q := ⟨RatFunc.X_ne_zero⟩
variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y} [Finite I] (hR : R.IsXRegular)

/-- **The three-block form, right-associated**: for blocks `λ_1…λ_a; λ_{a+1}…λ_{a+m};
λ_{a+m+1}…λ_{a+m+b}` split first at the outer cut, the componentwise form against
`tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))` is the product of the forms against `x`, `c` and `y`
on the iterated split of the second argument (`orderedFactorwise_tensorSplit₃` with the other
bracketing). -/
theorem orderedFactorwise_tensorSplit₃_right {a m b : ℕ} (wt : Fin (a + (m + b)) → Dom R)
    (x : TensorSpace (fun i : Fin a => wt (Fin.castAdd (m + b) i)))
    (c : TensorSpace (fun i : Fin m => wt (Fin.natAdd a (Fin.castAdd b i))))
    (y : TensorSpace (fun i : Fin b => wt (Fin.natAdd a (Fin.natAdd m i))))
    (z : TensorSpace wt) :
    orderedFactorwise hR wt ((tensorSplit wt).symm (x ⊗ₜ
        (tensorSplit (fun i : Fin (m + b) => wt (Fin.natAdd a i))).symm (c ⊗ₜ y))) z =
      factorTensorTest (fun _ : Unit => orderedFactorwise hR _ x)
        (fun _ : Unit => factorTensorTest (fun _ : Unit => orderedFactorwise hR _ c)
          (fun _ : Unit => orderedFactorwise hR _ y) () ()) () ()
        (TensorProduct.map LinearMap.id
          (tensorSplit (fun i : Fin (m + b) => wt (Fin.natAdd a i))).toLinearMap
          (tensorSplit wt z)) := by
  rw [orderedFactorwise_tensorSplit_symm]
  induction tensorSplit wt z using TensorProduct.inductionOn with
  | tmul u v =>
    rw [factorTensorTest_tmul, TensorProduct.map_tmul, factorTensorTest_tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe, orderedFactorwise_tensorSplit_symm]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

end Categorification.Stendhal.TensorPairing

namespace Categorification.Stendhal.FirstWeight

open KLR KLRAlgebra Categorification.Graded QuantumGroup KL2 LieLean LieLean.QuantumGroup
open LieLean.QuantumGroup.GrandLoop LusztigF
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Content

variable {I : Type*} [DecidableEq I] {a : ℕ}

/-- **The parts of a mask have the content of the word**: for a word with one strand per black
block, the black content of the first part `cutPrefix ++ cutLeft` plus that of the second part
`cutRight` is the black content of the word. -/
theorem content_cutLeft_add_cutRight : ∀ (b : ℕ) (w : TensorWord I (a + b)), w.HasUnitBlacks →
    ∀ bs : List Bool,
      (appendOrdinaryBlack (cutPrefix b w) (cutLeft b w bs)).content.toMultiset +
        (cutRight b w bs).content.toMultiset = w.content.toMultiset
  | 0, w, _, bs => by
    simp [cutPrefix, cutLeft, cutRight, appendOrdinaryBlack, TensorWord.content]
  | b + 1, .red w, hw, bs => by
    rw [cutPrefix, cutLeft, cutRight]
    exact content_cutLeft_add_cutRight b w hw bs.dropLast
  | b + 1, .black w i n, hw, bs => by
    obtain ⟨rfl, hw⟩ := hw
    have ih := content_cutLeft_add_cutRight (b + 1) w hw bs.dropLast
    rw [cutPrefix, cutLeft, cutRight]
    change _ = (w.content + Finsupp.single i 1).toMultiset
    rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, ← ih]
    split_ifs
    · change _ + ((cutRight (b + 1) w bs.dropLast).content + Finsupp.single i 1).toMultiset = _
      rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, add_assoc]
    · rw [content_appendOrdinaryBlack, content_appendOrdinaryBlack, ← Multiset.coe_add,
        Multiset.coe_singleton]
      abel

end Content

section Vanishing

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y}

local notation "L" => RatFunc ℚ
private local instance blocksWordNeZero : NeZero (RatFunc.X : L) := ⟨RatFunc.X_ne_zero⟩

/-- **Content vanishing on the split**: if `f` and `g` vanish on the ordinary vectors of words
of black content other than `θ` and `β`, then `f ⊗ g` vanishes on the split of the ordinary
vector of every word of black content other than `θ + β`. -/
theorem factorTensorTest_tensorSplit_barOrdinaryWord_eq_zero {a b : ℕ}
    (wt : Fin (a + b) → Dom R) (θ β : Multiset I)
    (f : TensorSpace (fun j : Fin a => wt (Fin.castAdd b j)) →ₗ[L] L)
    (g : TensorSpace (fun j : Fin b => wt (Fin.natAdd a j)) →ₗ[L] L)
    (hf : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ → f (barOrdinaryWord p _) = 0)
    (hg : ∀ p : TensorWord I b, p.content.toMultiset ≠ β → g (barOrdinaryWord p _) = 0)
    (w : TensorWord I (a + b)) (hw : w.content.toMultiset ≠ θ + β) :
    factorTensorTest (fun _ : Unit => f) (fun _ : Unit => g) () ()
      (tensorSplit wt (barOrdinaryWord w wt)) = 0 := by
  rw [← w.barOrdinaryWord_unitBlacks wt,
    tensorSplit_barOrdinaryWord b _ w.unitBlacks_hasUnitBlacks wt, map_bitSum]
  refine Finset.sum_eq_zero fun c _ => ?_
  unfold cutTerm
  dsimp only
  split_ifs
  · rw [LinearMap.map_smul, factorTensorTest_tmul, smul_eq_mul]
    have hc := content_cutLeft_add_cutRight b _ w.unitBlacks_hasUnitBlacks (List.ofFn c)
    rw [w.content_unitBlacks] at hc
    by_cases h₁ : (appendOrdinaryBlack (cutPrefix b w.unitBlacks)
        (cutLeft b w.unitBlacks (List.ofFn c))).content.toMultiset = θ
    · rw [hg, mul_zero, mul_zero]
      intro h₂
      exact hw (by rw [← hc, h₁, h₂])
    · rw [hf _ h₁, zero_mul, mul_zero]
  · exact map_zero _

end Vanishing

section Loadings

variable {J : Type*}

theorem ofFn_cast_val {μ μ' : Multiset J} (h : μ = μ') (s : Seq μ) :
    List.ofFn (Seq.cast h s).1 = List.ofFn s.1 := by
  subst h
  rfl

theorem ofFn_map_val {J' : Type*} (f : J → J') {μ : Multiset J} (s : Seq μ) :
    List.ofFn (Seq.map f s).1 = (List.ofFn s.1).map f := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp [Seq.map]

/-- A loading whose labels are those of the loading of a tensor word is red-ordered. -/
theorem isRedOrdered_of_ofFn_eq_expandDiv {ℓ : ℕ} {μ : Multiset (J ⊕ Fin ℓ)} (s : Seq μ)
    (w : TensorWord J ℓ) (hs : List.ofFn s.1 = expandDiv w.blocks) : IsRedOrdered s := by
  rw [← DoubleBoundary.pairwise_red_iff]
  have h := (DoubleBoundary.pairwise_red_iff _).2 w.blocks_redOrdered
  rwa [Seq.ofFn_ofList, ← hs] at h

end Loadings

section Blocks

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

variable {Y' : Type*} [AddCommGroup Y'] {R : C.toLusztig.RootDatum Y'} [Finite I]
  (hR : R.IsXRegular) (wt : Fin (a + (m + (b + 1))) → Dom R)
local notation "L" => RatFunc ℚ
local notation "wtX" => fun j : Fin a => wt (Fin.castAdd (m + (b + 1)) j)
local notation "wtM" => fun j : Fin (m + (b + 1)) => wt (Fin.natAdd a j)
local notation "wtL" => fun j : Fin m => wt (Fin.natAdd a (Fin.castAdd (b + 1) j))
local notation "wtY" => fun j : Fin (b + 1) => wt (Fin.natAdd a (Fin.natAdd m j))

/-- **The word character of the three-block partial standardization** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.20, with §5.1 and §4.7). Let `X`, `L` and `Y` be
finite graded modules over the algebras of the blocks `λ_1…λ_a`, `λ_{a+1}…λ_{a+m}` and
`λ_{a+m+1}…λ_{a+m+b+1}` (with the gradings restricted from Webster's grading `G`). If their
graded dimensions at the ordinary loadings of tensor words are the componentwise forms against
vectors `x`, `c` and `y` (evaluated at `q`), each vanishing on words of other black content,
then the graded dimension of `𝕊(X ⊠ L ⊠ Y)` at the ordinary loading of every tensor word `w` is
the componentwise form against `tensorSplit⁻¹ (x ⊗ tensorSplit⁻¹ (c ⊗ y))`. -/
theorem blocksStandardization_word_eq_orderedFactorwise
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ (G)) θ))
    (Lm : GFin (tensorProductGrade
      (cutPrefixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) β))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) γ))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtX) (c : TensorSpace wtL) (y : TensorSpace wtY)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (m + (b + 1)))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX))
    (hL : ∀ (p : TensorWord I m) (t : Seq α₁),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem Lm.grading
        (cutPrefixProjection Q (Λ ∘ Fin.natAdd a) β (e t)))) =
        TensorPairing.orderedFactorwise hR wtL c (barOrdinaryWord p wtL))
    (hY : ∀ (p : TensorWord I (b + 1)) (t : Seq δ₁),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.natAdd m)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading
        (cutSuffixProjection Q (Λ ∘ Fin.natAdd a) γ (e t)))) =
        TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX) = 0)
    (hL0 : ∀ p : TensorWord I m, p.content.toMultiset ≠ β →
      TensorPairing.orderedFactorwise hR wtL c (barOrdinaryWord p wtL) = 0)
    (hY0 : ∀ p : TensorWord I (b + 1), p.content.toMultiset ≠ γ →
      TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY) = 0)
    (w : TensorWord I (a + (m + (b + 1)))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (blocksStandardGFin hQ.klrSymm Λ (G) θ β γ X Lm Y).grading
      (TensorProductAlgebra.mk Q Λ (θ + (β + γ)) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ (β + γ)) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      TensorPairing.orderedFactorwise hR wt ((tensorSplit wt).symm
        (x ⊗ₜ (tensorSplit wtM).symm (c ⊗ₜ y))) (barOrdinaryWord w wt) := by
  have hf : Function.Injective
      (Sum.map (id : I → I) (Fin.natAdd a : Fin (m + (b + 1)) → Fin (a + (m + (b + 1))))) :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.natAdd_injective _ a⟩
  -- the word character of the inner standardization `𝕊(L ⊠ Y)`
  have hInner : ∀ (p : TensorWord I (m + (b + 1))) (t : Seq δ),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.natAdd a)) →
      integralLaurentEval (gdimPoly (Graded.idem
        (cutStandardGFin (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G)) β γ hQ.klrSymm
          (Lm.extTensor Y)).grading (cutSuffixProjection Q Λ (β + γ) (e t)))) =
        TensorPairing.orderedFactorwise hR wtM ((tensorSplit wtM).symm (c ⊗ₜ y))
          (barOrdinaryWord p wtM) := by
    intro p t ht
    obtain ⟨t₀, rfl⟩ := (Seq.map_bijective hf _).2 t
    have ht₀ : List.ofFn t₀.1 = expandDiv p.blocks := by
      rw [ofFn_map_val] at ht
      exact List.map_injective_iff.2 hf ht
    have ho₀ := isRedOrdered_of_ofFn_eq_expandDiv t₀ p ht₀
    rw [cutSuffixProjection_e_map_ordered (Q := Q) Λ (β + γ) t₀ ho₀]
    obtain ⟨s₁, rfl⟩ : ∃ s₁, Seq.cast (cutInputWeights_add β γ) s₁ = t₀ :=
      ⟨_, Seq.cast_cast_symm _ t₀⟩
    have ho₁ := (isRedOrdered_cast_iff _ s₁).mp ho₀
    exact cutStandardization_word_eq_orderedFactorwise_of_degΨ_eq (Λ ∘ Fin.natAdd a) C hQ β γ
      wtM hR (cutSuffixGrading Λ (G)) (fun _ x => by cases x <;> rfl) Lm Y
      (fun j i => highest _ i) c y hL hY hL0 hY0 p s₁ ho₁ (by rw [← ht₀, ofFn_cast_val])
  have hInner0 : ∀ p : TensorWord I (m + (b + 1)), p.content.toMultiset ≠ β + γ →
      TensorPairing.orderedFactorwise hR wtM ((tensorSplit wtM).symm (c ⊗ₜ y))
        (barOrdinaryWord p wtM) = 0 := by
    intro p hp
    rw [TensorPairing.orderedFactorwise_tensorSplit_symm]
    exact factorTensorTest_tensorSplit_barOrdinaryWord_eq_zero wtM β γ _ _ hL0 hY0 p hp
  exact cutStandardization_word_eq_orderedFactorwise (b := m + b) Λ C hQ θ (β + γ) wt hR X
    (cutStandardGFin (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G)) β γ hQ.klrSymm (Lm.extTensor Y))
    highest x _ hX hInner hX0 hInner0 w s ho hw

/-- **The class of the three-block partial standardization as a product** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.20): under the hypotheses of
`blocksStandardization_word_eq_orderedFactorwise`, the graded dimension of `𝕊(X ⊠ L ⊠ Y)` at
the ordinary loading of `w` is the product of the forms against `x`, `c` and `y` on the
iterated split of the ordinary vector of `w`; for `m = 2` and `c` the vector of `[L_μ]` this is
the pure tensor `x ⊗ c ⊗ y` with `c` in the slot of the pair `(μ, μ*)`. -/
theorem blocksStandardization_word_eq_factorTensorTest
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ (G)) θ))
    (Lm : GFin (tensorProductGrade
      (cutPrefixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) β))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ (G))) γ))
    (highest : ∀ j i, (wt j).1 (R.coroot i) = (Λ j i : ℤ))
    (x : TensorSpace wtX) (c : TensorSpace wtL) (y : TensorSpace wtY)
    (hX : ∀ (p : TensorWord I a) (t : Seq α),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (m + (b + 1)))) →
      integralLaurentEval (gdimPoly (Graded.idem X.grading (cutPrefixProjection Q Λ θ (e t)))) =
        TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX))
    (hL : ∀ (p : TensorWord I m) (t : Seq α₁),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.castAdd (b + 1))) →
      integralLaurentEval (gdimPoly (Graded.idem Lm.grading
        (cutPrefixProjection Q (Λ ∘ Fin.natAdd a) β (e t)))) =
        TensorPairing.orderedFactorwise hR wtL c (barOrdinaryWord p wtL))
    (hY : ∀ (p : TensorWord I (b + 1)) (t : Seq δ₁),
      List.ofFn t.1 = (expandDiv p.blocks).map (Sum.map id (Fin.natAdd m)) →
      integralLaurentEval (gdimPoly (Graded.idem Y.grading
        (cutSuffixProjection Q (Λ ∘ Fin.natAdd a) γ (e t)))) =
        TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY))
    (hX0 : ∀ p : TensorWord I a, p.content.toMultiset ≠ θ →
      TensorPairing.orderedFactorwise hR wtX x (barOrdinaryWord p wtX) = 0)
    (hL0 : ∀ p : TensorWord I m, p.content.toMultiset ≠ β →
      TensorPairing.orderedFactorwise hR wtL c (barOrdinaryWord p wtL) = 0)
    (hY0 : ∀ p : TensorWord I (b + 1), p.content.toMultiset ≠ γ →
      TensorPairing.orderedFactorwise hR wtY y (barOrdinaryWord p wtY) = 0)
    (w : TensorWord I (a + (m + (b + 1)))) (s : Seq (α + δ)) (ho : IsRedOrdered s)
    (hw : List.ofFn s.1 = expandDiv w.blocks) :
    integralLaurentEval (gdimPoly (Graded.idem
      (blocksStandardGFin hQ.klrSymm Λ (G) θ β γ X Lm Y).grading
      (TensorProductAlgebra.mk Q Λ (θ + (β + γ)) (StendhalAlgebra.e
        (Seq.cast (cutInputWeights_add θ (β + γ)) s) ((isRedOrdered_cast_iff _ s).mpr ho))))) =
      factorTensorTest (fun _ : Unit => TensorPairing.orderedFactorwise hR wtX x)
        (fun _ : Unit => factorTensorTest
          (fun _ : Unit => TensorPairing.orderedFactorwise hR wtL c)
          (fun _ : Unit => TensorPairing.orderedFactorwise hR wtY y) () ()) () ()
        (TensorProduct.map LinearMap.id (tensorSplit wtM).toLinearMap
          (tensorSplit wt (barOrdinaryWord w wt))) :=
  (blocksStandardization_word_eq_orderedFactorwise Λ C hQ θ β γ hR wt X Lm Y highest x c y
    hX hL hY hX0 hL0 hY0 w s ho hw).trans
    (TensorPairing.orderedFactorwise_tensorSplit₃_right hR wt x c y _)

end Blocks

end Categorification.Stendhal.FirstWeight
