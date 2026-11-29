/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedStandardResolution
import Categorification.WeightedKLR.Rigidity.RigidityExtLoadingWord
import Categorification.Algebra.Graded.InductionAlongSum

/-!
# The terms of the graded resolution of Proposition 7.6

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.1,
Proposition 7.6, graded form. The term of homological degree `n` of the graded resolution
`gradedStdResolution w t` of `S(T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w))` is a direct sum of shifted graded
projectives `T^λ e(s){a}`, one for each pair `(word of s, a)` of `gradedTermWords t w n`
(`gLoadingSum_gradedStdResolution`). A letter `j` of `w` that moves left of the last red strand
contributes the shift `lastIndShift j β` of the graded sequence (7.25), for `β` the weight of the
letters after it; these shifts add up to Webster's `χ_T`.

## Main definitions

* `GLoadingSum M L` : `M` is a direct sum of the shifted graded projectives listed by `L`.
* `gradedTermWords t w n` : the words and shifts of the terms.
* `gLoadingSum_gradedStdResolution` : the terms of the graded resolution.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ))

local notation "Si" j => (Singleton.singleton j : Multiset I)

/-! ### Graded loading sums -/

/-- `M` is a direct sum of shifted graded projectives `T^λ e(s){a}`, one for each pair
`(s.word, a)` in `L` (with multiplicity). -/
inductive GLoadingSum {ν : Multiset I} [Module.Finite k (TensorProductAlgebra k Q Λ ν)] :
    GFin (tensorProductGrade G ν) → Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ) → Prop
  | zero (M : GFin (tensorProductGrade G ν)) [Subsingleton M.carrier] : GLoadingSum M 0
  | single (s : Seq (stendhalWeight (ℓ + 1) ν)) (hs : IsRedOrdered s) (a : ℤ) :
      GLoadingSum ((sequenceProj G s hs).toGFin.shift a) {(s.word, a)}
  | prod {M N : GFin (tensorProductGrade G ν)} {L L' : Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)} :
      GLoadingSum M L → GLoadingSum N L' → GLoadingSum (M.prod N) (L + L')
  | iso {M N : GFin (tensorProductGrade G ν)} {L : Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)} :
      M.Iso N → GLoadingSum N L → GLoadingSum M L

namespace GLoadingSum

variable {Λ G} {ν : Multiset I} [Module.Finite k (TensorProductAlgebra k Q Λ ν)]

/-- Shifting a graded loading sum shifts every summand. -/
theorem shift {M : GFin (tensorProductGrade G ν)} {L : Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)}
    (h : GLoadingSum Λ G M L) (a : ℤ) :
    GLoadingSum Λ G (M.shift a) (L.map fun p => (p.1, p.2 + a)) := by
  induction h with
  | zero M =>
    have : Subsingleton (M.shift a).carrier := ‹Subsingleton M.carrier›
    exact zero _
  | single s hs b =>
    rw [Multiset.map_singleton]
    exact iso (GMod.shiftShiftIso _ b a) (single s hs (b + a))
  | prod _ _ ih ih' =>
    rw [Multiset.map_add]
    exact iso (GMod.prodShiftIso _ _ a) (prod ih ih')
  | iso e _ ih => exact iso (e.shiftIso a) ih

/-- Restriction along an isomorphism `T^λ_ν ≅ T^λ_{ν'}` that preserves degrees and takes each
loading idempotent to a loading idempotent with the same word. -/
theorem restrict {ν' : Multiset I} [Module.Finite k (TensorProductAlgebra k Q Λ ν')]
    (σ : TensorProductAlgebra k Q Λ ν ≃ₐ[k] TensorProductAlgebra k Q Λ ν')
    (hσ : ∀ ⦃d : ℤ⦄ ⦃a⦄, a ∈ tensorProductGrade G ν' d → σ.symm a ∈ tensorProductGrade G ν d)
    (hσ' : ∀ ⦃d : ℤ⦄ ⦃a⦄, a ∈ tensorProductGrade G ν d → σ a ∈ tensorProductGrade G ν' d)
    (he : ∀ (s : Seq (stendhalWeight (ℓ + 1) ν)) (hs : IsRedOrdered s),
      ∃ (s' : Seq (stendhalWeight (ℓ + 1) ν')) (hs' : IsRedOrdered s'), s'.word = s.word ∧
        σ (TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s hs)) =
          TensorProductAlgebra.mk Q Λ ν' (StendhalAlgebra.e s' hs'))
    {M : GFin (tensorProductGrade G ν)} {L : Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)}
    (h : GLoadingSum Λ G M L) : GLoadingSum Λ G (GFin.restrict σ hσ M) L := by
  induction h with
  | zero M =>
    have : Subsingleton (GFin.restrict σ hσ M).carrier := ‹Subsingleton M.carrier›
    exact zero _
  | single s hs a =>
    obtain ⟨s', hs', hw, he'⟩ := he s hs
    rw [← hw]
    exact iso ((GFin.restrictShiftIso σ hσ _ a).trans
      ((GFin.restrictOfIdempotentIso σ hσ hσ' _ _ he' _ _).shiftIso a))
      (single s' hs' a)
  | prod _ _ ih ih' => exact iso (GFin.restrictProdIso σ hσ _ _) (prod ih ih')
  | iso e _ ih => exact iso (e.restrict σ hσ) ih

/-- Restriction along `T^λ_ν ≅ T^λ_{ν'}` for `ν = ν'`. -/
theorem restrictCast {ν' : Multiset I} [Module.Finite k (TensorProductAlgebra k Q Λ ν')]
    (hν : ν = ν') (hσ : ∀ ⦃d : ℤ⦄ ⦃a⦄, a ∈ tensorProductGrade G ν' d →
      (castTensorProductAlgebra Q Λ hν).symm a ∈ tensorProductGrade G ν d)
    {M : GFin (tensorProductGrade G ν)} {L : Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)}
    (h : GLoadingSum Λ G M L) :
    GLoadingSum Λ G (GFin.restrict (castTensorProductAlgebra Q Λ hν) hσ M) L :=
  h.restrict _ hσ (fun _ _ ha => castTensorProductAlgebra_mem_grade G hν ha) fun s hs => by
    obtain ⟨s', hs', hss, he⟩ := exists_castTensorProductAlgebra_e (Q := Q) (Λ' := Λ) hν s hs
    exact ⟨s', hs', by rw [hss, Seq.word_cast], he⟩

/-- Restriction along `T^λ_{ν'} ≅ T^λ_ν` for `ν = ν'`. -/
theorem restrictCastSymm {ν' : Multiset I} [Module.Finite k (TensorProductAlgebra k Q Λ ν')]
    (hν : ν' = ν) (hσ : ∀ ⦃d : ℤ⦄ ⦃a⦄, a ∈ tensorProductGrade G ν' d →
      (castTensorProductAlgebra Q Λ hν).symm.symm a ∈ tensorProductGrade G ν d)
    {M : GFin (tensorProductGrade G ν)} {L : Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)}
    (h : GLoadingSum Λ G M L) :
    GLoadingSum Λ G (GFin.restrict (castTensorProductAlgebra Q Λ hν).symm hσ M) L :=
  h.restrict _ hσ (fun _ _ ha => castTensorProductAlgebra_symm_mem_grade G hν ha) fun s hs => by
    obtain ⟨s', hs', hss, he⟩ := exists_castTensorProductAlgebra_e (Q := Q) (Λ' := Λ) hν.symm s hs
    refine ⟨s', hs', by rw [hss, Seq.word_cast], ?_⟩
    rw [castTensorProductAlgebra_symm']
    exact he

omit [Module.Finite k (TensorProductAlgebra k Q Λ ν)] in
theorem subsingleton_blackInd (j : I) [Module.Finite k (TensorProductAlgebra k Q Λ ((Si j) + ν))]
    (M : GFin (tensorProductGrade G ν)) [Subsingleton M.carrier] :
    Subsingleton (blackIndGFin Λ G j ν M).carrier := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ x : (blackIndGFin Λ G j ν M).carrier, x = 0 := fun x => by
    refine Ind.induction_on (motive := fun x => x = 0) x rfl (fun z n => ?_)
      (fun s t hs ht => by rw [hs, ht, add_zero])
    rw [Subsingleton.elim n 0]
    exact Ind.tmul_zero z
  rw [h0 x, h0 y]

/-- Black induction `Fⱼ` of a graded loading sum appends `j` to every word, with no shift. -/
theorem blackInd (j : I) [Module.Finite k (TensorProductAlgebra k Q Λ ((Si j) + ν))]
    {M : GFin (tensorProductGrade G ν)} {L : Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)}
    (h : GLoadingSum Λ G M L) :
    GLoadingSum Λ G (blackIndGFin Λ G j ν M) (L.map fun p => (p.1 ++ [Sum.inl j], p.2)) := by
  induction h with
  | zero M =>
    have := subsingleton_blackInd j M
    exact zero _
  | single s hs a =>
    rw [Multiset.map_singleton, ← seqWord_appendBlackLoading]
    exact iso ((GFin.indAlongShiftIso (𝒜 := tensorProductGrade G ν)
      (ℬ := tensorProductGrade G ((Si j) + ν))
      (φ := NonUnitalRingHomClass.toNonUnitalRingHom (appendBlack Q Λ j ν))
      (hk := fun c t => map_smul (appendBlack Q Λ j ν) c t)
      (hφ := fun hx => appendBlack_mem_grade Q Λ j ν G hx) _ a).trans
      ((blackIndSequenceProjIso Λ G j ν s hs).shiftIso a))
      (single _ _ a)
  | prod _ _ ih ih' =>
    rw [Multiset.map_add]
    exact iso (GFin.indAlongProdIso (𝒜 := tensorProductGrade G ν)
      (ℬ := tensorProductGrade G ((Si j) + ν))
      (φ := NonUnitalRingHomClass.toNonUnitalRingHom (appendBlack Q Λ j ν))
      (hk := fun c t => map_smul (appendBlack Q Λ j ν) c t)
      (hφ := fun hx => appendBlack_mem_grade Q Λ j ν G hx) _ _) (prod ih ih')
  | iso e _ ih =>
    exact iso (GFin.Iso.indAlong (hφ := fun hx => appendBlack_mem_grade Q Λ j ν G hx) e) ih

end GLoadingSum

/-! ### The terms of the graded resolution -/

/-- The words and shifts of the terms of homological degree `n` of the graded resolution of
`S(T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w))`, where `t` has word `t`: for `w = []` the word `t λ_ℓ` with shift
`0` in degree `0`; for `w = j :: w'`, those of degree `n` for `w'` with `j` appended, and those of
degree `n - 1` for `w'` with `t` replaced by `t j` and the shift raised by
`lastIndShift j (wt w')`, the shift of the graded sequence (7.25). Forgetting the shifts gives
`termWords`. -/
def gradedTermWords (t : List (I ⊕ Fin (ℓ + 1))) :
    List I → ℕ → Multiset (List (I ⊕ Fin (ℓ + 1)) × ℤ)
  | [], 0 => {(t ++ [Sum.inr (Fin.last ℓ)], 0)}
  | [], _ + 1 => 0
  | j :: w, 0 => (gradedTermWords t w 0).map fun p => (p.1 ++ [Sum.inl j], p.2)
  | j :: w, n + 1 =>
      (gradedTermWords t w (n + 1)).map (fun p => (p.1 ++ [Sum.inl j], p.2)) +
        (gradedTermWords (t ++ [Sum.inl j]) w n).map
          fun p => (p.1, p.2 + lastIndShift Λ G j (wordWt w 0))

variable (hQ : KLRSymm Q) [hR : Fact (∃ C : QuantumGroup.CartanDatum I, IsRouquierQ C Q)]

local instance instFiniteTensorOfFact' {m : ℕ} (Λ' : Fin m → I →₀ ℕ) (ν : Multiset I) :
    Module.Finite k (TensorProductAlgebra k Q Λ' ν) :=
  hR.out.elim fun _ h => tensorProductAlgebra_finite Λ' ν h

local instance instFiniteCycOfFact' (β : Multiset I) :
    Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) β) :=
  hR.out.elim fun _ h => cycKLR_module_finite_of_rouquier Λ h β

variable (hsymm : ∀ a b, G.degΨ a b = G.degΨ b a) (hall : AllFiniteDeltaInjective Q Λ hQ)

/-- **The terms of the graded resolution of Proposition 7.6** (Webster, arXiv:1309.3796v3,
§7.1): in homological degree `n`, the graded resolution of `S(T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w))` is a
direct sum of shifted graded projectives `T^λ e(s){a}`, one for each pair `(s.word, a)` of
`gradedTermWords t w n`. -/
theorem gLoadingSum_gradedStdResolution : ∀ (w : List I) {θ : Multiset I}
    (t : Seq (stendhalWeight ℓ θ)) (ht : IsRedOrdered t) (n : ℕ),
    GLoadingSum Λ G ((gradedStdResolution Λ G hQ hsymm hall w t ht).2.term n)
      (gradedTermWords Λ G (t.word.map (addRedColor ℓ)) w n)
  | [], θ, t, ht, 0 => by
    have h := GLoadingSum.single (G := G) (baseLoading t) (baseLoading_ordered t ht) 0
    rw [seqWord_appendRedLoading, Seq.word_cast] at h
    exact GLoadingSum.iso (GMod.shiftZeroIso _).symm h
  | [], θ, t, ht, n + 1 => by
    have : Subsingleton ((gradedStdResolution Λ G hQ hsymm hall [] t ht).2.term (n + 1)).carrier :=
      ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
    exact GLoadingSum.zero _
  | j :: w, θ, t, ht, 0 => by
    have h := ((gLoadingSum_gradedStdResolution w t ht 0).blackInd j).restrictCast
      (lastInd_blackWeight j θ (wordWt w 0))
      (fun _ _ ha => castTensorProductAlgebra_symm_mem_grade G _ ha)
    exact h
  | j :: w, θ, t, ht, n + 1 => by
    have h₁ := (gLoadingSum_gradedStdResolution w t ht (n + 1)).blackInd j
    have h₂ := ((gLoadingSum_gradedStdResolution w (appendBlackLoading j θ t)
      (appendBlackLoading_ordered j θ t ht) n).restrictCastSymm
      (firstInd_blackWeight j θ (wordWt w 0))
      (fun _ _ ha => castTensorProductAlgebra_mem_grade G _ ha)).shift
      (lastIndShift Λ G j (wordWt w 0))
    rw [seqWord_appendBlackLoading, List.map_append] at h₂
    exact (h₁.prod h₂).restrictCast (lastInd_blackWeight j θ (wordWt w 0))
      (fun _ _ ha => castTensorProductAlgebra_symm_mem_grade G _ ha)

end Categorification.Stendhal
