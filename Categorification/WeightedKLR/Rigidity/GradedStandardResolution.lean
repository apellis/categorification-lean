/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.GradedLastIndShortExact
import Categorification.WeightedKLR.RedStrands.GradedLoadingInduction
import Categorification.WeightedKLR.RedStrands.BlackInductionExact
import Categorification.WeightedKLR.RedStrands.ParabolicStandardFiniteFiltration
import Categorification.WeightedKLR.RedStrands.Prop55DimensionFirstFactor
import Categorification.WeightedKLR.RedStrands.TensorFinite
import Categorification.Algebra.Graded.InductionAlongResolution
import Categorification.Algebra.Graded.UpResolutionRestrict
import Categorification.Algebra.Graded.UpResolutionProjDim

/-!
# The graded projective resolution of Proposition 7.6

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.1,
Proposition 7.6, graded form. For a red-ordered loading `t` of the first `ℓ` red strands and a
black word `w`, the graded standardization `S(T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w))` has a graded
projective up-resolution, built by induction on `w`: for `w = j :: w'` it is the cone of the
graded sequence (7.25), `0 → S(₁Fⱼ N){a} → Fⱼ S(N) → S(₂Fⱼ N) → 0`, with
`N = T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w')`, from the resolutions of `S(T^{λ'} e(t j) ⊠ R^{λ_ℓ} e(w'))`
and of `S(N)`.

The construction assumes, as the ungraded one (`stdResolution`), injectivity of `δ₁` for all
finite-dimensional factor modules (`AllFiniteDeltaInjective`, a route hypothesis), and a
grading datum whose crossing degrees are symmetric (`degΨ a b = degΨ b a`), as the graded
sequence (7.25) does.

## Main definitions

* `oldSeqGFin t` : the graded projective `T^{λ'} e(t)`.
* `cycWordGFin w` : the graded module `R^{λ_ℓ} e(w)`, built by `Fᵢ` from `R^{λ_ℓ}_0`.
* `baseIso t` : graded Proposition 4.18, `T^λ e(t λ_ℓ) ≅ S(T^{λ'} e(t) ⊠ R^{λ_ℓ}_0)`.
* `gradedStdResolutionStep` : the cone step `w ↦ j :: w`.
* `gradedStdResolution w t` : a graded up-resolution of `S(T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w))`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (hQ : KLRSymm Q)
  [hR : Fact (∃ C : QuantumGroup.CartanDatum I, IsRouquierQ C Q)]

local notation "Si" j => (Singleton.singleton j : Multiset I)
local notation "old" => Λ ∘ Fin.castSucc
local notation "aΛ" => fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j
local notation "Rgr" => tensorProductGrade (restrictRedGrading Q Λ G)
local notation "Cgr" => CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ))

/-! ### Finiteness for Rouquier parameters -/

omit hR in
theorem cycKLR_module_finite_of_rouquier {C : QuantumGroup.CartanDatum I} (hR : IsRouquierQ C Q) (β : Multiset I) :
    Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) β) :=
  CycKLR.module_finite (ν := β) (Q := Q)
    (a := fun i => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) i) (fun i j hij => by
      obtain ⟨c, hc, h⟩ := hR.polyInY_leading i j hij
      rw [h]
      exact hc.map Polynomial.C) (fun i => Polynomial.monic_X_pow (Λ (Fin.last ℓ) i))

local instance instFiniteTensorOfFact {m : ℕ} (Λ' : Fin m → I →₀ ℕ) (ν : Multiset I) :
    Module.Finite k (TensorProductAlgebra k Q Λ' ν) :=
  hR.out.elim fun _ h => tensorProductAlgebra_finite Λ' ν h

local instance instFiniteCycOfFact (β : Multiset I) :
    Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) β) :=
  hR.out.elim fun _ h => cycKLR_module_finite_of_rouquier Λ h β

/-! ### The two factors -/

/-- The graded projective `T^{λ'} e(t)`. -/
abbrev oldSeqGFin {θ : Multiset I} (t : Seq (stendhalWeight ℓ θ)) (ht : IsRedOrdered t) :
    GFin (tensorProductGrade (restrictRedGrading Q Λ G) θ) :=
  (sequenceProj (restrictRedGrading Q Λ G) t ht).toGFin

/-- The graded module `R^{λ_ℓ} e(w)` of a black word `w` (the last letter leftmost), built by
`Fᵢ` from the regular module `R^{λ_ℓ}_0`. -/
def cycWordGFin : (w : List I) →
    GFin (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) (wordWt w 0))
  | [] => (GProj.regular (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) 0)).toGFin
  | j :: w => cycIndGFin Λ G j (wordWt w 0) (cycWordGFin w)

/-- The graded factor module `T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w)`. -/
abbrev wordFactorGFin {θ : Multiset I} (t : Seq (stendhalWeight ℓ θ)) (ht : IsRedOrdered t)
    (w : List I) : GFin (parabolicFactorGrade Λ G θ (wordWt w 0)) :=
  (oldSeqGFin Λ G t ht).extTensor (cycWordGFin Λ G w)

/-- The graded standardization `S(T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w))`. -/
abbrev wordStdGFin {θ : Multiset I} (t : Seq (stendhalWeight ℓ θ)) (ht : IsRedOrdered t)
    (w : List I) : GFin (tensorProductGrade G (θ + wordWt w 0)) :=
  standardTGFin Λ G θ (wordWt w 0) hQ (wordFactorGFin Λ G t ht w)

/-! ### Moving the black strand between the weights `i + (θ + β)` and `(i + θ) + β`, `θ + (i + β)` -/

omit [Field k] in
theorem castTensorProductAlgebra_symm_mem_grade {k : Type} [CommRing k]
    {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (ℓ + 1) → I →₀ ℕ}
    (G : GradingDatum (stendhalQ Q Λ)) {ν ν' : Multiset I} (h : ν = ν') {d : ℤ}
    {x : TensorProductAlgebra k Q Λ ν'} (hx : x ∈ tensorProductGrade G ν' d) :
    (castTensorProductAlgebra Q Λ h).symm x ∈ tensorProductGrade G ν d := by
  subst h
  exact hx

section Move

variable (j : I) (θ β : Multiset I)
  (N : GFin (parabolicFactorGrade Λ G θ β))

omit hR in
/-- `S(₁Fⱼ N)` on the type `FirstIndStandardT` over `T^λ_{j + (θ + β)}`, restricted to
`T^λ_{(j + θ) + β}`, is `S(₁Fⱼ N)` on the type `ParabolicStandardT`. -/
def firstIndStandardRestrictIso
    [Module.Finite k (parabolicFactorAlgebra Q Λ ((Si j) + θ) β)]
    [Module.Finite k (parabolicFactorAlgebra Q Λ θ ((Si j) + β))] :
    (GFin.restrict (castTensorProductAlgebra Q Λ (firstInd_blackWeight j θ β))
        (fun _ _ ha => castTensorProductAlgebra_symm_mem_grade G _ ha)
        (firstIndStandardTGFin Λ G j θ β hQ N)).Iso
      (standardTGFin Λ G ((Si j) + θ) β hQ (firstIndLeftGFin Λ G j θ β N)) :=
  GFin.restrictIsoOfSemilinear _ _ _ _
    { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl) (fun _ _ hx => hx) (fun _ _ hy => hy)

omit hR in
/-- `S(₂Fⱼ N)` on the type `LastIndStandardT` over `T^λ_{j + (θ + β)}`, restricted to
`T^λ_{θ + (j + β)}`, is `S(₂Fⱼ N)` on the type `ParabolicStandardT`. -/
def lastIndStandardRestrictIso
    [Module.Finite k (parabolicFactorAlgebra Q Λ ((Si j) + θ) β)]
    [Module.Finite k (parabolicFactorAlgebra Q Λ θ ((Si j) + β))] :
    (GFin.restrict (castTensorProductAlgebra Q Λ (lastInd_blackWeight j θ β))
        (fun _ _ ha => castTensorProductAlgebra_symm_mem_grade G _ ha)
        (lastIndStandardTGFin Λ G j θ β hQ N)).Iso
      (standardTGFin Λ G θ ((Si j) + β) hQ (lastIndRightGFin Λ G j θ β N)) :=
  GFin.restrictIsoOfSemilinear _ _ _ _
    { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl) (fun _ _ hx => hx) (fun _ _ hy => hy)

end Move

/-! ### The step `w ↦ j :: w` -/

omit hR in
/-- A lower bound of the degrees of `T^λ_ν`. -/
def tensorGradeBound (ν : Multiset I) [Module.Finite k (TensorProductAlgebra k Q Λ ν)] : ℤ :=
  (GFin.exists_grade_eq_bot_of_lt (ℬ := tensorProductGrade G ν)).choose

omit hR in
theorem tensorGrade_eq_bot (ν : Multiset I) [Module.Finite k (TensorProductAlgebra k Q Λ ν)] :
    ∀ d, d < tensorGradeBound Λ G ν → tensorProductGrade G ν d = ⊥ :=
  (GFin.exists_grade_eq_bot_of_lt (ℬ := tensorProductGrade G ν)).choose_spec

theorem projective_appendBlackCorner_of_fact (j : I) (ν : Multiset I) :
    Module.Projective (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
      (Corner (appendBlackNU (Q := Q) (Λ := Λ) j ν)) :=
  hR.out.elim fun C h => projective_appendBlackCorner (Q := Q) (Λ := Λ) j ν C h

variable (hsymm : ∀ a b, G.degΨ a b = G.degΨ b a) (hall : AllFiniteDeltaInjective Q Λ hQ)

/-- **The step of the graded resolution of Proposition 7.6** (Webster, arXiv:1309.3796v3,
§7.1): from graded up-resolutions of `S(T^{λ'} e(t j) ⊠ R e(w))` and of
`S(T^{λ'} e(t) ⊠ R e(w))`, the cone of the graded sequence (7.25) resolves
`S(T^{λ'} e(t) ⊠ R e(j :: w))`. -/
def gradedStdResolutionStep (j : I) (w : List I) {θ : Multiset I}
    (t : Seq (stendhalWeight ℓ θ)) (ht : IsRedOrdered t)
    (RA : Σ c, GFin.UpResolution (wordStdGFin Λ G hQ (appendBlackLoading j θ t)
      (appendBlackLoading_ordered j θ t ht) w) c)
    (RB : Σ c, GFin.UpResolution (wordStdGFin Λ G hQ t ht w) c) :
    Σ c, GFin.UpResolution (wordStdGFin Λ G hQ t ht (j :: w)) c :=
  haveI := projective_appendBlackCorner_of_fact (Q := Q) Λ j (θ + wordWt w 0)
  let X := oldSeqGFin Λ G t ht
  let Y := cycWordGFin Λ G w
  let N := wordFactorGFin Λ G t ht w
  let b := tensorGradeBound Λ G ((Si j) + (θ + wordWt w 0))
  let a := lastIndShift Λ G j (wordWt w 0)
  let RB' : GFin.UpResolution (lastIndFGFin Λ G j θ (wordWt w 0) hQ N) (RB.1 - b) :=
    RB.2.indAlong (φ := NonUnitalRingHomClass.toNonUnitalRingHom
        (appendBlack Q Λ j (θ + wordWt w 0)))
      (hk := fun c t => map_smul (appendBlack Q Λ j (θ + wordWt w 0)) c t)
      (hφ := fun hx => appendBlack_mem_grade Q Λ j (θ + wordWt w 0) G hx)
      (tensorGrade_eq_bot Λ G _)
  let isoA := standardTIso Λ G hQ ((firstIndTensorGIso Λ G j θ (wordWt w 0) X Y).trans
    (GFin.extTensorCongr (oldIndSequenceProjIso Λ G j θ t ht) (GradedEquiv.refl _))).symm
  let σ := castTensorProductAlgebra Q Λ (firstInd_blackWeight j θ (wordWt w 0))
  let RA' : GFin.UpResolution
      ((firstIndStandardTGFin Λ G j θ (wordWt w 0) hQ N).shift a) (RA.1 - a) :=
    ((((RA.2.congr isoA).congr (firstIndStandardRestrictIso Λ G hQ j θ (wordWt w 0) N).symm).restrict
      σ.symm (fun _ _ ha => castTensorProductAlgebra_mem_grade G _ ha)).congr
      (GFin.restrictSymmRestrictIso σ _ _ _)).shift a
  let hinj : FirstIndDeltaInjective Q Λ j θ (wordWt w 0) N.carrier hQ :=
    hall j θ (wordWt w 0) ⟨N.carrier⟩ inferInstance
  let RL := GFin.UpResolution.ofQuotient
    (lastIndShortExact Λ G j θ (wordWt w 0) hQ hsymm N hinj)
    (RA'.mono (le_max_left (RA.1 - a) (RB.1 - b)))
    (RB'.mono (le_max_right (RA.1 - a) (RB.1 - b)))
  ⟨max (RA.1 - a) (RB.1 - b) + 1,
    ((RL.restrict (castTensorProductAlgebra Q Λ (lastInd_blackWeight j θ (wordWt w 0)))
      (fun _ _ ha => castTensorProductAlgebra_symm_mem_grade G _ ha)).congr
      (lastIndStandardRestrictIso Λ G hQ j θ (wordWt w 0) N)).congr
      (standardTIso Λ G hQ (lastIndTensorGIso Λ G j θ (wordWt w 0) X Y))⟩

/-! ### The base: graded Proposition 4.18 -/

section Base

variable {θ : Multiset I} (t : Seq (stendhalWeight ℓ θ)) (ht : IsRedOrdered t)

/-- `t`, as a loading of the weight `θ + 0`. -/
abbrev zeroLoading : Seq (stendhalWeight ℓ (θ + 0)) :=
  Seq.cast (congrArg (stendhalWeight ℓ) (add_zero θ).symm) t

omit [DecidableEq I] in
include ht in
theorem zeroLoading_ordered : IsRedOrdered (zeroLoading t) := (isRedOrdered_cast _ t).2 ht

omit hR in
theorem cast_oldIdem_zeroLoading :
    castTensorProductAlgebra Q (old) (add_zero θ)
        (oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht)) =
      TensorProductAlgebra.mk Q (old) θ (StendhalAlgebra.e t ht) := by
  obtain ⟨t', ht', htt, he⟩ := exists_castTensorProductAlgebra_e (Q := Q) (Λ' := old)
    (add_zero θ) (zeroLoading t) (zeroLoading_ordered t ht)
  have h : t' = t := by rw [htt]; rfl
  subst h
  exact he

omit hR in
/-- `T^{λ'} e(t)` with its `T^{λ'}_θ`-action through `T^{λ'}_θ ⊗ R^{λ_ℓ}_0 ≅ T^{λ'}_θ`, as the
graded projective `T^{λ'} e(t)`. -/
def zeroRestrictOldSeqEquiv :
    KMod (k := k) (zeroRestrict Q Λ (redFactorModule Q Λ θ (zeroLoading t)
      (zeroLoading_ordered t ht))) ≃ₗ[TensorProductAlgebra k Q (old) θ]
      (oldSeqGFin Λ G t ht).carrier where
  toFun x := ⟨castTensorProductAlgebra Q (old) (add_zero θ)
      (x : lIdeal (oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht))).1, by
    have hx := (x : lIdeal (oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht))).2
    change _ * TensorProductAlgebra.mk Q (old) θ (StendhalAlgebra.e t ht) = _
    rw [← cast_oldIdem_zeroLoading Λ t ht, ← map_mul]
    exact congrArg _ hx⟩
  invFun y := (⟨castTensorProductAlgebra Q (old) (add_zero θ).symm y.1, by
    have hy : y.1 * TensorProductAlgebra.mk Q (old) θ (StendhalAlgebra.e t ht) = y.1 :=
      mem_leftIdeal.1 y.2
    change _ * _ = _
    rw [← castTensorProductAlgebra_castTensorProductAlgebra (add_zero θ) (add_zero θ).symm
      (oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht)),
      cast_oldIdem_zeroLoading Λ t ht, ← map_mul]
    exact congrArg _ hy⟩ : lIdeal (oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht)))
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := by
    apply Subtype.ext
    change castTensorProductAlgebra Q (old) (add_zero θ)
        (emptyFactorToOld Q Λ θ ((emptyFactorEquiv Q Λ θ).symm a) *
          (x : lIdeal (oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht))).1) = a * _
    rw [map_mul]
    congr 1
    change castTensorProductAlgebra Q (old) (add_zero θ)
      (castTensorProductAlgebra Q (old) (add_zero θ).symm
        (emptyFactorEquiv Q Λ θ ((emptyFactorEquiv Q Λ θ).symm a))) = a
    rw [castTensorProductAlgebra_castTensorProductAlgebra, AlgEquiv.apply_symm_apply]
  left_inv x := Subtype.ext (castTensorProductAlgebra_castTensorProductAlgebra _ _ _)
  right_inv y := Subtype.ext (castTensorProductAlgebra_castTensorProductAlgebra _ _ _)

omit hR in
/-- `R^{λ_ℓ}_0` as the graded regular module. -/
def cycZeroEquiv :
    KMod (k := k) (ModuleCat.of (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^
      Λ (Fin.last ℓ) j) 0) (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^
      Λ (Fin.last ℓ) j) 0)) ≃ₗ[CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^
      Λ (Fin.last ℓ) j) 0]
      (GProj.regular (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) 0)).toGFin.carrier
      where
  toFun x := (x : CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) 0)
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit hR in
/-- The factor module `T^{λ'} e(t)` with empty last block, as the graded factor module
`T^{λ'} e(t) ⊠ R^{λ_ℓ}_0`. -/
def redFactorWordEquiv :
    (redFactorModule Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht)).carrier ≃ₗ[
      parabolicFactorAlgebra Q Λ θ 0] ((oldSeqGFin Λ G t ht).extTensor
        (GProj.regular (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) 0)).toGFin).carrier :=
  (zeroTensorEquiv Q Λ (redFactorModule Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht))).symm.trans
    (ExtTensor.congr (k := k) (zeroRestrictOldSeqEquiv Λ G t ht) (cycZeroEquiv Λ G))

/-- The base factor module `T^{λ'} e(t) ⊠ R^{λ_ℓ}_0`. -/
abbrev baseFactorGFin : GFin (parabolicFactorGrade Λ G θ 0) :=
  (oldSeqGFin Λ G t ht).extTensor
    (GProj.regular (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) 0)).toGFin

/-- The loading `t λ_ℓ` of `T^λ`. -/
abbrev baseLoading : Seq (stendhalWeight (ℓ + 1) (θ + 0)) := appendRedLoading (zeroLoading t)

omit [DecidableEq I] in
include ht in
theorem baseLoading_ordered : IsRedOrdered (baseLoading t) :=
  (appendRedLoading_ordered_iff _).2 (zeroLoading_ordered t ht)

omit hR in
/-- **`T^λ e(t λ_ℓ) ≅ S(T^{λ'} e(t) ⊠ R^{λ_ℓ}_0)`**, ungraded (Webster, arXiv:1309.3796v3,
Proposition 4.18). -/
def baseLinearEquiv :
    (sequenceProj G (baseLoading t) (baseLoading_ordered t ht)).toGFin.carrier ≃ₗ[
      TensorProductAlgebra k Q Λ (θ + 0)]
      (standardTGFin Λ G θ 0 hQ (baseFactorGFin Λ G t ht)).carrier :=
  (LinearEquiv.ofEq _ _ (Submodule.ext fun _ => Iff.rfl)).trans
    ((loadingProjRedEquiv Q Λ θ hQ (zeroLoading t) (zeroLoading_ordered t ht)).trans
      ((layerStandardEquiv Q Λ θ hQ 0 _).trans (parabolicStandardEquiv Λ hQ
        (redFactorWordEquiv Λ G t ht))))

/-- The generator `e(t)` of `T^{λ'} e(t)` lies in degree zero of the base factor module. -/
theorem redFactorWordEquiv_gen_mem :
    redFactorWordEquiv Λ G t ht ⟨oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht),
      (isIdempotentElem_mk_e _ _).eq⟩ ∈ (baseFactorGFin Λ G t ht).grading 0 := by
  have hc : zeroRestrictOldSeqEquiv Λ G t ht
      ⟨oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht), (isIdempotentElem_mk_e _ _).eq⟩ =
      ⟨TensorProductAlgebra.mk Q (old) θ (StendhalAlgebra.e t ht), (isIdempotentElem_mk_e _ _).eq⟩ :=
    Subtype.ext (cast_oldIdem_zeroLoading Λ t ht)
  have hv : redFactorWordEquiv Λ G t ht
      ⟨oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht), (isIdempotentElem_mk_e _ _).eq⟩ =
      ExtTensor.tmul (k := k) (zeroRestrictOldSeqEquiv Λ G t ht
        ⟨oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht), (isIdempotentElem_mk_e _ _).eq⟩)
        (1 : CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) 0) := rfl
  rw [hv, hc]
  have h := ExtTensor.tmul_mem_grading (k := k) (i := 0) (j := 0)
    (𝒰 := (oldSeqGFin Λ G t ht).grading)
    (𝒱 := (GProj.regular (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) 0)).toGFin.grading)
    (p := ⟨TensorProductAlgebra.mk Q (old) θ (StendhalAlgebra.e t ht), (isIdempotentElem_mk_e _ _).eq⟩)
    (q := (1 : CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) 0))
    (mk_e_mem_tensorProductGrade _ θ t ht)
    (show (1 : CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) 0) ∈
      CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) 0 0 from SetLike.GradedOne.one_mem)
  rw [add_zero] at h
  exact h

/-- The generator `e(t λ_ℓ)` goes to the degree-zero vector `e(t λ_ℓ) ⊗ e(t)` of the
standardization. -/
theorem baseLinearEquiv_gen_mem :
    baseLinearEquiv Λ G hQ t ht ⟨_, (isIdempotentElem_mk_e _ _).eq⟩ ∈
      (standardTGFin Λ G θ 0 hQ (baseFactorGFin Λ G t ht)).grading 0 := by
  have h1 : loadingProjRedEquiv Q Λ θ hQ (zeroLoading t) (zeroLoading_ordered t ht)
      ⟨TensorProductAlgebra.mk Q Λ (θ + 0) (StendhalAlgebra.e (baseLoading t)
        (baseLoading_ordered t ht)), (isIdempotentElem_mk_e _ _).eq⟩ =
      TensorProductAlgebra.mk Q Λ (θ + 0) (StendhalAlgebra.e (baseLoading t)
        (baseLoading_ordered t ht)) • emptyStdGen Q Λ θ
          (redFactorModule Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht)).carrier hQ
          (show EmptyRedInput Q Λ θ
              (redFactorModule Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht)).carrier from
            (⟨oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht),
              mem_lIdeal.2 (isIdempotentElem_mk_e _ _).eq⟩ :
                lIdeal (oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht)))) := rfl
  change parabolicStandardEquiv Λ hQ (redFactorWordEquiv Λ G t ht)
    (loadingProjRedEquiv Q Λ θ hQ (zeroLoading t) (zeroLoading_ordered t ht)
      ⟨TensorProductAlgebra.mk Q Λ (θ + 0) (StendhalAlgebra.e (baseLoading t)
        (baseLoading_ordered t ht)), (isIdempotentElem_mk_e _ _).eq⟩) ∈ _
  rw [h1, map_smul]
  have hu : (show (standardTGFin Λ G θ 0 hQ (baseFactorGFin Λ G t ht)).carrier from
      parabolicStandardUnit Q Λ θ 0 _ (redFactorWordEquiv Λ G t ht
        ⟨oldIdem Q Λ θ (zeroLoading t) (zeroLoading_ordered t ht),
          (isIdempotentElem_mk_e _ _).eq⟩)) ∈
        (standardTGFin Λ G θ 0 hQ (baseFactorGFin Λ G t ht)).grading 0 := by
    exact (GFin.mem_ofSemilinear_grading (standardizationGFin Λ G θ 0 hQ (baseFactorGFin Λ G t ht))
      (tensorProductGrade G (θ + 0)) (AlgHom.id k _) (fun h => h)
      (X := ParabolicStandardT Q Λ θ 0 (baseFactorGFin Λ G t ht).carrier hQ)
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ _ => rfl)).2
      (parabolicStandardUnit_mem_standardization Λ G hQ _ (redFactorWordEquiv_gen_mem Λ G t ht))
  have h2 := (standardTGFin Λ G θ 0 hQ (baseFactorGFin Λ G t ht)).gradedSMul.smul_mem
    (i := 0) (j := 0) (mk_e_mem_tensorProductGrade G (θ + 0) _ (baseLoading_ordered t ht)) hu
  exact h2

/-- **Graded Proposition 4.18**: `T^λ e(t λ_ℓ) ≅ S(T^{λ'} e(t) ⊠ R^{λ_ℓ}_0)` as graded modules,
with no shift (Webster, arXiv:1309.3796v3, Proposition 4.18). -/
def baseIso : (sequenceProj G (baseLoading t) (baseLoading_ordered t ht)).toGFin.Iso
    (wordStdGFin Λ G hQ t ht []) :=
  GFin.ofIdempotentIsoOfGenerator (isIdempotentElem_mk_e _ _)
    (mk_e_mem_tensorProductGrade G (θ + 0) _ (baseLoading_ordered t ht))
    (standardTGFin Λ G θ 0 hQ (baseFactorGFin Λ G t ht)) (baseLinearEquiv Λ G hQ t ht)
    (baseLinearEquiv_gen_mem Λ G hQ t ht)

omit hR in
theorem sequenceProj_grading_eq_bot {ν : Multiset I} [Module.Finite k (TensorProductAlgebra k Q Λ ν)]
    (s : Seq (stendhalWeight (ℓ + 1) ν)) (hs : IsRedOrdered s) :
    ∀ d, d < tensorGradeBound Λ G ν → (sequenceProj G s hs).toGFin.grading d = ⊥ := by
  intro d hd
  rw [eq_bot_iff]
  intro (x : leftIdeal (TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s hs))) hx
  have h : ((x : leftIdeal (TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s hs))) :
      TensorProductAlgebra k Q Λ ν) ∈ tensorProductGrade G ν d := hx
  rw [tensorGrade_eq_bot Λ G ν d hd, Submodule.mem_bot] at h
  exact (Submodule.mem_bot k).2 (Subtype.ext h)

/-- **The base of the graded resolution of Proposition 7.6**: `S(T^{λ'} e(t) ⊠ R^{λ_ℓ}_0)` is
the graded projective `T^λ e(t λ_ℓ)`, its own resolution. -/
def gradedStdResolutionBase : Σ c, GFin.UpResolution (wordStdGFin Λ G hQ t ht []) c :=
  haveI : Module.Projective (TensorProductAlgebra k Q Λ (θ + 0))
      (sequenceProj G (baseLoading t) (baseLoading_ordered t ht)).toGFin.carrier :=
    (sequenceProj G (baseLoading t) (baseLoading_ordered t ht)).projective
  ⟨1 - tensorGradeBound Λ G (θ + 0),
    (GFin.UpResolution.ofProjective (sequenceProj G (baseLoading t) (baseLoading_ordered t ht)).toGFin
      (sequenceProj_grading_eq_bot Λ G _ _)).congr (baseIso Λ G hQ t ht)⟩

end Base

/-! ### The recursion -/

/-- **Graded Proposition 7.6** (Webster, arXiv:1309.3796v3, §7.1): for a red-ordered loading
`t` of `T^{λ'}` and a black word `w`, the graded standardization
`S(T^{λ'} e(t) ⊠ R^{λ_ℓ} e(w))` has a graded up-resolution by graded projectives. The base `w = []`
is graded Proposition 4.18 (`baseIso`); the step `j :: w` is the cone of the graded sequence
(7.25) (`gradedStdResolutionStep`). -/
def gradedStdResolution : (w : List I) → {θ : Multiset I} → (t : Seq (stendhalWeight ℓ θ)) →
    (ht : IsRedOrdered t) → Σ c, GFin.UpResolution (wordStdGFin Λ G hQ t ht w) c
  | [], _, t, ht => gradedStdResolutionBase Λ G hQ t ht
  | j :: w, θ, t, ht => gradedStdResolutionStep Λ G hQ hsymm hall j w t ht
      (gradedStdResolution w (appendBlackLoading j θ t) (appendBlackLoading_ordered j θ t ht))
      (gradedStdResolution w t ht)

end Categorification.Stendhal
