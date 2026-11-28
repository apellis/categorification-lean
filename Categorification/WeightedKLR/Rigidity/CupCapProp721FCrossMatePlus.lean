/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossMateDirect
import Categorification.WeightedKLR.Rigidity.CupCapProp721FDotMatePlus
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendCapFDerivedDGCases

/-!
# The conjugate crossing on `𝔉⁺_i²` is the crossing

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21 (the crossings of the categorical action on derived categories, §4.6), on the
`λ⁺` side. On derived categories of dg modules over `T^{λ⁺}`, the crossing on `𝔉⁺_i²` was defined
in two ways: directly, as the conjugate along the pasted comparison isomorphisms of the derived
crossing `indCrossOfEq` on inductions along `appendBlackOpOfEq` (`CupCap.dgPlusFCross`), and as
the conjugate along the composite adjunction `𝔈⁺_i² ⊣ 𝔉⁺_i²` of the crossing on `𝔈⁺_i²`
(`CupCap.dgPlusFCrossMate`). They agree (`CupCap.dgPlusFCrossMate_eq_dgPlusFCross`).

The crossings use `appendBlackOpOfEq`, while `𝔈⁺_i ⊣ 𝔉⁺_i` (`CupCap.plusEFAdjunction`) is along
`appendBlackTPAOp`. Along `appendBlackOpOfEq h` we use the adjunction `𝔈_i ⊣ 𝔉_i` of
Theorem 4.31 read along the content equality `h` (`CupCap.blackEFAdjunctionOfEq`); its crossing
conjugate is the crossing on inductions (`CupCap.blackEFAdjunctionOfEq_conjugate_cross`, from
`CupCap.blackEFAdjunction_conjugate_cross`). The two adjunctions have the same trace, so the
identifications of restrictions and inductions along the pointwise equal ring maps are conjugate
(`CupCap.conjugateEquiv_resFunctorIsoOfEq_hom_of_trace`,
`CupCap.conjugateEquiv_plusEFAdjunction_resFunctorIsoOfEq`), and the comparisons carry the counit
of the derived `𝔈⁺_i ⊣ 𝔉⁺_i` to that of `CupCap.blackEFAdjunctionOfEq`
(`CupCap.derivedPlusEFAdjunction_counit_comparisonOfEq`).

## Main definitions

* `CupCap.blackEFAdjunctionOfEq`: `𝔈_i ⊣ 𝔉_i` along `appendBlackOpOfEq h`.

## Main results

* `CupCap.blackEFAdjunctionOfEq_conjugate_cross`.
* `CupCap.conjugateEquiv_resFunctorIsoOfEq_hom_of_trace`: two adjunctions `Res ⊣ Ind` along
  pointwise equal maps with the same trace have conjugate identifications.
* `CupCap.derivedPlusEFAdjunction_counit_comparisonOfEq`.
* `CupCap.dgPlusFCrossMate_eq_dgPlusFCross`.

Route hypotheses: none beyond `C`, `hRq : IsRouquierQ C Q` (Webster's setting for
Theorem 4.31) for the adjunction, and `hQ : KLRSymm Q` for the crossing on inductions.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory Limits KLR KLRAlgebra MulOpposite InductionAlong DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Generic

variable {A B : Type} [Ring A] [Ring B] {φ φ' : A →ₙ+* B} (h : ∀ a, φ a = φ' a)
  (adj : resFunctor.{0, 0} φ ⊣ InductionAlong.functor.{0, 0} φ)
  (adj' : resFunctor.{0, 0} φ' ⊣ InductionAlong.functor.{0, 0} φ')

private theorem conjugateEquiv_eq_of_counit'' {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    (β : R₁ ⟶ R₂)
    (h : ∀ d : D, L₂.map (β.app d) ≫ adj₂.counit.app d = α.app (R₁.obj d) ≫ adj₁.counit.app d) :
    conjugateEquiv adj₁ adj₂ α = β := by
  ext d
  apply (adj₂.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h d]
  exact conjugateEquiv_counit adj₁ adj₂ α d

include h in
theorem cornerMul_unit_of_eq_fixed (z : Corner φ') (hz : φ' 1 * z.1 = z.1) :
    φ 1 * (cornerMul (intertwines_unit_of_eq fun a => (h a).symm) z).1 =
      (cornerMul (intertwines_unit_of_eq fun a => (h a).symm) z).1 := by
  change φ 1 * (z.1 * φ' 1) = z.1 * φ' 1
  rw [h 1, ← mul_assoc, hz]

/-- **Adjunctions `Res ⊣ Ind` along pointwise equal maps with the same trace have conjugate
identifications**: the conjugate of `resFunctorIsoOfEq h` along `adj'`, `adj` is the inverse of
`indFunctorIsoOfEq h`, when the trace of `adj` at `z φ'(1)` is the trace of `adj'` at `z`. -/
theorem conjugateEquiv_resFunctorIsoOfEq_hom_of_trace
    (htr : ∀ (z : Corner φ') (hz : φ' 1 * z.1 = z.1),
      resIndTrace adj (cornerMul (intertwines_unit_of_eq fun a => (h a).symm) z)
          (cornerMul_unit_of_eq_fixed h z hz) =
        resIndTrace adj' z hz) :
    conjugateEquiv adj' adj (resFunctorIsoOfEq.{0, 0} h).hom = (indFunctorIsoOfEq h).inv := by
  refine conjugateEquiv_eq_of_counit'' adj' adj _ _ fun d => ?_
  have key : (resFunctorIsoOfEq.{0, 0} h).inv.app _ ≫
      (resFunctor.{0, 0} φ).map ((indFunctorIsoOfEq h).inv.app d) ≫ adj.counit.app d =
      adj'.counit.app d := by
    refine ModuleCat.hom_ext (res_ind_hom_ext fun z hz n => ?_)
    change (adj.counit.app d).hom (Res.mk (Ind.tmul
        (cornerMul (intertwines_unit_of_eq fun a => (h a).symm) z) n)
        (ind_tmul_fixed _ (cornerMul_unit_of_eq_fixed h z hz) n)) =
      (adj'.counit.app d).hom (Res.mk (Ind.tmul z n) (ind_tmul_fixed z hz n))
    rw [resIndCounit_app_mk_tmul adj d _ (cornerMul_unit_of_eq_fixed h z hz) n,
      resIndCounit_app_mk_tmul adj' d z hz n]
    exact congrArg (· • n) (htr z hz)
  rw [← key, Iso.hom_inv_id_app_assoc]

end Generic

section OfEq

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {n : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ' : Fin n → I →₀ ℕ) (i : I)
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

/-- **`𝔈_i ⊣ 𝔉_i` along a content equality** `{i} + μ = β` (Webster, arXiv:1309.3796v3,
Theorem 4.31): `CupCap.blackEFAdjunction` read along `appendBlackOpOfEq`. -/
def blackEFAdjunctionOfEq {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β) :
    blackEOfEq Q Λ' i h ⊣ blackFOfEq Q Λ' i h := by
  subst h
  exact blackEFAdjunction Q Λ' i μ C hRq

/-- **The conjugate of the crossing along `𝔈_i² ⊣ 𝔉_i²` is the crossing on `𝔉_i²`**, along
content equalities (Webster, arXiv:1309.3796v3, Theorem 4.31 and §5.1). -/
theorem blackEFAdjunctionOfEq_conjugate_cross (hsym : KLRSymm Q) {μ β δ : Multiset I}
    (h₁ : ({i} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) :
    conjugateEquiv ((blackEFAdjunctionOfEq Q Λ' i C hRq h₂).comp
          (blackEFAdjunctionOfEq Q Λ' i C hRq h₁))
        ((blackEFAdjunctionOfEq Q Λ' i C hRq h₂).comp (blackEFAdjunctionOfEq Q Λ' i C hRq h₁))
        (resCrossOfEq Λ' hsym i i h₁ h₂ h₁ h₂) =
      indCrossOfEq Λ' hsym i i h₁ h₂ h₁ h₂ := by
  subst h₁ h₂
  rw [resCrossOfEq_self]
  exact blackEFAdjunction_conjugate_cross Q Λ' i μ C hRq hsym

theorem castOp_symm_appendBlackOpOfEq {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β)
    (t : (TensorProductAlgebra k Q Λ' μ)ᵐᵒᵖ) :
    appendBlackOp Q Λ' i μ (RingEquiv.refl _ t) =
      (castOp Q Λ' h).symm (appendBlackOpOfEq Q Λ' i h t) :=
  ((castOp Q Λ' h).symm_apply_apply _).symm

/-- **The trace of `𝔈_i ⊣ 𝔉_i` along a content equality** is the trace of
`CupCap.blackEFAdjunction` at the cast element. -/
theorem resIndTrace_blackEFAdjunctionOfEq {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β)
    (z : Corner (appendBlackOpOfEq Q Λ' i h)) (hz : appendBlackOpOfEq Q Λ' i h 1 * z.1 = z.1) :
    resIndTrace (blackEFAdjunctionOfEq Q Λ' i C hRq h) z hz =
      resIndTrace (blackEFAdjunction Q Λ' i μ C hRq)
        (transportCorner (RingEquiv.refl _) (castOp Q Λ' h).symm
          (castOp_symm_appendBlackOpOfEq Q Λ' i h) z)
        (transportCorner_fixed (RingEquiv.refl _) (castOp Q Λ' h).symm
          (castOp_symm_appendBlackOpOfEq Q Λ' i h) z hz) := by
  subst h
  rfl

end OfEq

section PlusModule

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  (ν : Multiset I) (i : I) (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

set_option hygiene false in
local notation "pl" => plusLabels Λ Λc j hj
set_option hygiene false in
local notation "ph" => plusWeight_assoc ν ν₀ i

/-- `plusWeightOp` is the cast along `plusWeight_assoc`. -/
theorem plusWeightOp_apply_eq_castOp
    (y : (TensorProductAlgebra k Q pl ((Singleton.singleton i : Multiset I) + (ν + ν₀)))ᵐᵒᵖ) :
    plusWeightOp k Q Λ Λc j hj ν ν₀ i y = castOp Q pl ph y := by
  induction y using MulOpposite.rec' with
  | h a => exact (castOp_op pl ph a).symm

/-- **`𝔈⁺_i ⊣ 𝔉⁺_i` and `𝔈_i ⊣ 𝔉_i` along `plusWeight_assoc` have conjugate identifications**
(Webster, arXiv:1309.3796v3, Theorem 4.31 on the `λ⁺` side): both are read from
`CupCap.blackEFAdjunction` for the labels `λ⁺`, so they have the same trace. -/
theorem conjugateEquiv_plusEFAdjunction_resFunctorIsoOfEq :
    conjugateEquiv (blackEFAdjunctionOfEq Q pl i C hRq ph)
        (plusEFAdjunction k Q Λ Λc j hj ν₀ ν i C hRq)
        (resFunctorIsoOfEq.{0, 0} (appendBlackTPAOp_eq_ofEq k Q Λ Λc j hj ν₀ ν i)).hom =
      (indFunctorIsoOfEq (appendBlackTPAOp_eq_ofEq k Q Λ Λc j hj ν₀ ν i)).inv := by
  refine conjugateEquiv_resFunctorIsoOfEq_hom_of_trace _ _ _ fun z hz => ?_
  rw [plusEFAdjunction, resIndTrace_transport, resIndTrace_blackEFAdjunctionOfEq]
  refine resIndTrace_congr _ (Subtype.ext ?_) ?_ ?_
  · change (plusWeightOp k Q Λ Λc j hj ν ν₀ i).symm
        (z.1 * appendBlackOpOfEq Q pl i ph 1) = (castOp Q pl ph).symm z.1
    rw [show z.1 * appendBlackOpOfEq Q pl i ph 1 = z.1 from z.2, RingEquiv.symm_apply_eq,
      plusWeightOp_apply_eq_castOp, RingEquiv.apply_symm_apply]
  · exact transportCorner_fixed _ _ _ _
      (cornerMul_unit_of_eq_fixed (appendBlackTPAOp_eq_ofEq k Q Λ Λc j hj ν₀ ν i) z hz)

end PlusModule

section PlusDerivedStep

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  (ν : Multiset I) (i : I)

set_option hygiene false in
local notation "TPp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀)
set_option hygiene false in
local notation "TPpᵢ" =>
  TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (((Singleton.singleton i : Multiset I) + ν) + ν₀)
set_option hygiene false in
local notation "aT" => appendBlackTPAOp k Q Λ Λc j hj ν ν₀ i
set_option hygiene false in
local notation "pl" => plusLabels Λ Λc j hj
set_option hygiene false in
local notation "ph" => plusWeight_assoc ν ν₀ i
set_option hygiene false in
local notation "Fᵖ" => blackFOfEq Q (plusLabels Λ Λc j hj) i (plusWeight_assoc ν ν₀ i)
set_option hygiene false in
local notation "Eᵖ" => blackEOfEq Q (plusLabels Λ Λc j hj) i (plusWeight_assoc ν ν₀ i)

private theorem blackFOfEq_additive_fCrossMatePlus : Fᵖ.Additive :=
  inferInstanceAs (InductionAlong.functor.{0, 0} _).Additive

private theorem blackEOfEq_additive_fCrossMatePlus : Eᵖ.Additive :=
  inferInstanceAs (resFunctor.{0, 0} _).Additive

private theorem blackEOfEq_limits_fCrossMatePlus : PreservesFiniteLimits Eᵖ :=
  inferInstanceAs (PreservesFiniteLimits (resFunctor.{0, 0} _))

private theorem blackEOfEq_colimits_fCrossMatePlus : PreservesFiniteColimits Eᵖ :=
  inferInstanceAs (PreservesFiniteColimits (resFunctor.{0, 0} _))

attribute [local instance] blackFOfEq_additive_fCrossMatePlus blackEOfEq_additive_fCrossMatePlus
  blackEOfEq_limits_fCrossMatePlus blackEOfEq_colimits_fCrossMatePlus

variable [DG.HasDerivedCategory.{0, 0} TPpᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} TPpᵢᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} TPpᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} TPpᵢᵐᵒᵖ)]
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

set_option linter.unusedSectionVars false in
/-- **The counit of `𝔈⁺_i ⊣ 𝔉⁺_i` under the comparisons along `plusWeight_assoc`** (Webster,
arXiv:1309.3796v3, §4.6 and §7.3): the comparison carries the counit of
`CupCap.derivedPlusEFAdjunction` to the derived counit of `CupCap.blackEFAdjunctionOfEq` along
`plusWeight_assoc`, through `CupCap.derivedPlusEComparisonIsoOfEq` and
`CupCap.derivedPlusFComparisonIsoOfEq`. -/
theorem derivedPlusEFAdjunction_counit_comparisonOfEq
    (d : DG.DerivedCategory.{0, 0} TPpᵐᵒᵖ) :
    letI := projective_plusCorner k Q Λ Λc j hj ν₀ ν i C hRq
    letI := functor_preservesFiniteLimits aT
    letI := functor_preservesFiniteColimits aT
    letI := blackFOfEqPlus_preservesFiniteLimits k Q Λ Λc j hj ν₀ ν i
    letI := blackFOfEqPlus_preservesFiniteColimits k Q Λ Λc j hj ν₀ ν i
    (derivedComparison.{0, 0} TPpᵐᵒᵖ).map ((derivedPlusEFAdjunction ν i C hRq).counit.app d) =
      (derivedPlusEComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν i).hom.app
          ((derivedPlusF.{0} k Q Λ Λc j hj ν₀ ν i).obj d) ≫
        Eᵖ.mapDerivedCategory.map
          ((derivedPlusFComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν i C hRq).hom.app d) ≫
        (blackEFAdjunctionOfEq Q pl i C hRq ph).mapDerivedCategory.counit.app
          ((derivedComparison.{0, 0} TPpᵐᵒᵖ).obj d) := by
  let := projective_plusCorner k Q Λ Λc j hj ν₀ ν i C hRq
  let := functor_preservesFiniteLimits aT
  let := functor_preservesFiniteColimits aT
  let := blackFOfEqPlus_preservesFiniteLimits k Q Λ Λc j hj ν₀ ν i
  let := blackFOfEqPlus_preservesFiniteColimits k Q Λ Λc j hj ν₀ ν i
  let : PreservesFiniteLimits (InductionAlong.functor.{0, 0} (appendBlackOpOfEq Q pl i ph)) :=
    blackFOfEqPlus_preservesFiniteLimits k Q Λ Λc j hj ν₀ ν i
  let : PreservesFiniteColimits (InductionAlong.functor.{0, 0} (appendBlackOpOfEq Q pl i ph)) :=
    blackFOfEqPlus_preservesFiniteColimits k Q Λ Λc j hj ν₀ ν i
  have he := appendBlackTPAOp_eq_ofEq k Q Λ Λc j hj ν₀ ν i
  have hcon := conjugateEquiv_mapDerivedCategory (blackEFAdjunctionOfEq Q pl i C hRq ph)
    (plusEFAdjunction k Q Λ Λc j hj ν₀ ν i C hRq) (resFunctorIsoOfEq.{0, 0} he).hom
  rw [conjugateEquiv_plusEFAdjunction_resFunctorIsoOfEq] at hcon
  have hcounit : ∀ y, (resFunctor.{0, 0} aT).mapDerivedCategory.map
        ((mapDerivedCategoryIsoOfIso (indFunctorIsoOfEq he)).hom.app y) ≫
      (mapDerivedCategoryIsoOfIso (resFunctorIsoOfEq.{0, 0} he)).hom.app
        (Fᵖ.mapDerivedCategory.obj y) ≫
      (blackEFAdjunctionOfEq Q pl i C hRq ph).mapDerivedCategory.counit.app y =
      (plusEFAdjunction k Q Λ Λc j hj ν₀ ν i C hRq).mapDerivedCategory.counit.app y :=
    fun y => by
    have c := conjugateEquiv_counit
      (blackEFAdjunctionOfEq Q pl i C hRq ph).mapDerivedCategory
      (plusEFAdjunction k Q Λ Λc j hj ν₀ ν i C hRq).mapDerivedCategory
      (resFunctorIsoOfEq.{0, 0} he).hom.mapDerivedCategory y
    rw [hcon] at c
    rw [mapDerivedCategoryIsoOfIso_hom_eq, mapDerivedCategoryIsoOfIso_hom_eq, ← c,
      ← Functor.map_comp_assoc, ← NatTrans.comp_app, ← NatTrans.mapDerivedCategory_comp,
      Iso.hom_inv_id, NatTrans.mapDerivedCategory_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  refine (adjunctionOfComparison_counit_map (derivedComparisonEquivalence.{0, 0} TPpᵢᵐᵒᵖ)
    (derivedComparisonEquivalence.{0, 0} TPpᵐᵒᵖ)
    (plusEFAdjunction k Q Λ Λc j hj ν₀ ν i C hRq).mapDerivedCategory
    (derivedPlusEComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ ν i)
    (derivedPlusFComparisonIso.{0, 0} k Q Λ Λc j hj ν₀ ν i C hRq) d).trans ?_
  rw [← hcounit]
  simp only [derivedPlusFComparisonIsoOfEq, derivedPlusEComparisonIsoOfEq, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.map_comp,
    Category.assoc]
  congr 1
  rw [← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc]
  rfl

end PlusDerivedStep

section PlusDerived

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  (ν : Multiset I) (i : I)

set_option hygiene false in
local notation "νᵢ" => ((Singleton.singleton i : Multiset I) + ν)
set_option hygiene false in
local notation "νᵢᵢ" =>
  ((Singleton.singleton i : Multiset I) + ((Singleton.singleton i : Multiset I) + ν))
set_option hygiene false in
local notation "TA" μ:max => TensorProductAlgebra k Q Λ μ
set_option hygiene false in
local notation "TPp" μ:max => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (μ + ν₀)
set_option hygiene false in
local notation "pl" => plusLabels Λ Λc j hj

private theorem blackEOfEq_additive_fCrossMatePlus₂ (μ β : Multiset I)
    (h : ({i} : Multiset I) + μ = β) : (blackEOfEq Q pl i h).Additive :=
  inferInstanceAs (resFunctor.{0, 0} _).Additive

private theorem blackFOfEq_additive_fCrossMatePlus₂ (μ β : Multiset I)
    (h : ({i} : Multiset I) + μ = β) : (blackFOfEq Q pl i h).Additive :=
  inferInstanceAs (InductionAlong.functor.{0, 0} _).Additive

private theorem blackEOfEq_limits_fCrossMatePlus₂ (μ β : Multiset I)
    (h : ({i} : Multiset I) + μ = β) : PreservesFiniteLimits (blackEOfEq Q pl i h) :=
  inferInstanceAs (PreservesFiniteLimits (resFunctor.{0, 0} _))

private theorem blackEOfEq_colimits_fCrossMatePlus₂ (μ β : Multiset I)
    (h : ({i} : Multiset I) + μ = β) : PreservesFiniteColimits (blackEOfEq Q pl i h) :=
  inferInstanceAs (PreservesFiniteColimits (resFunctor.{0, 0} _))

attribute [local instance] blackEOfEq_additive_fCrossMatePlus₂ blackFOfEq_additive_fCrossMatePlus₂
  blackEOfEq_limits_fCrossMatePlus₂ blackEOfEq_colimits_fCrossMatePlus₂

variable [DG.HasDerivedCategory.{0, 0} (TPp ν)ᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} (TPp νᵢ)ᵐᵒᵖ]
  [DG.HasDerivedCategory.{0, 0} (TPp νᵢᵢ)ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp νᵢ)ᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TPp νᵢᵢ)ᵐᵒᵖ)]
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

set_option linter.unusedSectionVars false in
/-- **The conjugate crossing on `𝔉⁺_i²` is the crossing** (Webster, arXiv:1309.3796v3,
Theorem 4.31, §4.6 and §7.3, proof of Proposition 7.21): on derived categories of dg modules
over `T^{λ⁺}`, the conjugate along `𝔈⁺_i² ⊣ 𝔉⁺_i²` of the crossing on `𝔈⁺_i²` is the crossing on
`𝔉⁺_i²`. -/
theorem dgPlusFCrossMate_eq_dgPlusFCross (hQ : KLRSymm Q) :
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl i (plusWeight_assoc ν ν₀ i) C
      hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl i (plusWeight_assoc ν ν₀ i) C
      hRq
    letI := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl i (plusWeight_assoc νᵢ ν₀ i) C
      hRq
    letI := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl i (plusWeight_assoc νᵢ ν₀ i)
      C hRq
    dgPlusFCrossMate k Q Λ Λc j hj ν₀ ν i C hRq hQ =
      dgPlusFCross.{0, 0} k Q Λ Λc j hj ν₀ ν i C hRq hQ := by
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl i (plusWeight_assoc ν ν₀ i) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl i (plusWeight_assoc ν ν₀ i) C hRq
  let := blackFOfEq_preservesFiniteLimits_of_isRouquierQ Q pl i (plusWeight_assoc νᵢ ν₀ i) C hRq
  let := blackFOfEq_preservesFiniteColimits_of_isRouquierQ Q pl i (plusWeight_assoc νᵢ ν₀ i) C
    hRq
  have hder := conjugateEquiv_comp_mapDerivedCategory
    (blackEFAdjunctionOfEq Q pl i C hRq (plusWeight_assoc νᵢ ν₀ i))
    (blackEFAdjunctionOfEq Q pl i C hRq (plusWeight_assoc ν ν₀ i))
    (resCrossOfEq pl hQ i i (plusWeight_assoc ν ν₀ i) (plusWeight_assoc νᵢ ν₀ i)
      (plusWeight_assoc ν ν₀ i) (plusWeight_assoc νᵢ ν₀ i))
  rw [blackEFAdjunctionOfEq_conjugate_cross] at hder
  exact conjugateEquiv_eq_of_comparison
    (squarePaste (derivedPlusEComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν i)
      (derivedPlusEComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ νᵢ i))
    (squarePaste (derivedPlusFComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ νᵢ i C hRq)
      (derivedPlusFComparisonIsoOfEq.{0, 0} k Q Λ Λc j hj ν₀ ν i C hRq))
    (adj' := (blackEFAdjunctionOfEq Q pl i C hRq (plusWeight_assoc νᵢ ν₀ i)).mapDerivedCategory.comp
      (blackEFAdjunctionOfEq Q pl i C hRq (plusWeight_assoc ν ν₀ i)).mapDerivedCategory)
    (comp_counit_map_of_comparison
      (derivedPlusEFAdjunction_counit_comparisonOfEq (Λ := Λ) νᵢ i C hRq)
      (derivedPlusEFAdjunction_counit_comparisonOfEq (Λ := Λ) ν i C hRq))
    _ _ hder _ _
    (isComparisonConj_comparisonConj _ _ _ _)
    (isComparisonConj_comparisonConj _ _ _ _)

end PlusDerived

end Categorification.Stendhal.CupCap
