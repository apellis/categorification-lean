/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721BrundanUnit
import Categorification.WeightedKLR.Rigidity.CupCapProp721CapMateEFDG
import Categorification.WeightedKLR.Rigidity.CupCapProp721CapMate
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendCapFCrossCap
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossMatePlus
import Categorification.WeightedKLR.Rigidity.CupCapProp721DotMatePlus

/-!
# Compatibility of `K ∘ 𝔈_i ≅ 𝔈_i ∘ K` with the cups and caps of `𝔈_i ⊣ 𝔉_i`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21, with the adjunction `𝔈_i ⊣ 𝔉_i` of Theorem 4.31; J. Brundan, *On the
definition of Kac–Moody 2-category*, arXiv:1501.00350v1, Definition 1.2, (1.14) and (1.18).

The unit of the adjunction `𝔈_i ⊣ 𝔉_i` of Theorem 4.31 is Brundan's leftward cup, given by the
inverses of (1.8) and (1.9) (`blackBrundanInv_cupL`). The isomorphisms `K ∘ 𝔉_i ≅ 𝔉_i ∘ K` and
`K ∘ 𝔈_i ≅ 𝔈_i ∘ K` carry units, counits, dots and crossings of `𝔉_i ⊣ 𝔈_i` to those on the
`λ⁺` side, so they carry Brundan's leftward cup to Brundan's leftward cup
(`TwoRep.mateEquiv_eq_of_brundan`, with Brundan's normalisation `1`). This proves the
compatibility `CupCap.CapEFMateCompatible` for both positions of the cap.

## Main results

* `CupCap.blackBrundanInvOfEq`, `CupCap.blackEFAdjunctionOfEq_unit_app`: Brundan's data and the
  unit of `𝔈_i ⊣ 𝔉_i` along content equalities.
* `CupCap.capOrdIsoOfEq_unit`, `CupCap.capOrdIsoOfEq_counit`: the commutation isomorphisms
  with `𝔉_i` on `T^{λ⁺}` given by `blackFOfEq` carry unit to unit and counit to counit.
* `CupCap.capEFMateCompatible_of_ofEq`: `CupCap.CapEFMateCompatible` from the same statement
  with `𝔈_i ⊣ 𝔉_i` on `T^{λ⁺}` read along `plusWeight_assoc`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra MulOpposite InductionAlong TwoRep

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-! ### Transfer along isomorphisms of adjunctions -/

section Abstract

variable {𝒜 𝒜' ℬ ℬ' : Type*} [Category 𝒜] [Category 𝒜'] [Category ℬ] [Category ℬ']
  {K : 𝒜 ⥤ ℬ} {K' : 𝒜' ⥤ ℬ'} {F : 𝒜 ⥤ 𝒜'} {E : 𝒜' ⥤ 𝒜}
  {Fa Fb : ℬ ⥤ ℬ'} {Ea Eb : ℬ' ⥤ ℬ}
  (αF : Fa ≅ Fb) (αE : Ea ≅ Eb) (pE : E ⋙ K ≅ K' ⋙ Ea) (pF : F ⋙ K' ≅ K ⋙ Fa)

/-- Units of adjunctions carried by isomorphisms `pE`, `pF` stay carried after composing with
isomorphisms `αF`, `αE` between two adjunctions with `conjugateEquiv αF⁻¹ = αE`. -/
theorem unit_isoWhiskerLeft_of_conjugate (adj : F ⊣ E) (adja : Fa ⊣ Ea) (adjb : Fb ⊣ Eb)
    (hα : conjugateEquiv adja adjb αF.inv = αE.hom)
    (hu : ∀ M, K.map (adj.unit.app M) ≫ pE.hom.app (F.obj M) =
      adja.unit.app (K.obj M) ≫ Ea.map (pF.inv.app M)) (M : 𝒜) :
    K.map (adj.unit.app M) ≫ (pE ≪≫ Functor.isoWhiskerLeft K' αE).hom.app (F.obj M) =
      adjb.unit.app (K.obj M) ≫ Eb.map ((pF ≪≫ Functor.isoWhiskerLeft K αF).inv.app M) := by
  have hc := unit_conjugateEquiv adja adjb αF.inv (K.obj M)
  rw [hα] at hc
  simp only [Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.map_comp]
  rw [reassoc_of% (hu M)]
  erw [αE.hom.naturality]
  rw [reassoc_of% hc]

/-- Counits of adjunctions carried by isomorphisms `pE`, `pF` stay carried after composing with
isomorphisms `αF`, `αE` between two adjunctions with `conjugateEquiv αF⁻¹ = αE`. -/
theorem counit_isoWhiskerLeft_of_conjugate (adj : F ⊣ E) (adja : Fa ⊣ Ea) (adjb : Fb ⊣ Eb)
    (hα : conjugateEquiv adja adjb αF.inv = αE.hom)
    (hc : ∀ N, Fa.map (pE.hom.app N) ≫ adja.counit.app (K'.obj N) =
      pF.inv.app (E.obj N) ≫ K'.map (adj.counit.app N)) (N : 𝒜') :
    Fb.map ((pE ≪≫ Functor.isoWhiskerLeft K' αE).hom.app N) ≫ adjb.counit.app (K'.obj N) =
      (pF ≪≫ Functor.isoWhiskerLeft K αF).inv.app (E.obj N) ≫ K'.map (adj.counit.app N) := by
  have hk := conjugateEquiv_counit adja adjb αF.inv (K'.obj N)
  rw [hα] at hk
  simp only [Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.map_comp, Category.assoc]
  rw [hk]
  erw [reassoc_of% (αF.inv.naturality (pE.hom.app N))]
  rw [hc]

/-- A mate of `pE⁻¹` along second adjunctions is `pF` if it is so after composing with
isomorphisms `αE`, `αF` between two second adjunctions with `conjugateEquiv αE = αF⁻¹`. -/
theorem mateEquiv_eq_of_isoWhiskerLeft (b : E ⊣ F) (ba : Ea ⊣ Fa) (bb : Eb ⊣ Fb)
    (hα : conjugateEquiv bb ba αE.hom = αF.inv)
    (h : (mateEquiv b bb (TwoSquare.mk _ _ _ _ (pE ≪≫ Functor.isoWhiskerLeft K' αE).inv)).natTrans =
      (pF ≪≫ Functor.isoWhiskerLeft K αF).hom) :
    (mateEquiv b ba (TwoSquare.mk _ _ _ _ pE.inv)).natTrans = pF.hom := by
  refine congrArg TwoSquare.natTrans (mateEquiv_eq_of_unit _ _ _ (TwoSquare.mk _ _ _ _ _)
    fun M => ?_)
  have h1 : K'.map (b.unit.app M) ≫ (pF ≪≫ Functor.isoWhiskerLeft K αF).hom.app (E.obj M) =
      bb.unit.app (K'.obj M) ≫ Fb.map ((pE ≪≫ Functor.isoWhiskerLeft K' αE).inv.app M) := by
    rw [← h]
    exact unit_mateEquiv _ _ _ M
  have hc := unit_conjugateEquiv bb ba αE.hom (K'.obj M)
  rw [hα] at hc
  have key : ba.unit.app (K'.obj M) ≫ αF.hom.app (Ea.obj (K'.obj M)) =
      bb.unit.app (K'.obj M) ≫ Fb.map (αE.inv.app (K'.obj M)) := by
    have e := congrArg (· ≫ Fa.map (αE.inv.app (K'.obj M)) ≫ αF.hom.app (Ea.obj (K'.obj M))) hc
    simp only [Category.assoc] at e
    rw [← Fa.map_comp_assoc, Iso.hom_inv_id_app, Fa.map_id, Category.id_comp,
      αF.hom.naturality, Iso.inv_hom_id_app_assoc] at e
    exact e.symm
  rw [← cancel_mono (αF.hom.app (K.obj (E.obj M)))]
  simp only [Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.map_comp, Category.assoc] at h1 ⊢
  erw [h1, αF.hom.naturality, reassoc_of% key]

end Abstract

section Pointwise

variable {𝒜₀ 𝒜₁ 𝒜₂ ℬ₀ ℬ₁ ℬ₂ : Type*} [Category 𝒜₀] [Category 𝒜₁] [Category 𝒜₂]
  [Category ℬ₀] [Category ℬ₁] [Category ℬ₂] {F₀ : 𝒜₀ ⥤ 𝒜₁} {F₁ : 𝒜₁ ⥤ 𝒜₂}
  {F₀' : ℬ₀ ⥤ ℬ₁} {F₁' : ℬ₁ ⥤ ℬ₂} {K₀ : 𝒜₀ ⥤ ℬ₀} {K₁ : 𝒜₁ ⥤ ℬ₁} {K₂ : 𝒜₂ ⥤ ℬ₂}

/-- A natural transformation commuting with an isomorphism `F₀ ⋙ K₁ ≅ K₀ ⋙ F₀'`, pointwise. -/
theorem app_comm_of_whisker (α : F₀ ⋙ K₁ ≅ K₀ ⋙ F₀') {x : F₀ ⟶ F₀} {x' : F₀' ⟶ F₀'}
    (h : Functor.whiskerRight x K₁ ≫ α.hom = α.hom ≫ Functor.whiskerLeft K₀ x') (X : 𝒜₀) :
    K₁.map (x.app X) ≫ α.hom.app X = α.hom.app X ≫ x'.app (K₀.obj X) :=
  NatTrans.congr_app h X

/-- A natural transformation of `F₀ ⋙ F₁` commuting with the composite of two isomorphisms
`F₀ ⋙ K₁ ≅ K₀ ⋙ F₀'` and `F₁ ⋙ K₂ ≅ K₁ ⋙ F₁'`, pointwise. -/
theorem app_comm_of_whisker_comp (α : F₀ ⋙ K₁ ≅ K₀ ⋙ F₀') (β : F₁ ⋙ K₂ ≅ K₁ ⋙ F₁')
    (γ : (F₀ ⋙ F₁) ⋙ K₂ ≅ K₀ ⋙ (F₀' ⋙ F₁'))
    (hγ : γ = Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ β ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α _ ≪≫
      Functor.associator _ _ _)
    {τ : F₀ ⋙ F₁ ⟶ F₀ ⋙ F₁} {τ' : F₀' ⋙ F₁' ⟶ F₀' ⋙ F₁'}
    (h : Functor.whiskerRight τ K₂ ≫ γ.hom = γ.hom ≫ Functor.whiskerLeft K₀ τ') (X : 𝒜₀) :
    K₂.map (τ.app X) ≫ β.hom.app (F₀.obj X) ≫ F₁'.map (α.hom.app X) =
      β.hom.app (F₀.obj X) ≫ F₁'.map (α.hom.app X) ≫ τ'.app (K₀.obj X) := by
  subst hγ
  have e := NatTrans.congr_app h X
  simpa using e

end Pointwise

/-! ### Brundan's data along content equalities -/

section BrundanOfEq

open scoped Classical

variable {I : Type} {n : ℕ} {Λ' : Fin n → I →₀ ℕ} {C : QuantumGroup.CartanDatum I}
  {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  (hRq : IsRouquierQ C Q) (hsym : KLRSymm Q) (i : I)

/-- **Brundan's inversion data along content equalities** (Brundan, arXiv:1501.00350v1,
Definition 1.2; Webster, arXiv:1309.3796v3, Theorem 4.31): `blackBrundanInv` for `Fᵢ` along
`{i} + μ = β` and `{i} + β = δ`, at a right module over `T^λ_β`. -/
def blackBrundanInvOfEq {μ β δ : Multiset I} (h₀ : ({i} : Multiset I) + μ = β)
    (h₁ : ({i} : Multiset I) + β = δ) (N : ModuleCat.{0} (TensorProductAlgebra k Q Λ' β)ᵐᵒᵖ) :
    BrundanInv ((NatTrans.functorSigma (blackAdjOfEq Q Λ' i h₁).unit
        (indCrossOfEq Λ' hsym i i h₀ h₁ h₀ h₁) (blackAdjOfEq Q Λ' i h₀).counit).app N)
      (fun m => (powComp (indDotOfEq Q Λ' i h₀) m).app ((blackEOfEq Q Λ' i h₀).obj N) ≫
        (blackAdjOfEq Q Λ' i h₀).counit.app N)
      (fun m => (blackAdjOfEq Q Λ' i h₁).unit.app N ≫
        (blackEOfEq Q Λ' i h₁).map ((powComp (indDotOfEq Q Λ' i h₁) m).app N))
      (blackBrundanWeight (Λ := Λ') (C := C) i μ) := by
  subst h₀ h₁
  exact blackBrundanInv hRq hsym i μ N

/-- **The unit of `𝔈_i ⊣ 𝔉_i` is Brundan's leftward cup**, along content equalities (Webster,
arXiv:1309.3796v3, Theorem 4.31; Brundan, arXiv:1501.00350v1, (1.14), (1.18)). -/
theorem blackEFAdjunctionOfEq_unit_app {μ β δ : Multiset I} (h₀ : ({i} : Multiset I) + μ = β)
    (h₁ : ({i} : Multiset I) + β = δ) (N : ModuleCat.{0} (TensorProductAlgebra k Q Λ' β)ᵐᵒᵖ) :
    (blackEFAdjunctionOfEq Q Λ' i C hRq h₀).unit.app N =
      (blackBrundanInvOfEq hRq hsym i h₀ h₁ N).cupL := by
  subst h₀ h₁
  exact (blackBrundanInv_cupL hRq hsym i μ N).symm

end BrundanOfEq

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  {ν : Multiset I} {i : I}

set_option hygiene false in
local notation "TA" => TensorProductAlgebra k Q Λ ν
set_option hygiene false in
local notation "TAᵢ" => TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + ν)
set_option hygiene false in
local notation "TPp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀)
set_option hygiene false in
local notation "TPpᵢ" =>
  TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (((Singleton.singleton i : Multiset I) + ν) + ν₀)
set_option hygiene false in
local notation "CB" => CapBimodule k Q Λ Λc j hj ν ν₀ L
set_option hygiene false in
local notation "CBᵢ" => CapBimodule k Q Λ Λc j hj ((Singleton.singleton i : Multiset I) + ν) ν₀ L
set_option hygiene false in
local notation "aT" => appendBlackTPAOp k Q Λ Λc j hj ν ν₀ i
set_option hygiene false in
local notation "OrdK" => ordTensor TPpᵐᵒᵖ TAᵐᵒᵖ (OpBimodule TA CB)
set_option hygiene false in
local notation "OrdKᵢ" => ordTensor TPpᵢᵐᵒᵖ TAᵢᵐᵒᵖ (OpBimodule TAᵢ CBᵢ)
set_option hygiene false in
local notation "pl" => plusLabels Λ Λc j hj
set_option hygiene false in
local notation "ph" => plusWeight_assoc ν ν₀ i
set_option hygiene false in
local notation "eT" => appendBlackTPAOp_eq_ofEq k Q Λ Λc j hj ν₀ ν i
set_option hygiene false in
local notation "Fᵖ" => blackFOfEq Q (plusLabels Λ Λc j hj) i (plusWeight_assoc ν ν₀ i)
set_option hygiene false in
local notation "Eᵖ" => blackEOfEq Q (plusLabels Λ Λc j hj) i (plusWeight_assoc ν ν₀ i)

/-! ### Units and counits with `𝔉_i` on `T^{λ⁺}` given by `blackFOfEq` -/

section Generic

variable {D : CapAppendData k Q Λ Λc j hj ν₀ L ν i} {D' : CapFData k Q Λ Λc j hj ν₀ L ν i}
  (hD : ∀ c : CB, D'.bwd (Ind.tmul (unitGen aT) c) = D.iota c)

include hD

/-- **`K ∘ 𝔈_i ≅ 𝔈_i ∘ K` and `K ∘ 𝔉_i ≅ 𝔉_i ∘ K` carry unit to unit**, with `𝔉_i ⊣ 𝔈_i` on
`T^{λ⁺}` along `plusWeight_assoc` (Webster, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21). -/
theorem capOrdIsoOfEq_unit (M : ModuleCat.{0} TAᵐᵒᵖ) :
    (OrdK).map ((blackAdjunction.{0} Q Λ i ν).unit.app M) ≫
        (capEOrdIsoOfEq D).hom.app ((blackF Q Λ i ν).obj M) =
      (blackAdjOfEq Q pl i ph).unit.app ((OrdK).obj M) ≫
        (Eᵖ).map ((capFOrdIsoOfEq D').inv.app M) :=
  unit_isoWhiskerLeft_of_conjugate (indFunctorIsoOfEq eT) (resFunctorIsoOfEq.{0, 0} eT)
    (capEOrdIso D) (capFOrdIso D') (blackAdjunction.{0} Q Λ i ν)
    (InductionAlong.adjunction.{0, 0} aT) (blackAdjOfEq Q pl i ph)
    (conjugateEquiv_indFunctorIsoOfEq_inv eT) (capOrdIso_unit hD) M

/-- **`K ∘ 𝔈_i ≅ 𝔈_i ∘ K` and `K ∘ 𝔉_i ≅ 𝔉_i ∘ K` carry counit to counit**, with `𝔉_i ⊣ 𝔈_i`
on `T^{λ⁺}` along `plusWeight_assoc` (Webster, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21). -/
theorem capOrdIsoOfEq_counit (N : ModuleCat.{0} TAᵢᵐᵒᵖ) :
    (Fᵖ).map ((capEOrdIsoOfEq D).hom.app N) ≫ (blackAdjOfEq Q pl i ph).counit.app ((OrdKᵢ).obj N) =
      (capFOrdIsoOfEq D').inv.app ((blackE Q Λ i ν).obj N) ≫
        (OrdKᵢ).map ((blackAdjunction.{0} Q Λ i ν).counit.app N) :=
  counit_isoWhiskerLeft_of_conjugate (indFunctorIsoOfEq eT) (resFunctorIsoOfEq.{0, 0} eT)
    (capEOrdIso D) (capFOrdIso D') (blackAdjunction.{0} Q Λ i ν)
    (InductionAlong.adjunction.{0, 0} aT) (blackAdjOfEq Q pl i ph)
    (conjugateEquiv_indFunctorIsoOfEq_inv eT) (capOrdIso_counit hD) N

end Generic

/-! ### From `𝔈_i ⊣ 𝔉_i` on `T^{λ⁺}` along `plusWeight_assoc` -/

variable {D : CapAppendData k Q Λ Λc j hj ν₀ L ν i} {D' : CapFData k Q Λ Λc j hj ν₀ L ν i}
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

/-- **`CupCap.CapEFMateCompatible` from the statement along `plusWeight_assoc`** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.21, with Theorem 4.31): if the mate of the
inverse of `CupCap.capEOrdIsoOfEq` along `𝔈_i ⊣ 𝔉_i` and `blackEFAdjunctionOfEq` is
`CupCap.capFOrdIsoOfEq`, then `CupCap.CapEFMateCompatible` holds. -/
theorem capEFMateCompatible_of_ofEq
    (h : (mateEquiv (blackEFAdjunction Q Λ i ν C hRq) (blackEFAdjunctionOfEq Q pl i C hRq ph)
      (TwoSquare.mk _ _ _ _ (capEOrdIsoOfEq D).inv)).natTrans = (capFOrdIsoOfEq D').hom) :
    CapEFMateCompatible C hRq D D' :=
  mateEquiv_eq_of_isoWhiskerLeft (indFunctorIsoOfEq eT) (resFunctorIsoOfEq.{0, 0} eT)
    (capEOrdIso D) (capFOrdIso D') (blackEFAdjunction Q Λ i ν C hRq)
    (plusEFAdjunction k Q Λ Λc j hj ν₀ ν i C hRq) (blackEFAdjunctionOfEq Q pl i C hRq ph)
    (conjugateEquiv_plusEFAdjunction_resFunctorIsoOfEq ν i C hRq) h

/-! ### Brundan's uniqueness -/

set_option hygiene false in
local notation "νᵢ" => ((Singleton.singleton i : Multiset I) + ν)
set_option hygiene false in
local notation "CBᵢᵢ" => CapBimodule k Q Λ Λc j hj
  ((Singleton.singleton i : Multiset I) + ((Singleton.singleton i : Multiset I) + ν)) ν₀ L
set_option hygiene false in
local notation "aTᵢ" => appendBlackTPAOp k Q Λ Λc j hj νᵢ ν₀ i

section Brundan

variable {D₁ : CapAppendData k Q Λ Λc j hj ν₀ L νᵢ i} {D₁' : CapFData k Q Λ Λc j hj ν₀ L νᵢ i}

/-- **`CupCap.CapEFMateCompatible` by Brundan's uniqueness** (Webster, arXiv:1309.3796v3, §7.3,
proof of Proposition 7.21, with Theorem 4.31; Brundan, arXiv:1501.00350v1, Definition 1.2,
(1.14), (1.18)): if the isomorphisms `K ∘ 𝔉_i ≅ 𝔉_i ∘ K` at `ν` and at `{i} + ν` match the parts
for `𝔈_i` on generators and carry the dots and the crossing to those on the `λ⁺` side, then the
mate of the inverse of `K ∘ 𝔈_i ≅ 𝔈_i ∘ K` along `𝔈_i ⊣ 𝔉_i` is `K ∘ 𝔉_i ≅ 𝔉_i ∘ K`. Both units
of `𝔈_i ⊣ 𝔉_i` are Brundan's leftward cups with normalisation `1`. -/
theorem capEFMateCompatible_of_brundan (hsym : KLRSymm Q)
    (hD : ∀ c : CB, D'.bwd (Ind.tmul (unitGen aT) c) = D.iota c)
    (hD₁ : ∀ c : CBᵢ, D₁'.bwd (Ind.tmul (unitGen aTᵢ) c) = D₁.iota c)
    (hdot : (Functor.whiskerRight (indDotOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = _)) OrdKᵢ :
        blackF Q Λ i ν ⋙ OrdKᵢ ⟶ blackF Q Λ i ν ⋙ OrdKᵢ) ≫ (capFOrdIsoOfEq D').hom =
      (capFOrdIsoOfEq D').hom ≫ Functor.whiskerLeft OrdK (indDotOfEq Q pl i ph))
    (hdot₁ : (Functor.whiskerRight (indDotOfEq Q Λ i (rfl : ({i} : Multiset I) + νᵢ = _))
          (ordTensor (TensorProductAlgebra k Q pl
            (((Singleton.singleton i : Multiset I) + νᵢ) + ν₀))ᵐᵒᵖ
            (TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + νᵢ))ᵐᵒᵖ
            (OpBimodule (TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + νᵢ))
              CBᵢᵢ)) :
        blackF Q Λ i νᵢ ⋙ _ ⟶ blackF Q Λ i νᵢ ⋙ _) ≫ (capFOrdIsoOfEq D₁').hom =
      (capFOrdIsoOfEq D₁').hom ≫ Functor.whiskerLeft OrdKᵢ
        (indDotOfEq Q pl i (plusWeight_assoc νᵢ ν₀ i)))
    (hcross : (Functor.whiskerRight (indCrossOfEq Λ hsym i i rfl rfl rfl rfl)
          (ordTensor (TensorProductAlgebra k Q pl
            (((Singleton.singleton i : Multiset I) + νᵢ) + ν₀))ᵐᵒᵖ
            (TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + νᵢ))ᵐᵒᵖ
            (OpBimodule (TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + νᵢ))
              CBᵢᵢ)) :
        (blackF Q Λ i ν ⋙ blackF Q Λ i νᵢ) ⋙ _ ⟶ (blackF Q Λ i ν ⋙ blackF Q Λ i νᵢ) ⋙ _) ≫
        (capFCompIsoOfEq D' D₁').hom =
      (capFCompIsoOfEq D' D₁').hom ≫ Functor.whiskerLeft OrdK
        (indCrossOfEq pl hsym i i ph (plusWeight_assoc νᵢ ν₀ i) ph
          (plusWeight_assoc νᵢ ν₀ i))) :
    CapEFMateCompatible C hRq D D' := by
  refine capEFMateCompatible_of_ofEq C hRq ?_
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  exact mateEquiv_eq_of_brundan
    (a₀ := blackAdjOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = _))
    (a₁ := blackAdjOfEq Q Λ i (rfl : ({i} : Multiset I) + νᵢ = _))
    (a₀' := blackAdjOfEq Q pl i ph) (a₁' := blackAdjOfEq Q pl i (plusWeight_assoc νᵢ ν₀ i))
    (pF₀ := capFOrdIsoOfEq D') (pE₀ := capEOrdIsoOfEq D)
    (pF₁ := capFOrdIsoOfEq D₁') (pE₁ := capEOrdIsoOfEq D₁)
    (capOrdIsoOfEq_unit hD₁) (capOrdIsoOfEq_counit hD)
    (app_comm_of_whisker_comp _ _ _ rfl hcross)
    (app_comm_of_whisker _ hdot) (app_comm_of_whisker _ hdot₁)
    (blackEFAdjunction Q Λ i ν C hRq) (blackEFAdjunctionOfEq Q pl i C hRq ph)
    (fun M => blackBrundanInv hRq hsym i ν M)
    (fun N => blackBrundanInvOfEq hRq hsym i ph (plusWeight_assoc νᵢ ν₀ i) N)
    (fun _ => 1)
    (fun M => by rw [one_smul]; exact (blackBrundanInv_cupL hRq hsym i ν M).symm)
    (fun N => by rw [one_smul]; exact blackEFAdjunctionOfEq_unit_app hRq hsym i ph _ N)

end Brundan

end Categorification.Stendhal.CupCap
