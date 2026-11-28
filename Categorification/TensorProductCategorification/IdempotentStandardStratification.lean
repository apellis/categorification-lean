/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.IdempotentStratumQuotient

/-!
# Standard stratifications of module categories by idempotents

I. Losev, B. Webster, *On uniqueness of tensor products of irreducible categorifications*,
arXiv:1303.1336v3, Definition 2.1, for the category of modules over a ring `A` with orthogonal
idempotents `e : T → A` summing to `1`, labelled by `β : T → Ξ₀` in a poset (to be applied to
Webster's algebras `T^λ`, arXiv:1309.3796v3, Corollary 5.27). We work in `ModuleCat A` (all
modules).

* `SimpleLabel A`: the isomorphism classes of simple `A`-modules, as maximal left ideals `I` up
  to `A ⧸ I ≅ A ⧸ J`; `SimpleLabel.simple l = A ⧸ I`.
* `simpleLabelling`: the `SimpleLabelling` of Definition 2.1, with values in the finite poset
  `Set.range β`: `ρ(L)` is the greatest label `β t` with `e(t) L ≠ 0`, which exists under the
  standard-quotient hypothesis `HasStandardQuotients` (`exists_isGreatest_labelSupport`). The
  finiteness of the set of labels is an input (`Finite (SimpleLabel A)`; for a
  finite-dimensional algebra it is the finiteness of the set of simple modules).
* `labelStratumQuotient`, `labelStandardization`, `labelStandardizationAdjunction`,
  `labelStratumQuotient_isLocalization`: the functors `π_ξ` and `Δ_ξ ⊣ π_ξ` of Definition 2.1
  on `C_{≤ξ} = simpleLabelling.le ξ`, from `stratumQuotient` and induction along the corner of
  the stratum `ξ`.
* `idempotentStandardStratification`: the `StandardStratification`, from the exactness of
  `Δ_ξ` (`preservesMono`), the projective covers and the condition on projectives
  (`exists_epi`), which are inputs.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe u

noncomputable section

/-! ### Transport of a localization along an equality of full subcategories -/

section Transport

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D]

/-- Equal full subcategories are equivalent, by `ιOfLE` in both directions. -/
@[simps]
def fullSubcategoryEquivOfEq {P Q : ObjectProperty C} (h : P = Q) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := ObjectProperty.ιOfLE h.le
  inverse := ObjectProperty.ιOfLE h.ge
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)

/-- A localization of `Q` at the morphisms that are isomorphisms modulo a Serre class `Q'` is,
through `P = Q`, a localization of `P` at the morphisms that are isomorphisms modulo the
corresponding Serre class `P'`. -/
theorem isLocalization_ιOfLE_comp {P Q : ObjectProperty C} (h : P = Q) [P.IsSerreClass]
    [Q.IsSerreClass] {P' : ObjectProperty P.FullSubcategory}
    {Q' : ObjectProperty Q.FullSubcategory} [P'.IsSerreClass] [Q'.IsSerreClass]
    (h' : ∀ X : P.FullSubcategory, P' X ↔ Q' ((ObjectProperty.ιOfLE h.le).obj X))
    (L : Q.FullSubcategory ⥤ D) [L.IsLocalization Q'.isoModSerre] :
    (ObjectProperty.ιOfLE h.le ⋙ L).IsLocalization P'.isoModSerre := by
  subst h
  obtain rfl : P' = Q' := funext fun X => propext (h' X)
  exact Functor.IsLocalization.of_iso _ (L₁ := L) (NatIso.ofComponents (fun _ => Iso.refl _))

end Transport

/-! ### Labels of simple modules -/

section Labels

variable (A : Type u) [Ring A]

/-- Maximal left ideals with isomorphic quotients. -/
def maximalIdealSetoid : Setoid {I : Ideal A // I.IsMaximal} where
  r I J := Nonempty ((A ⧸ I.1) ≃ₗ[A] (A ⧸ J.1))
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- **The isomorphism classes of simple `A`-modules**: maximal left ideals `I` up to
`A ⧸ I ≅ A ⧸ J`. -/
def SimpleLabel : Type u := Quotient (maximalIdealSetoid A)

variable {A}

/-- The simple module `A ⧸ I` of a label. -/
def SimpleLabel.simple (l : SimpleLabel A) : ModuleCat.{u} A :=
  ModuleCat.of A (A ⧸ (Quotient.out l : {I : Ideal A // I.IsMaximal}).1)

/-- The module of a label is simple. -/
instance SimpleLabel.isSimpleModule (l : SimpleLabel A) : IsSimpleModule A l.simple :=
  isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 (Quotient.out l).2)

/-- The module of a label is a simple object. -/
instance SimpleLabel.simple_simple (l : SimpleLabel A) : Simple l.simple :=
  (simple_iff_isSimpleModule' _).2 inferInstance

/-- Every simple module is isomorphic to the simple module of a label. -/
theorem SimpleLabel.exists_iso (X : ModuleCat.{u} A) (hX : Simple X) :
    ∃ l : SimpleLabel A, Nonempty (X ≅ l.simple) := by
  have : IsSimpleModule A X := (simple_iff_isSimpleModule' X).1 hX
  obtain ⟨I, hI, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
  obtain ⟨g⟩ := Quotient.mk_out (s := maximalIdealSetoid A) ⟨I, hI⟩
  exact ⟨Quotient.mk _ ⟨I, hI⟩, ⟨(f.trans g.symm).toModuleIso⟩⟩

/-- Labels with isomorphic simple modules are equal. -/
theorem SimpleLabel.eq_of_iso (l l' : SimpleLabel A) (h : Nonempty (l.simple ≅ l'.simple)) :
    l = l' := by
  obtain ⟨i⟩ := h
  exact Quotient.out_equiv_out.1 ⟨i.toLinearEquiv⟩

end Labels

/-! ### The labelling by greatest labels -/

section Labelling

variable {A : Type u} [Ring A] {T : Type*} [Fintype T] (e : T → A) {Ξ₀ : Type u}
  [PartialOrder Ξ₀] (β : T → Ξ₀) {S : T → ModuleCat.{u} A}

omit [Fintype T] [PartialOrder Ξ₀] in
/-- The label support of a module lies in the range of `β`. -/
theorem labelSupport_subset_range (M : ModuleCat.{u} A) : labelSupport e β M ⊆ Set.range β := by
  rintro _ ⟨t, rfl, -⟩
  exact ⟨t, rfl⟩

variable {e β} (hsum : ∑ t, e t = 1) (hK : HasStandardQuotients e β S)

/-- The greatest label `ρ(L) ∈ Set.range β` of the simple module of a label. -/
def greatestLabel (l : SimpleLabel A) : Set.range β :=
  ⟨(exists_isGreatest_labelSupport hsum hK l.simple).choose,
    labelSupport_subset_range e β _ (exists_isGreatest_labelSupport hsum hK l.simple).choose_spec.1⟩

/-- `ρ(L)` is the greatest label of `L`. -/
theorem isGreatest_greatestLabel (l : SimpleLabel A) :
    IsGreatest (labelSupport e β l.simple) (greatestLabel hsum hK l).1 :=
  (exists_isGreatest_labelSupport hsum hK l.simple).choose_spec

/-- **The labelling of Losev–Webster, Definition 2.1**, for modules over `A` stratified by
idempotents: labels are the simple modules up to isomorphism, with values in the finite poset
`Set.range β`, and `ρ(L)` is the greatest label of `L`. The finiteness of the set of labels is
the input `hfin`. -/
def simpleLabelling (hfin : Finite (SimpleLabel A)) :
    SimpleLabelling (ModuleCat.{u} A) (Set.range β) where
  Λ := SimpleLabel A
  simple := SimpleLabel.simple
  isSimple _ := inferInstance
  exists_iso := SimpleLabel.exists_iso
  eq_of_iso := SimpleLabel.eq_of_iso
  ρ := greatestLabel hsum hK
  finite_fibre _ := Set.toFinite _
  finite_gt _ := Set.toFinite _
  finite_lt _ := Set.toFinite _

variable (hfin : Finite (SimpleLabel A))

/-- `ρ(λ)` is the greatest label of `L(λ)`, for the labels `β` corestricted to their range. -/
theorem isGreatest_simpleLabelling (l : (simpleLabelling hsum hK hfin).Λ) :
    IsGreatest (labelSupport e (Set.rangeFactorization β) ((simpleLabelling hsum hK hfin).simple l))
      ((simpleLabelling hsum hK hfin).ρ l) := by
  obtain ⟨⟨t, ht, m, hm⟩, hub⟩ := isGreatest_greatestLabel hsum hK l
  refine ⟨⟨t, Subtype.ext ht, m, hm⟩, ?_⟩
  rintro x ⟨t', rfl, m', hm'⟩
  exact hub ⟨t', rfl, m', hm'⟩

variable (he : ∀ t, IsIdempotentElem (e t))

include he in
/-- `C_{≤ξ}` of the labelling is `supportedIn e β (Iic ξ)`. -/
theorem simpleLabelling_le (ξ : Set.range β) :
    (simpleLabelling hsum hK hfin).le ξ = supportedIn e β (Set.Iic ξ.1) :=
  le_eq_supportedIn_Iic (β := Set.rangeFactorization β) he _
    (isGreatest_simpleLabelling hsum hK hfin) ξ

include he in
/-- `C_{<ξ}` of the labelling is `supportedIn e β (Iio ξ)`. -/
theorem simpleLabelling_lt (ξ : Set.range β) :
    (simpleLabelling hsum hK hfin).lt ξ = supportedIn e β (Set.Iio ξ.1) :=
  lt_eq_supportedIn_Iio (β := Set.rangeFactorization β) he _
    (isGreatest_simpleLabelling hsum hK hfin) ξ

include he in
/-- `C_{≤ξ}` of the labelling is a Serre class. -/
theorem isSerreClass_simpleLabelling_le (ξ : Set.range β) :
    ((simpleLabelling hsum hK hfin).le ξ).IsSerreClass :=
  isSerreClass_le (β := Set.rangeFactorization β) he _ (isGreatest_simpleLabelling hsum hK hfin) ξ

include he in
/-- `C_{<ξ}` is a Serre class inside `C_{≤ξ}`. -/
theorem isSerreClass_simpleLabelling_ltIn (ξ : Set.range β)
    [((simpleLabelling hsum hK hfin).le ξ).IsSerreClass] :
    ((simpleLabelling hsum hK hfin).ltIn ξ).IsSerreClass :=
  isSerreClass_ltIn (β := Set.rangeFactorization β) he _ (isGreatest_simpleLabelling hsum hK hfin) ξ

end Labelling

/-! ### The functors `π_ξ` and `Δ_ξ` -/

section Strata

variable {A : Type u} [Ring A] {T : Type*} [Fintype T] {e : T → A} {Ξ₀ : Type u}
  [PartialOrder Ξ₀] {β : T → Ξ₀} {S : T → ModuleCat.{u} A} (hsum : ∑ t, e t = 1)
  (hK : HasStandardQuotients e β S) (hfin : Finite (SimpleLabel A))
  (he : OrthogonalIdempotents e)

/-- `C_{≤ξ}` of the labelling is the category of modules supported in `Iic ξ`. -/
def labelStratumEquiv (ξ : Set.range β) :
    ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory ≌
      (supportedIn.{u, u} e β (Set.Iic ξ.1)).FullSubcategory :=
  fullSubcategoryEquivOfEq (simpleLabelling_le hsum hK hfin he.idem ξ)

/-- **The quotient functor** `π_ξ : C_{≤ξ} ⥤ ModuleCat (ē_ξ (A ⧸ I_ξ) ē_ξ)`, `M ↦ e_ξ M`
(Losev–Webster, arXiv:1303.1336v3, Definition 2.1). -/
def labelStratumQuotient (ξ : Set.range β) :
    ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory ⥤
      ModuleCat.{u} (StratumCorner β ξ.1 he) :=
  (labelStratumEquiv hsum hK hfin he ξ).functor ⋙ stratumQuotient β ξ.1 he

/-- **The standardization functor** `Δ_ξ = (A ⧸ I_ξ) ē_ξ ⊗_{E_ξ} -` (Losev–Webster,
arXiv:1303.1336v3, Definition 2.1). -/
def labelStandardization (ξ : Set.range β) :
    ModuleCat.{u} (StratumCorner β ξ.1 he) ⥤
      ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory :=
  (InductionAlong.functor.{u, u} (stratumCornerIncl β ξ.1 he) ⋙
    (stratumEquivalence e β ξ.1).functor) ⋙ (labelStratumEquiv hsum hK hfin he ξ).inverse

/-- **`Δ_ξ ⊣ π_ξ`**. -/
def labelStandardizationAdjunction (ξ : Set.range β) :
    labelStandardization hsum hK hfin he ξ ⊣ labelStratumQuotient hsum hK hfin he ξ :=
  ((InductionAlong.adjunction.{u, u} (stratumCornerIncl β ξ.1 he)).comp
    (stratumEquivalence e β ξ.1).toAdjunction).comp
    (labelStratumEquiv hsum hK hfin he ξ).symm.toAdjunction

/-- **`π_ξ` is the quotient `C_{≤ξ} → C_{≤ξ}/C_{<ξ}`** (Losev–Webster, arXiv:1303.1336v3,
Definition 2.1), from `stratumQuotient_isLocalization`. -/
theorem labelStratumQuotient_isLocalization (ξ : Set.range β)
    [((simpleLabelling hsum hK hfin).le ξ).IsSerreClass]
    [((simpleLabelling hsum hK hfin).ltIn ξ).IsSerreClass] :
    (labelStratumQuotient hsum hK hfin he ξ).IsLocalization
      ((simpleLabelling hsum hK hfin).ltIn ξ).isoModSerre := by
  have := isSerreClass_supportedIn e β he.idem (Set.Iic ξ.1)
  have := isSerreClass_supportedLtIn β ξ.1 he
  have := stratumQuotient_isLocalization β ξ.1 he
  exact isLocalization_ιOfLE_comp (simpleLabelling_le hsum hK hfin he.idem ξ)
    (Q' := supportedLtIn e β ξ.1) (fun X => by
      change (simpleLabelling hsum hK hfin).lt ξ X.obj ↔ supportedIn e β (Set.Iio ξ.1) X.obj
      rw [simpleLabelling_lt hsum hK hfin he.idem]) _

/-- `Δ_ξ` preserves monomorphisms when induction along the corner of the stratum `ξ` does. -/
theorem labelStandardization_preservesMonomorphisms (ξ : Set.range β)
    (hmono : (InductionAlong.functor.{u, u} (stratumCornerIncl β ξ.1 he) ⋙
      (stratumEquivalence e β ξ.1).functor).PreservesMonomorphisms) :
    (labelStandardization hsum hK hfin he ξ).PreservesMonomorphisms := by
  unfold labelStandardization
  infer_instance

/-- **The standard stratification of `A`-modules by idempotents** (Losev–Webster,
arXiv:1303.1336v3, Definition 2.1), for orthogonal idempotents `e(t)` summing to `1`, labelled
by `β`, under the standard-quotient hypothesis (K). The functors `π_ξ`, `Δ_ξ ⊣ π_ξ` and the
labelling are constructed; the inputs are the finiteness of the set of simple modules, the
exactness of `Δ_ξ` (`hmono`), the projective covers `P(λ) ⟶ L(λ)` and
`P_ξ(λ) ⟶ π_ξ L(λ)`, and the condition on projectives (`exists_epi`). -/
def idempotentStandardStratification
    [∀ ξ, ((simpleLabelling hsum hK hfin).le ξ).IsSerreClass]
    [∀ ξ, ((simpleLabelling hsum hK hfin).ltIn ξ).IsSerreClass]
    (hmono : ∀ ξ : Set.range β, (InductionAlong.functor.{u, u} (stratumCornerIncl β ξ.1 he) ⋙
      (stratumEquivalence e β ξ.1).functor).PreservesMonomorphisms)
    (proj : SimpleLabel A → ModuleCat.{u} A) (projCover : ∀ l, proj l ⟶ l.simple)
    (isProjectiveCover : ∀ l, IsProjectiveCover (projCover l))
    (subProj : ∀ l, ModuleCat.{u} (StratumCorner β (greatestLabel hsum hK l).1 he))
    (subProjCover : ∀ l, subProj l ⟶ (labelStratumQuotient hsum hK hfin he _).obj
      ⟨l.simple, (simpleLabelling hsum hK hfin).le_simple l⟩)
    (isSubProjectiveCover : ∀ l, IsProjectiveCover (subProjCover l))
    (exists_epi : ∀ l, ∃ f : proj l ⟶
        ((labelStandardization hsum hK hfin he (greatestLabel hsum hK l)).obj (subProj l)).obj,
      Epi f ∧ HasFiltration (fun X => ∃ l', greatestLabel hsum hK l < greatestLabel hsum hK l' ∧
        Nonempty (X ≅ ((labelStandardization hsum hK hfin he
          (greatestLabel hsum hK l')).obj (subProj l')).obj)) (kernel f)) :
    StandardStratification (simpleLabelling hsum hK hfin) where
  Sub ξ := ModuleCat.{u} (StratumCorner β ξ.1 he)
  π := labelStratumQuotient hsum hK hfin he
  isLocalization ξ := labelStratumQuotient_isLocalization hsum hK hfin he ξ
  Δ := labelStandardization hsum hK hfin he
  adj := labelStandardizationAdjunction hsum hK hfin he
  preservesMono ξ := labelStandardization_preservesMonomorphisms hsum hK hfin he ξ (hmono ξ)
  proj := proj
  projCover := projCover
  isProjectiveCover := isProjectiveCover
  subProj := subProj
  subProjCover := subProjCover
  isSubProjectiveCover := isSubProjectiveCover
  exists_epi := exists_epi

end Strata

end

end Categorification.TensorProductCategorification
