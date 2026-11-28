/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.IdempotentStandardStratification
import Categorification.TensorProductCategorification.StratificationTransport
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Relabelling standard stratifications

I. Losev, B. Webster, *On uniqueness of tensor products of irreducible categorifications*,
arXiv:1303.1336v3, Definition 2.1. The labels of a standardly stratified category may be moved
into a larger poset `Ξ'` along a map `f : Ξ → Ξ'` that is an order embedding on the labels of the
simple objects. The strata of `Ξ'` that receive no label are zero: `C_{<η} = C_{≤η}`, and the
localization `C_{≤η}/C_{<η}` is the category with one object and one morphism, realized as the
product of the empty family of categories. In general the stratum at `η` is the product of the
strata `C_ξ` over the labels `ξ` with `f ξ = η`, of which there is at most one.

## Main definitions and results

* `piSubsingletonEquivalence`: a product of categories over a subsingleton index set is its
  factor.
* `isZero_pi_of_isEmpty`: the product of the empty family is the zero category.
* `isLocalization_of_isEmpty`, `isRightAdjoint_of_isEmpty`: a functor from an abelian category
  to the product of the empty family is the localization at the morphisms that are isomorphisms
  modulo a Serre class containing every object, and it has a fully faithful left adjoint.
* `SimpleLabelling.relabel`: the labelling `f ∘ ρ`.
* `StandardStratification.relabel`: the standard stratification for `f ∘ ρ`.
* `SimpleLabelling.ofIsZero`, `StandardStratification.ofIsZero`: the standard stratification of
  a zero category, with no labels.
* `StratifiedLabelling`: a labelling with its Serre classes and a standard stratification.
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits ZeroObject

universe w w' v u v' u'

/-! ### Products over a subsingleton or empty index set -/

section Subsingleton

variable {J : Type w} [Subsingleton J] (j₀ : J) (𝒞 : J → Type u) [∀ j, Category.{v} (𝒞 j)]

instance : (Pi.eval 𝒞 j₀).Full where
  map_surjective {M N} h :=
    ⟨fun j => Eq.rec (motive := fun j _ => M j ⟶ N j) h (Subsingleton.elim j₀ j), rfl⟩

instance : (Pi.eval 𝒞 j₀).Faithful where
  map_injective {M N} f g h := funext fun j => by
    obtain rfl := Subsingleton.elim j₀ j
    exact h

instance : (Pi.eval 𝒞 j₀).EssSurj where
  mem_essImage N :=
    ⟨fun j => Eq.rec (motive := fun j _ => 𝒞 j) N (Subsingleton.elim j₀ j), ⟨Iso.refl _⟩⟩

instance : (Pi.eval 𝒞 j₀).IsEquivalence where

/-- **A product of categories over a subsingleton index set** is its factor at `j₀`. -/
def piSubsingletonEquivalence : (∀ j, 𝒞 j) ≌ 𝒞 j₀ := (Pi.eval 𝒞 j₀).asEquivalence

end Subsingleton

section Empty

variable {J : Type w} [IsEmpty J] {𝒞 : J → Type u} [∀ j, Category.{v} (𝒞 j)]

/-- Every morphism of the product of the empty family is an isomorphism. -/
theorem isIso_of_isEmpty {M N : ∀ j, 𝒞 j} (g : M ⟶ N) : IsIso g :=
  ⟨⟨fun j => isEmptyElim j, funext fun j => isEmptyElim j, funext fun j => isEmptyElim j⟩⟩

/-- Morphisms of the product of the empty family are equal. -/
theorem hom_ext_of_isEmpty {M N : ∀ j, 𝒞 j} (g g' : M ⟶ N) : g = g' :=
  funext fun j => isEmptyElim j

/-- Every object of the product of the empty family is zero. -/
theorem isZero_pi_of_isEmpty (M : ∀ j, 𝒞 j) : IsZero M :=
  ⟨fun _ => ⟨⟨⟨fun j => isEmptyElim j⟩, fun _ => hom_ext_of_isEmpty _ _⟩⟩,
    fun _ => ⟨⟨⟨fun j => isEmptyElim j⟩, fun _ => hom_ext_of_isEmpty _ _⟩⟩⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : D ⥤ ∀ j, 𝒞 j)

/-- The constant functor at a zero object, from the product of the empty family. -/
noncomputable abbrev zeroOfIsEmpty : (∀ j, 𝒞 j) ⥤ D := (Functor.const _).obj 0

/-- **The zero object is left adjoint** to any functor to the product of the empty family. -/
noncomputable def adjunctionOfIsEmpty : zeroOfIsEmpty (𝒞 := 𝒞) (D := D) ⊣ F :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun _ := fun j => isEmptyElim j
          invFun _ := 0
          left_inv _ := (isZero_zero D).eq_of_src _ _
          right_inv _ := hom_ext_of_isEmpty _ _ }
      homEquiv_naturality_left_symm _ _ := (isZero_zero D).eq_of_src _ _
      homEquiv_naturality_right _ _ := hom_ext_of_isEmpty _ _ }

instance : (zeroOfIsEmpty (𝒞 := 𝒞) (D := D)).Full where
  map_surjective _ := ⟨fun j => isEmptyElim j, (isZero_zero D).eq_of_src _ _⟩

instance : (zeroOfIsEmpty (𝒞 := 𝒞) (D := D)).Faithful where
  map_injective _ := hom_ext_of_isEmpty _ _

/-- A functor to the product of the empty family is a right adjoint. -/
theorem isRightAdjoint_of_isEmpty : F.IsRightAdjoint :=
  ⟨_, ⟨adjunctionOfIsEmpty F⟩⟩

/-- **A functor to the product of the empty family is the localization** at the morphisms that
are isomorphisms modulo a Serre class containing every object. -/
theorem isLocalization_of_isEmpty (P : ObjectProperty D) [P.IsSerreClass] (hP : ∀ X, P X) :
    F.IsLocalization P.isoModSerre := by
  have h : (MorphismProperty.isomorphisms _).inverseImage F = P.isoModSerre := by
    ext X Y g
    simp only [MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff,
      ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
      ObjectProperty.epiModSerre_iff]
    exact ⟨fun _ => ⟨hP _, hP _⟩, fun _ => isIso_of_isEmpty _⟩
  rw [← h]
  exact (adjunctionOfIsEmpty F).isLocalization'

omit [Abelian D] in
/-- Any functor from the product of the empty family preserves monomorphisms. -/
theorem preservesMonomorphisms_of_isEmpty (G : (∀ j, 𝒞 j) ⥤ D) : G.PreservesMonomorphisms where
  preserves g _ := by
    have := isIso_of_isEmpty g
    infer_instance

end Empty

/-! ### Relabelling a labelling -/

section Relabel

variable {C : Type u} [Category.{v} C] [Abelian C] {Ξ Ξ' : Type w} [PartialOrder Ξ]
  [PartialOrder Ξ'] (σ : SimpleLabelling C Ξ) (f : Ξ → Ξ')
  (hf : ∀ l l', f (σ.ρ l) ≤ f (σ.ρ l') ↔ σ.ρ l ≤ σ.ρ l')
  (hgt : ∀ η : Ξ', {η' | η < η'}.Finite) (hlt : ∀ η : Ξ', {η' | η' < η}.Finite)

include hf in
/-- Labels of simple objects with the same image under `f` are equal. -/
theorem rho_eq_of_map_eq {l l' : σ.Λ} (h : f (σ.ρ l) = f (σ.ρ l')) : σ.ρ l = σ.ρ l' :=
  le_antisymm ((hf l l').1 h.le) ((hf l' l).1 h.ge)

include hf in
/-- `f` reflects the strict order on the labels of simple objects. -/
theorem map_rho_lt_iff (l l' : σ.Λ) : f (σ.ρ l) < f (σ.ρ l') ↔ σ.ρ l < σ.ρ l' := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hf, hf]

/-- **The relabelled labelling** `f ∘ ρ`, for `f` an order embedding on the labels of the
simple objects and `Ξ'` with finite upper and lower intervals. -/
@[simps]
def SimpleLabelling.relabel : SimpleLabelling C Ξ' where
  Λ := σ.Λ
  simple := σ.simple
  isSimple := σ.isSimple
  exists_iso := σ.exists_iso
  eq_of_iso := σ.eq_of_iso
  ρ l := f (σ.ρ l)
  finite_fibre η := by
    by_cases h : ∃ l₀, f (σ.ρ l₀) = η
    · obtain ⟨l₀, rfl⟩ := h
      exact (σ.finite_fibre (σ.ρ l₀)).subset fun l hl =>
        rho_eq_of_map_eq σ f hf (Set.mem_singleton_iff.1 hl)
    · convert Set.finite_empty
      ext l
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hl => h ⟨l, hl⟩
  finite_gt := hgt
  finite_lt := hlt

/-- The labels `ξ` of simple objects with `f ξ = η`; there is at most one. -/
def relabelFibre (η : Ξ') : Type w := {ξ : Ξ // f ξ = η ∧ ∃ l, σ.ρ l = ξ}

include hf in
/-- The fibre of `η` has at most one element. -/
theorem subsingleton_relabelFibre (η : Ξ') : Subsingleton (relabelFibre σ f η) := by
  refine ⟨fun ⟨ξ, h, l, hl⟩ ⟨ξ', h', l', hl'⟩ => Subtype.ext ?_⟩
  subst hl hl'
  exact rho_eq_of_map_eq σ f hf (h.trans h'.symm)

/-- The label of `l`, as an element of its fibre. -/
def relabelFibre.ofLabel (l : σ.Λ) : relabelFibre σ f (f (σ.ρ l)) := ⟨σ.ρ l, rfl, l, rfl⟩

/-- Along a label `ξ` of the fibre of `η`, `C'_{≤η} = C_{≤ξ}`. -/
theorem relabel_le_eq {η : Ξ'} (ξ : relabelFibre σ f η) :
    (σ.relabel f hf hgt hlt).le η = σ.le ξ.1 := by
  obtain ⟨_, rfl, l, rfl⟩ := ξ
  unfold SimpleLabelling.le
  congr 1
  funext L
  exact propext ⟨fun ⟨l', h, i⟩ => ⟨l', (hf l' l).1 h, i⟩, fun ⟨l', h, i⟩ => ⟨l', (hf l' l).2 h, i⟩⟩

/-- Along a label `ξ` of the fibre of `η`, `C'_{<η} = C_{<ξ}`. -/
theorem relabel_lt_eq {η : Ξ'} (ξ : relabelFibre σ f η) :
    (σ.relabel f hf hgt hlt).lt η = σ.lt ξ.1 := by
  obtain ⟨_, rfl, l, rfl⟩ := ξ
  unfold SimpleLabelling.lt
  congr 1
  funext L
  exact propext ⟨fun ⟨l', h, i⟩ => ⟨l', (map_rho_lt_iff σ f hf l' l).1 h, i⟩,
    fun ⟨l', h, i⟩ => ⟨l', (map_rho_lt_iff σ f hf l' l).2 h, i⟩⟩

/-- At a point `η` that is the image of no label, `C_{<η}` is all of `C_{≤η}`. -/
theorem relabel_ltIn_of_isEmpty {η : Ξ'} (hη : IsEmpty (relabelFibre σ f η))
    (X : ((σ.relabel f hf hgt hlt).le η).FullSubcategory) :
    (σ.relabel f hf hgt hlt).ltIn η X := by
  intro L hL
  obtain ⟨l, hl, i⟩ := X.2 L hL
  refine ⟨l, lt_of_le_of_ne hl fun h => hη.false ⟨σ.ρ l, h, l, rfl⟩, i⟩

end Relabel

/-! ### Relabelling a standard stratification -/

section RelabelStratification

variable {C : Type u} [Category.{v} C] [Abelian C] {Ξ Ξ' : Type w} [PartialOrder Ξ]
  [PartialOrder Ξ'] {σ : SimpleLabelling C Ξ} [∀ ξ, (σ.le ξ).IsSerreClass]
  [∀ ξ, (σ.ltIn ξ).IsSerreClass] (S : StandardStratification.{w, v, u, v', u'} σ) (f : Ξ → Ξ')
  (hf : ∀ l l', f (σ.ρ l) ≤ f (σ.ρ l') ↔ σ.ρ l ≤ σ.ρ l')
  (hgt : ∀ η : Ξ', {η' | η < η'}.Finite) (hlt : ∀ η : Ξ', {η' | η' < η}.Finite)
  [∀ η, ((σ.relabel f hf hgt hlt).le η).IsSerreClass]
  [∀ η, ((σ.relabel f hf hgt hlt).ltIn η).IsSerreClass]

local notation "σ'" => σ.relabel f hf hgt hlt

/-- The stratum at `η`: the product of the strata `C_ξ` over the fibre of `η`. -/
abbrev RelabelSub (η : Ξ') : Type (max w u') := ∀ ξ : relabelFibre σ f η, S.Sub ξ.1

/-- The quotient functor `C'_{≤η} ⥤ ∏_{f ξ = η} C_ξ`. -/
def relabelQuotient (η : Ξ') : ((σ').le η).FullSubcategory ⥤ RelabelSub S f η :=
  Functor.pi' fun ξ => ObjectProperty.ιOfLE (relabel_le_eq σ f hf hgt hlt ξ).le ⋙ S.π ξ.1

/-- Along a label of the fibre, the quotient functor is that of `S`, followed by the inverse of
the projection to the factor. -/
def relabelQuotientIso {η : Ξ'} (ξ : relabelFibre σ f η) :
    haveI := subsingleton_relabelFibre σ f hf η
    (ObjectProperty.ιOfLE (relabel_le_eq σ f hf hgt hlt ξ).le ⋙ S.π ξ.1) ⋙
      (piSubsingletonEquivalence ξ fun ξ : relabelFibre σ f η => S.Sub ξ.1).inverse ≅
      relabelQuotient S f hf hgt hlt η :=
  haveI := subsingleton_relabelFibre σ f hf η
  Functor.isoWhiskerRight (Iso.refl _ : _ ≅ relabelQuotient S f hf hgt hlt η ⋙
      (piSubsingletonEquivalence ξ fun ξ : relabelFibre σ f η => S.Sub ξ.1).functor) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (piSubsingletonEquivalence ξ _).unitIso.symm ≪≫
    Functor.rightUnitor _

/-- Along a label of the fibre, the standardization functor composed of that of `S` and the
projection to the factor is left adjoint to the quotient functor. -/
def relabelAdjunction {η : Ξ'} (ξ : relabelFibre σ f η) :
    haveI := subsingleton_relabelFibre σ f hf η
    (piSubsingletonEquivalence ξ fun ξ : relabelFibre σ f η => S.Sub ξ.1).functor ⋙
      S.Δ ξ.1 ⋙ ObjectProperty.ιOfLE (relabel_le_eq σ f hf hgt hlt ξ).ge ⊣
      relabelQuotient S f hf hgt hlt η :=
  haveI := subsingleton_relabelFibre σ f hf η
  ((piSubsingletonEquivalence ξ _).toAdjunction.comp ((S.adj ξ.1).comp
    (fullSubcategoryEquivOfEq (relabel_le_eq σ f hf hgt hlt ξ)).symm.toAdjunction)).ofNatIsoRight
    (relabelQuotientIso S f hf hgt hlt ξ)

omit [∀ η, ((σ.relabel f hf hgt hlt).ltIn η).IsSerreClass] in
/-- The quotient functor at `η` has a left adjoint. -/
theorem isRightAdjoint_relabelQuotient (η : Ξ') :
    (relabelQuotient S f hf hgt hlt η).IsRightAdjoint := by
  obtain h | h := isEmpty_or_nonempty (relabelFibre σ f η)
  · exact isRightAdjoint_of_isEmpty _
  · obtain ⟨ξ⟩ := h
    exact ⟨_, ⟨relabelAdjunction S f hf hgt hlt ξ⟩⟩

attribute [local instance] isRightAdjoint_relabelQuotient

/-- The standardization functor at `η`: the left adjoint of the quotient functor. -/
noncomputable def relabelStandardization (η : Ξ') :
    RelabelSub S f η ⥤ ((σ').le η).FullSubcategory :=
  (relabelQuotient S f hf hgt hlt η).leftAdjoint

/-- Along a label of the fibre, the standardization functor is that of `S`. -/
noncomputable def relabelStandardizationIso {η : Ξ'} (ξ : relabelFibre σ f η) :
    haveI := subsingleton_relabelFibre σ f hf η
    relabelStandardization S f hf hgt hlt η ≅
      (piSubsingletonEquivalence ξ fun ξ : relabelFibre σ f η => S.Sub ξ.1).functor ⋙
        S.Δ ξ.1 ⋙ ObjectProperty.ιOfLE (relabel_le_eq σ f hf hgt hlt ξ).ge :=
  (Adjunction.ofIsRightAdjoint _).leftAdjointUniq (relabelAdjunction S f hf hgt hlt ξ)

/-- The stratum of `f(ρ(λ))` is the stratum of `ρ(λ)`. -/
noncomputable def relabelFactorEquiv (l : σ.Λ) :
    RelabelSub S f (f (σ.ρ l)) ≌ S.Sub (σ.ρ l) :=
  haveI := subsingleton_relabelFibre σ f hf (f (σ.ρ l))
  piSubsingletonEquivalence (relabelFibre.ofLabel σ f l) fun ξ => S.Sub ξ.1

/-- The projective cover of `π_η L(λ)` in the stratum of `η = f(ρ(λ))`. -/
noncomputable def relabelSubProj (l : σ.Λ) : RelabelSub S f (f (σ.ρ l)) :=
  (relabelFactorEquiv S f hf l).inverse.obj (S.subProj l)

/-- The standard object of a label for the relabelled stratification is that of `S`. -/
noncomputable def relabelStandardIso (l : σ.Λ) :
    ((relabelStandardization S f hf hgt hlt (f (σ.ρ l))).obj
      (relabelSubProj S f hf l)).obj ≅ ((S.Δ (σ.ρ l)).obj (S.subProj l)).obj :=
  haveI := subsingleton_relabelFibre σ f hf (f (σ.ρ l))
  ((σ').le _).ι.mapIso
    ((relabelStandardizationIso S f hf hgt hlt (relabelFibre.ofLabel σ f l)).app _ ≪≫
      (ObjectProperty.ιOfLE (relabel_le_eq σ f hf hgt hlt (relabelFibre.ofLabel σ f l)).ge).mapIso
        ((S.Δ (σ.ρ l)).mapIso
          ((relabelFactorEquiv S f hf l).counitIso.app _)))

omit [∀ ξ, (σ.le ξ).IsSerreClass] [∀ ξ, (σ.ltIn ξ).IsSerreClass] in
/-- Filtrations along an implication of classes and an isomorphism. -/
private theorem hasFiltration_mono {P P' : ObjectProperty C} (h : ∀ X, P X → P' X) {X Y : C}
    (hX : HasFiltration P X) (i : X ≅ Y) : HasFiltration P' Y := by
  induction hX generalizing Y with
  | zero hX => exact .zero (hX.of_iso i.symm)
  | extension T hT _ h₃ e ih => exact .extension T hT (ih (Iso.refl _)) (h _ h₃) (e.map (· ≪≫ i))

/-- **The relabelled standard stratification** (Losev–Webster, arXiv:1303.1336v3,
Definition 2.1) for the labelling `f ∘ ρ`, with `f` an order embedding on the labels of the
simple objects: the stratum at `η` is the product of the strata `C_ξ` with `f ξ = η` (at most
one; the empty product if there is none). -/
noncomputable def StandardStratification.relabel :
    StandardStratification.{w, v, u, max w v', max w u'} (σ.relabel f hf hgt hlt) where
  Sub := RelabelSub S f
  π := relabelQuotient S f hf hgt hlt
  isLocalization η := by
    obtain h | h := isEmpty_or_nonempty (relabelFibre σ f η)
    · exact isLocalization_of_isEmpty _ _ (relabel_ltIn_of_isEmpty σ f hf hgt hlt h)
    · obtain ⟨ξ⟩ := h
      have := subsingleton_relabelFibre σ f hf η
      have := S.isLocalization ξ.1
      have := isLocalization_ιOfLE_comp (relabel_le_eq σ f hf hgt hlt ξ)
        (P' := (σ').ltIn η) (Q' := σ.ltIn ξ.1)
        (fun X => by
          change (σ').lt η X.obj ↔ σ.lt ξ.1 X.obj
          rw [relabel_lt_eq σ f hf hgt hlt ξ]) (S.π ξ.1)
      exact Functor.IsLocalization.of_equivalence_target _ _ _
        (piSubsingletonEquivalence ξ _).symm (relabelQuotientIso S f hf hgt hlt ξ)
  Δ := relabelStandardization S f hf hgt hlt
  adj η := Adjunction.ofIsRightAdjoint _
  preservesMono η := by
    obtain h | h := isEmpty_or_nonempty (relabelFibre σ f η)
    · exact preservesMonomorphisms_of_isEmpty _
    · obtain ⟨ξ⟩ := h
      have := subsingleton_relabelFibre σ f hf η
      have := S.preservesMono ξ.1
      have : (piSubsingletonEquivalence ξ fun ξ : relabelFibre σ f η =>
          S.Sub ξ.1).functor.PreservesMonomorphisms := Functor.preservesMonomorphisms_of_adjunction
        (piSubsingletonEquivalence ξ fun ξ : relabelFibre σ f η => S.Sub ξ.1).symm.toAdjunction
      have : (ObjectProperty.ιOfLE (relabel_le_eq σ f hf hgt hlt ξ).ge).PreservesMonomorphisms :=
        Functor.preservesMonomorphisms_of_adjunction
          (fullSubcategoryEquivOfEq (relabel_le_eq σ f hf hgt hlt ξ)).toAdjunction
      exact Functor.PreservesMonomorphisms.of_iso (relabelStandardizationIso S f hf hgt hlt ξ).symm
  proj := S.proj
  projCover := S.projCover
  isProjectiveCover := S.isProjectiveCover
  subProj := relabelSubProj S f hf
  subProjCover l :=
    (relabelFactorEquiv S f hf l).inverse.map (S.subProjCover l) ≫
      (relabelFactorEquiv S f hf l).unitIso.inv.app
        ((relabelQuotient S f hf hgt hlt _).obj ⟨σ.simple l, (σ').le_simple l⟩)
  isSubProjectiveCover l :=
    ((S.isSubProjectiveCover l).map_equivalence (relabelFactorEquiv S f hf l).symm).comp_iso
      ((relabelFactorEquiv S f hf l).unitIso.app
        ((relabelQuotient S f hf hgt hlt _).obj ⟨σ.simple l, (σ').le_simple l⟩)).symm
  exists_epi l := by
    obtain ⟨g, hg, hfil⟩ := S.exists_epi l
    let e := relabelStandardIso S f hf hgt hlt l
    have he : Epi e.inv := @IsIso.epi_of_iso _ _ _ _ e.inv (Iso.isIso_inv e)
    have hm : Mono e.inv := @IsIso.mono_of_iso _ _ _ _ e.inv (Iso.isIso_inv e)
    refine ⟨g ≫ e.inv, epi_comp' hg he, ?_⟩
    refine hasFiltration_mono (fun X ⟨l', hl', ⟨i⟩⟩ => ⟨l', (map_rho_lt_iff σ f hf l l').2 hl',
      ⟨i ≪≫ (relabelStandardIso S f hf hgt hlt l').symm⟩⟩) hfil
      (@kernelCompMono _ _ _ _ _ _ g e.inv _ hm).symm

end RelabelStratification

/-! ### The zero category -/

section Zero

variable {C : Type u} [Category.{v} C] [Abelian C] {Ξ : Type w} [PartialOrder Ξ]
  (hC : ∀ X : C, IsZero X) (hgt : ∀ η : Ξ, {η' | η < η'}.Finite)
  (hlt : ∀ η : Ξ, {η' | η' < η}.Finite)

/-- **The labelling of a zero category**, with no labels. -/
@[simps]
def SimpleLabelling.ofIsZero : SimpleLabelling C Ξ where
  Λ := PEmpty
  simple l := l.elim
  isSimple l := l.elim
  exists_iso X _ := absurd (hC X) (Simple.not_isZero X)
  eq_of_iso l := l.elim
  ρ l := l.elim
  finite_fibre _ := Set.toFinite _
  finite_gt := hgt
  finite_lt := hlt

/-- In a zero category every object lies in `C_{<ξ}`. -/
theorem ofIsZero_lt (ξ : Ξ) (X : C) : (SimpleLabelling.ofIsZero hC hgt hlt).lt ξ X :=
  fun L hL => absurd (hC L) (by have := hL.1; exact Simple.not_isZero L)

/-- In a zero category every object lies in `C_{≤ξ}`. -/
theorem ofIsZero_le (ξ : Ξ) (X : C) : (SimpleLabelling.ofIsZero hC hgt hlt).le ξ X :=
  fun L hL => absurd (hC L) (by have := hL.1; exact Simple.not_isZero L)

instance (ξ : Ξ) : ((SimpleLabelling.ofIsZero hC hgt hlt).le ξ).IsSerreClass := by
  rw [show (SimpleLabelling.ofIsZero hC hgt hlt).le ξ = ⊤ from
    funext fun X => propext ⟨fun _ => trivial, fun _ => ofIsZero_le hC hgt hlt ξ X⟩]
  infer_instance

instance (ξ : Ξ) : ((SimpleLabelling.ofIsZero hC hgt hlt).ltIn ξ).IsSerreClass := by
  rw [show (SimpleLabelling.ofIsZero hC hgt hlt).ltIn ξ = ⊤ from
    funext fun X => propext ⟨fun _ => trivial, fun _ => ofIsZero_lt hC hgt hlt ξ X.obj⟩]
  infer_instance

/-- **The standard stratification of a zero category** (Losev–Webster, arXiv:1303.1336v3,
Definition 2.1): there are no labels, and every stratum is the product `∏_{j ∈ J} 𝒟 j` of an
empty family. -/
noncomputable def StandardStratification.ofIsZero (J : Type w') [IsEmpty J] (𝒟 : J → Type u')
    [∀ j, Category.{v'} (𝒟 j)] :
    StandardStratification.{w, v, u, max w' v', max w' u'}
      (SimpleLabelling.ofIsZero hC hgt hlt) where
  Sub _ := ∀ j, 𝒟 j
  π _ := Functor.pi' fun j => isEmptyElim j
  isLocalization ξ := isLocalization_of_isEmpty _ _ fun X => ofIsZero_lt hC hgt hlt ξ X.obj
  Δ _ := zeroOfIsEmpty
  adj _ := adjunctionOfIsEmpty _
  preservesMono _ := preservesMonomorphisms_of_isEmpty _
  proj l := l.elim
  projCover l := l.elim
  isProjectiveCover l := l.elim
  subProj l := l.elim
  subProjCover l := l.elim
  isSubProjectiveCover l := l.elim
  exists_epi l := l.elim

end Zero

/-! ### Labellings with a standard stratification -/

/-- **A labelling with a standard stratification**: a labelling of the simple objects of `C`
by `Ξ`, its Serre classes `C_{≤ξ}` and `C_{<ξ} ⊆ C_{≤ξ}`, and a standard stratification
(Losev–Webster, arXiv:1303.1336v3, Definition 2.1). -/
structure StratifiedLabelling (C : Type u) [Category.{v} C] [Abelian C] (Ξ : Type w)
    [PartialOrder Ξ] where
  /-- The labelling. -/
  labelling : SimpleLabelling C Ξ
  isSerreClass_le : ∀ ξ, (labelling.le ξ).IsSerreClass
  isSerreClass_ltIn : ∀ ξ, haveI := isSerreClass_le ξ; (labelling.ltIn ξ).IsSerreClass
  /-- The standard stratification. -/
  stratification : @StandardStratification.{w, v, u, v', u'} _ _ _ _ _ labelling
    isSerreClass_le isSerreClass_ltIn

attribute [instance] StratifiedLabelling.isSerreClass_le StratifiedLabelling.isSerreClass_ltIn

end Categorification.TensorProductCategorification

end
