/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.IdempotentStratification
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Transport of standard stratifications along equivalences

I. Losev, B. Webster, *On uniqueness of tensor products of irreducible categorifications*,
arXiv:1303.1336v3, Definition 2.1. Definition 2.1 is invariant under equivalences of abelian
categories: this file transports a `StandardStratification` along an equivalence `E : C ≌ D`
(used to pass from left to right modules over Webster's algebras `T^λ`, and from modules over
the block algebra of a weight to the weight space of the categorical action).

## Main definitions and results

* `isSimpleSubquotient_iff`: `L` is a simple subquotient of `X` iff `L` is simple and is a
  quotient of a subobject of `X`.
* `simple_map_iff`, `isSimpleSubquotient_map_iff`, `spannedBy_map_iff`: for a fully faithful
  functor preserving monomorphisms and epimorphisms whose essential image is closed under
  subobjects (and quotients), simplicity, simple subquotients and the classes `spannedBy` are
  detected through the functor.
* `SimpleLabelling.pullback`, `SimpleLabelling.pullback_le_iff`,
  `SimpleLabelling.pullback_lt_iff`: a labelling restricts along such a functor when every
  simple object lies in its essential image, with `C_{≤ξ}` and `C_{<ξ}` the inverse images.
* `IsProjectiveCover.map_equivalence`, `IsProjectiveCover.comp_iso`,
  `HasFiltration.map_of_exact`, `isoModSerre_map_of_exact`: invariance of projective covers,
  filtrations and isomorphisms modulo a Serre class.
* `SimpleLabelling.transport`, `StandardStratification.transport`: transport along an
  equivalence `E : C ≌ D`.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe w v u v₂ u₂ v' u'

/-! ### Simple subquotients -/

section Subquotient

variable {C : Type*} [Category* C] [Abelian C]

/-- `L` is a simple subquotient of `X` iff `L` is simple and is a quotient of a subobject of
`X`. -/
theorem isSimpleSubquotient_iff {L X : C} :
    IsSimpleSubquotient L X ↔ Simple L ∧ ∃ (B : C) (f : B ⟶ X) (g : B ⟶ L), Mono f ∧ Epi g := by
  constructor
  · rintro ⟨hL, A, B, h, ⟨e⟩⟩
    exact ⟨hL, B, B.arrow, cokernel.π _ ≫ e.hom, inferInstance, inferInstance⟩
  · rintro ⟨hL, B, f, g, hf, hg⟩
    exact IsSimpleSubquotient.of_mono_epi f g

/-- Simple subquotients are invariant under isomorphisms of both objects. -/
theorem IsSimpleSubquotient.of_iso {L L' X X' : C} (h : IsSimpleSubquotient L X) (i : L ≅ L')
    (j : X ≅ X') : IsSimpleSubquotient L' X' := by
  obtain ⟨hL, B, f, g, hf, hg⟩ := isSimpleSubquotient_iff.1 h
  have : Simple L' := Simple.of_iso i.symm
  exact IsSimpleSubquotient.of_mono_epi (f ≫ j.hom) (g ≫ i.hom)

/-- The classes `spannedBy S` are closed under isomorphisms. -/
theorem spannedBy_prop_of_iso {S : ObjectProperty C} {X X' : C} (i : X ≅ X')
    (h : spannedBy S X) : spannedBy S X' :=
  fun L hL => h L (hL.of_iso (Iso.refl L) i.symm)

end Subquotient

/-! ### Detection through a fully faithful functor -/

section Functor

variable {C : Type*} {D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
  [F.PreservesZeroMorphisms]
  (hsub : ∀ {X : C} {Y : D} (f : Y ⟶ F.obj X), Mono f → ∃ Z, Nonempty (F.obj Z ≅ Y))
  (hquot : ∀ {X : C} {Y : D} (g : F.obj X ⟶ Y), Epi g → ∃ Z, Nonempty (F.obj Z ≅ Y))

/-- A morphism composed with an isomorphism on the left is zero iff it is zero. -/
theorem iso_comp_eq_zero_iff {X Y Z : D} (e : X ≅ Y) (f : Y ⟶ Z) : e.hom ≫ f = 0 ↔ f = 0 :=
  ⟨fun h => by simpa using congrArg (e.inv ≫ ·) h, fun h => by simp [h]⟩

omit [F.PreservesEpimorphisms] in
include hsub in
/-- **Simplicity through `F`**: `F X` is simple iff `X` is. -/
theorem simple_map_iff (X : C) : Simple (F.obj X) ↔ Simple X := by
  constructor
  · intro h
    refine ⟨fun {Y} f _ => ?_⟩
    rw [← isIso_iff_of_reflects_iso f F, Simple.mono_isIso_iff_nonzero (F.map f), Ne,
      F.map_eq_zero_iff, ← Ne]
  · intro h
    refine ⟨fun {Y} f hf => ?_⟩
    obtain ⟨Z, ⟨e⟩⟩ := hsub f hf
    have hm : Mono (F.map (F.preimage (e.hom ≫ f))) := by
      rw [F.map_preimage]; infer_instance
    have : Mono (F.preimage (e.hom ≫ f)) := F.mono_of_mono_map hm
    have key := Simple.mono_isIso_iff_nonzero (F.preimage (e.hom ≫ f))
    rw [← isIso_iff_of_reflects_iso _ F, F.map_preimage, Ne, ← F.map_eq_zero_iff,
      F.map_preimage, iso_comp_eq_zero_iff, ← Ne] at key
    rw [← key]
    exact ⟨fun _ => inferInstance, fun _ => IsIso.of_isIso_comp_left e.hom f⟩

include hsub in
/-- **Simple subquotients through `F`**. -/
theorem isSimpleSubquotient_map_iff {L X : C} :
    IsSimpleSubquotient (F.obj L) (F.obj X) ↔ IsSimpleSubquotient L X := by
  rw [isSimpleSubquotient_iff, isSimpleSubquotient_iff, simple_map_iff F hsub]
  constructor
  · rintro ⟨hL, B, f, g, hf, hg⟩
    obtain ⟨Z, ⟨e⟩⟩ := hsub f hf
    refine ⟨hL, Z, F.preimage (e.hom ≫ f), F.preimage (e.hom ≫ g), ?_, ?_⟩
    · exact F.mono_of_mono_map (by rw [F.map_preimage]; infer_instance)
    · exact F.epi_of_epi_map (by rw [F.map_preimage]; infer_instance)
  · rintro ⟨hL, B, f, g, hf, hg⟩
    exact ⟨hL, F.obj B, F.map f, F.map g, inferInstance, inferInstance⟩

omit [Abelian C] [F.Full] [F.Faithful] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
  [F.PreservesZeroMorphisms] in
include hsub hquot in
/-- A simple subquotient of `F X` lies in the essential image of `F`. -/
theorem exists_iso_of_isSimpleSubquotient {L : D} {X : C}
    (h : IsSimpleSubquotient L (F.obj X)) : ∃ L', Nonempty (F.obj L' ≅ L) := by
  obtain ⟨-, B, f, g, hf, hg⟩ := isSimpleSubquotient_iff.1 h
  obtain ⟨Z, ⟨e⟩⟩ := hsub f hf
  exact hquot (e.hom ≫ g) inferInstance

include hsub hquot in
/-- **`spannedBy` through `F`**: if `S'` is the inverse image of an isomorphism-closed `S`, then
`F X` lies in `spannedBy S` iff `X` lies in `spannedBy S'`. -/
theorem spannedBy_map_iff {S : ObjectProperty D} {S' : ObjectProperty C}
    (hS : ∀ L, S' L ↔ S (F.obj L)) (hiso : ∀ {L₁ L₂ : D}, (L₁ ≅ L₂) → S L₁ → S L₂) (X : C) :
    spannedBy S (F.obj X) ↔ spannedBy S' X := by
  constructor
  · intro h L hL
    exact (hS L).2 (h _ ((isSimpleSubquotient_map_iff F hsub).2 hL))
  · intro h L hL
    obtain ⟨L', ⟨e⟩⟩ := exists_iso_of_isSimpleSubquotient F hsub hquot hL
    exact hiso e ((hS L').1 (h L' ((isSimpleSubquotient_map_iff F hsub).1
      (hL.of_iso e.symm (Iso.refl _)))))

variable {Ξ : Type w} [PartialOrder Ξ] (σ : SimpleLabelling D Ξ) (simple : σ.Λ → C)
  (iso : ∀ l, F.obj (simple l) ≅ σ.simple l)

include hsub in
/-- **The pullback of a labelling** along a fully faithful functor `F : C ⥤ D` preserving
monomorphisms and epimorphisms, whose essential image is closed under subobjects and contains
every simple object `L(λ) ≅ F (simple λ)`: the same labels and `ρ`. -/
@[simps]
def SimpleLabelling.pullback : SimpleLabelling C Ξ where
  Λ := σ.Λ
  simple := simple
  isSimple l := have := σ.isSimple l; (simple_map_iff F hsub _).1 (Simple.of_iso (iso l))
  exists_iso X hX := by
    obtain ⟨l, ⟨i⟩⟩ := σ.exists_iso (F.obj X) ((simple_map_iff F hsub X).2 hX)
    exact ⟨l, ⟨F.preimageIso (i ≪≫ (iso l).symm)⟩⟩
  eq_of_iso l l' := fun ⟨i⟩ => σ.eq_of_iso l l' ⟨(iso l).symm ≪≫ F.mapIso i ≪≫ iso l'⟩
  ρ := σ.ρ
  finite_fibre := σ.finite_fibre
  finite_gt := σ.finite_gt
  finite_lt := σ.finite_lt

include hquot in
/-- The classes spanned by labels with `p (ρ λ)` correspond under the pullback. -/
theorem SimpleLabelling.pullback_spannedBy_iff (p : Ξ → Prop) (X : C) :
    spannedBy (fun L => ∃ l, p ((σ.pullback F hsub simple iso).ρ l) ∧
        Nonempty (L ≅ (σ.pullback F hsub simple iso).simple l)) X ↔
      spannedBy (fun L => ∃ l, p (σ.ρ l) ∧ Nonempty (L ≅ σ.simple l)) (F.obj X) :=
  (spannedBy_map_iff F hsub hquot (fun _ =>
    ⟨fun ⟨l, hl, ⟨i⟩⟩ => ⟨l, hl, ⟨F.mapIso i ≪≫ iso l⟩⟩,
      fun ⟨l, hl, ⟨i⟩⟩ => ⟨l, hl, ⟨F.preimageIso (i ≪≫ (iso l).symm)⟩⟩⟩)
    (fun e ⟨l, hl, ⟨i⟩⟩ => ⟨l, hl, ⟨e.symm ≪≫ i⟩⟩) X).symm

include hquot in
/-- **`C_{≤ξ}` of the pullback** is the inverse image of `C_{≤ξ}`. -/
theorem SimpleLabelling.pullback_le_iff (ξ : Ξ) (X : C) :
    (σ.pullback F hsub simple iso).le ξ X ↔ σ.le ξ (F.obj X) :=
  σ.pullback_spannedBy_iff F hsub hquot simple iso (· ≤ ξ) X

include hquot in
/-- **`C_{<ξ}` of the pullback** is the inverse image of `C_{<ξ}`. -/
theorem SimpleLabelling.pullback_lt_iff (ξ : Ξ) (X : C) :
    (σ.pullback F hsub simple iso).lt ξ X ↔ σ.lt ξ (F.obj X) :=
  σ.pullback_spannedBy_iff F hsub hquot simple iso (· < ξ) X

end Functor

/-! ### Exact functors and equivalences -/

section Exact

variable {C : Type*} {D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

omit [Abelian C] [Abelian D] in
/-- **Projective covers are preserved by equivalences.** -/
theorem IsProjectiveCover.map_equivalence {P X : C} {p : P ⟶ X} (h : IsProjectiveCover p)
    (E : C ≌ D) : IsProjectiveCover (E.functor.map p) where
  projective := (E.map_projective_iff P).2 h.projective
  epi := have := h.epi; inferInstance
  essential {Y} f hf := by
    let g : E.inverse.obj Y ⟶ P := E.functor.preimage (E.counitIso.hom.app Y ≫ f)
    have hg : E.functor.map g = E.counitIso.hom.app Y ≫ f := E.functor.map_preimage _
    have h1 : Epi (E.functor.map (g ≫ p)) := by
      rw [Functor.map_comp, hg, Category.assoc]; infer_instance
    have h2 : Epi g := h.essential g (E.functor.epi_of_epi_map h1)
    have h3 : Epi (E.counitIso.hom.app Y ≫ f) := by rw [← hg]; infer_instance
    exact epi_of_epi (E.counitIso.hom.app Y) f

omit [Abelian C] in
/-- **Projective covers composed with an isomorphism.** -/
theorem IsProjectiveCover.comp_iso {P X X' : C} {p : P ⟶ X} (h : IsProjectiveCover p)
    (e : X ≅ X') : IsProjectiveCover (p ≫ e.hom) where
  projective := h.projective
  epi := have := h.epi; inferInstance
  essential f hf := h.essential f (by
    rw [← Category.assoc] at hf
    exact (epi_comp_iff_of_isIso _ e.hom).1 hf)

variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Filtrations are preserved by exact functors.** -/
theorem HasFiltration.map_of_exact {S : ObjectProperty C} {S' : ObjectProperty D}
    (h : ∀ X, S X → S' (F.obj X)) {X : C} (hX : HasFiltration S X) :
    HasFiltration S' (F.obj X) := by
  induction hX with
  | zero hX => exact .zero (F.map_isZero hX)
  | extension T hT _ h₃ i ih =>
    exact .extension (T.map F) (hT.map_of_exact F) ih (h _ h₃) (i.map F.mapIso)

/-- Filtrations are transported along isomorphisms. -/
private theorem hasFiltration_of_iso {S : ObjectProperty D} {X Y : D} (h : HasFiltration S X)
    (i : X ≅ Y) : HasFiltration S Y := by
  cases h with
  | zero hX => exact .zero (hX.of_iso i.symm)
  | extension T hT h₁ h₃ e => exact .extension T hT h₁ h₃ (e.map fun e => e ≪≫ i)

/-- **Isomorphisms modulo a Serre class are preserved by exact functors** carrying the class
into a Serre class. -/
theorem isoModSerre_map_of_exact {P : ObjectProperty C} {P' : ObjectProperty D}
    [P.IsSerreClass] [P'.IsSerreClass] (h : ∀ X, P X → P' (F.obj X)) {X Y : C} {f : X ⟶ Y}
    (hf : P.isoModSerre f) : P'.isoModSerre (F.map f) := by
  rw [ObjectProperty.isoModSerre_iff] at hf ⊢
  exact ⟨P'.prop_of_iso (PreservesKernel.iso F f) (h _ hf.1),
    P'.prop_of_iso (PreservesCokernel.iso F f) (h _ hf.2)⟩

end Exact

/-! ### Transport along an equivalence -/

section Transport

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {Ξ : Type w} [PartialOrder Ξ] (E : C ≌ D) (σ : SimpleLabelling C Ξ)

omit [Abelian C] [Abelian D] in
/-- The essential image of an equivalence is everything. -/
theorem Equivalence.exists_inverse_obj_iso (X : C) : ∃ Z, Nonempty (E.inverse.obj Z ≅ X) :=
  ⟨E.functor.obj X, ⟨(E.unitIso.app X).symm⟩⟩

/-- **The labelling transported along `E : C ≌ D`**: `L_D(λ) = E L(λ)`, with the same `ρ`. -/
abbrev SimpleLabelling.transport : SimpleLabelling D Ξ :=
  σ.pullback E.inverse (fun {_ Y} _ _ => Equivalence.exists_inverse_obj_iso E Y)
    (fun l => E.functor.obj (σ.simple l)) (fun l => (E.unitIso.app (σ.simple l)).symm)

/-- `C_{≤ξ}` of the transported labelling. -/
theorem SimpleLabelling.transport_le_iff (ξ : Ξ) (Y : D) :
    (σ.transport E).le ξ Y ↔ σ.le ξ (E.inverse.obj Y) :=
  σ.pullback_le_iff E.inverse _ (fun {_ Y} _ _ => Equivalence.exists_inverse_obj_iso E Y) _ _ ξ Y

/-- `C_{<ξ}` of the transported labelling. -/
theorem SimpleLabelling.transport_lt_iff (ξ : Ξ) (Y : D) :
    (σ.transport E).lt ξ Y ↔ σ.lt ξ (E.inverse.obj Y) :=
  σ.pullback_lt_iff E.inverse _ (fun {_ Y} _ _ => Equivalence.exists_inverse_obj_iso E Y) _ _ ξ Y

/-- `C_{≤ξ}` of the transported labelling is the inverse image of `C_{≤ξ}`. -/
theorem SimpleLabelling.transport_le_eq (ξ : Ξ) :
    (σ.transport E).le ξ = (σ.le ξ).inverseImage E.inverse :=
  funext fun Y => propext (σ.transport_le_iff E ξ Y)

/-- `C_{≤ξ}` of the transported labelling is a Serre class. -/
theorem SimpleLabelling.isSerreClass_transport_le (ξ : Ξ) [(σ.le ξ).IsSerreClass] :
    ((σ.transport E).le ξ).IsSerreClass := by
  rw [σ.transport_le_eq E ξ]
  infer_instance

/-- **`E` restricted to `C_{≤ξ}`.** -/
def SimpleLabelling.transportLeEquiv (ξ : Ξ) [(σ.le ξ).IsSerreClass] :
    ((σ.transport E).le ξ).FullSubcategory ≌ (σ.le ξ).FullSubcategory :=
  E.symm.congrFullSubcategory (σ.transport_le_eq E ξ).symm

/-- `C_{<ξ} ⊆ C_{≤ξ}` of the transported labelling is the inverse image under
`transportLeEquiv`. -/
theorem SimpleLabelling.transport_ltIn_eq (ξ : Ξ) [(σ.le ξ).IsSerreClass] :
    (σ.transport E).ltIn ξ = (σ.ltIn ξ).inverseImage (σ.transportLeEquiv E ξ).functor :=
  funext fun Y => propext (by
    change (σ.transport E).lt ξ Y.obj ↔ σ.lt ξ (E.inverse.obj Y.obj)
    exact σ.transport_lt_iff E ξ Y.obj)

/-- `C_{<ξ} ⊆ C_{≤ξ}` of the transported labelling is a Serre class. -/
theorem SimpleLabelling.isSerreClass_transport_ltIn (ξ : Ξ) [(σ.le ξ).IsSerreClass]
    [(σ.ltIn ξ).IsSerreClass] [((σ.transport E).le ξ).IsSerreClass] :
    ((σ.transport E).ltIn ξ).IsSerreClass := by
  rw [σ.transport_ltIn_eq E ξ]
  infer_instance

variable {σ} [∀ ξ, (σ.le ξ).IsSerreClass] [∀ ξ, (σ.ltIn ξ).IsSerreClass]
  [∀ ξ, ((σ.transport E).le ξ).IsSerreClass] [∀ ξ, ((σ.transport E).ltIn ξ).IsSerreClass]

omit [∀ ξ, (σ.ltIn ξ).IsSerreClass] [∀ ξ, ((σ.transport E).le ξ).IsSerreClass]
  [∀ ξ, ((σ.transport E).ltIn ξ).IsSerreClass] in
/-- The inverse of `transportLeEquiv` carries `C_{<ξ}` into `C_{<ξ}`. -/
theorem SimpleLabelling.transport_ltIn_inverse (ξ : Ξ) (X : (σ.le ξ).FullSubcategory)
    (hX : σ.ltIn ξ X) : (σ.transport E).ltIn ξ ((σ.transportLeEquiv E ξ).inverse.obj X) :=
  (σ.transport_lt_iff E ξ _).2
    (spannedBy_prop_of_iso (X' := E.inverse.obj (E.functor.obj X.obj)) (E.unitIso.app X.obj) hX)

/-- **A standard stratification transported along an equivalence** `E : C ≌ D` (Losev–Webster,
arXiv:1303.1336v3, Definition 2.1): the same subquotient categories `C_ξ`, with
`π_ξ` and `Δ_ξ` composed with `E` restricted to `C_{≤ξ}`, projective covers `E P(λ)` and the
same `P_ξ(λ)`. -/
def StandardStratification.transport (S : StandardStratification.{w, v, u, v', u'} σ) :
    StandardStratification.{w, v₂, u₂, v', u'} (σ.transport E) where
  Sub := S.Sub
  π ξ := (σ.transportLeEquiv E ξ).functor ⋙ S.π ξ
  isLocalization ξ := by
    have := S.isLocalization ξ
    refine Functor.IsLocalization.of_equivalence_source (S.π ξ) (σ.ltIn ξ).isoModSerre _ _
      (σ.transportLeEquiv E ξ).symm ?_ ?_ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (σ.transportLeEquiv E ξ).counitIso _ ≪≫ Functor.leftUnitor _)
    · intro X Y f hf
      exact MorphismProperty.le_isoClosure _ _ (isoModSerre_map_of_exact _
        (P' := (σ.transport E).ltIn ξ) (σ.transport_ltIn_inverse E ξ) hf)
    · intro X Y f hf
      exact Localization.inverts (S.π ξ) (σ.ltIn ξ).isoModSerre _
        (isoModSerre_map_of_exact (σ.transportLeEquiv E ξ).functor
          (P := (σ.transport E).ltIn ξ) (fun Y hY => (σ.transport_lt_iff E ξ Y.obj).1 hY) hf)
  Δ ξ := S.Δ ξ ⋙ (σ.transportLeEquiv E ξ).inverse
  adj ξ := (S.adj ξ).comp (σ.transportLeEquiv E ξ).symm.toAdjunction
  preservesMono ξ := by have := S.preservesMono ξ; infer_instance
  proj l := E.functor.obj (S.proj l)
  projCover l := E.functor.map (S.projCover l)
  isProjectiveCover l := (S.isProjectiveCover l).map_equivalence E
  subProj := S.subProj
  subProjCover l := S.subProjCover l ≫
    ((S.π _).mapIso (ObjectProperty.isoMk _ (E.unitIso.app (σ.simple l)))).hom
  isSubProjectiveCover l := (S.isSubProjectiveCover l).comp_iso _
  exists_epi l := by
    obtain ⟨f, hf, hfil⟩ := S.exists_epi l
    refine ⟨E.functor.map f, E.functor.map_epi f, ?_⟩
    exact hasFiltration_of_iso (hfil.map_of_exact E.functor fun X ⟨l', hl', ⟨i⟩⟩ =>
      ⟨l', hl', ⟨E.functor.mapIso i⟩⟩) (PreservesKernel.iso E.functor f)

end Transport

end Categorification.TensorProductCategorification
