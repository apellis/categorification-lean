/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.Definition
import Categorification.TensorProductCategorification.FinitelyGeneratedStratification
import Categorification.Algebra.ModuleFiltration

/-!
# Transport of filtrations with prescribed subquotients

Tools for the clause TPC3 of tensor product categorifications (Losev–Webster,
arXiv:1303.1336v3, §3.2), whose filtrations `HasFiltrationList` list their subquotients:

* `HasFiltrationList.of_iso`, `HasFiltrationList.of_forall₂`: transport along isomorphisms of
  the filtered object and of the subquotients;
* `HasFiltrationList.map_of_exact`: exact functors preserve filtrations;
* `hasFiltrationList_of_moduleFiltration`: a module filtration (`ModuleFiltration.HasFiltration`)
  is a filtration of modules;
* `HasFiltrationList.lift`: a filtration of an object of a full subcategory closed under
  subobjects and quotients is a filtration in the full subcategory;
* `hasFiltrationList_fg_of_moduleFiltration`: the same for finitely generated modules over a
  noetherian ring;
* `perm_map_ofFn_of_nodup`: a list of indices with no repetition containing every index
  lists the values of a function in some order.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe v u v₂ u₂

section Iso

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Filtrations are transported along isomorphisms of the filtered object.** -/
theorem HasFiltrationList.of_iso {l : List C} {X X' : C} (h : HasFiltrationList l X)
    (i : X ≅ X') : HasFiltrationList l X' := by
  cases h with
  | nil hX => exact .nil (hX.of_iso i.symm)
  | cons T hT h₁ h₃ h₂ => exact .cons T hT h₁ h₃ (h₂.map fun e => e ≪≫ i)

/-- **Filtrations are transported along isomorphisms of the subquotients.** -/
theorem HasFiltrationList.of_forall₂ {l l' : List C} {X : C} (h : HasFiltrationList l X)
    (hl : List.Forall₂ (fun Y Y' => Nonempty (Y ≅ Y')) l l') : HasFiltrationList l' X := by
  induction h generalizing l' with
  | nil hX =>
    cases hl
    exact .nil hX
  | cons T hT _ h₃ h₂ ih =>
    cases hl with
    | cons hY hl => exact .cons T hT (ih hl) (h₃.map fun e => e ≪≫ hY.some) h₂

end Iso

section Exact

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact functors preserve filtrations.** -/
theorem HasFiltrationList.map_of_exact {l : List C} {X : C} (h : HasFiltrationList l X) :
    HasFiltrationList (l.map F.obj) (F.obj X) := by
  induction h with
  | nil hX => exact .nil (F.map_isZero hX)
  | cons T hT _ h₃ h₂ ih =>
    exact .cons (T.map F) (hT.map_of_exact F) ih (h₃.map F.mapIso) (h₂.map F.mapIso)

end Exact

section Modules

variable {A : Type u} [Ring A] {ι : Type*} {L : ι → ModuleCat.{u} A}

/-- **A module filtration is a filtration of modules** with the subquotients `L c`, `c ∈ m`. -/
theorem hasFiltrationList_of_moduleFiltration {m : List ι} {X : ModuleCat.{u} A}
    (h : ModuleFiltration.HasFiltration L m X) : HasFiltrationList (m.map L) X := by
  induction h with
  | zero hX => exact .nil (ModuleCat.isZero_of_subsingleton _)
  | @cons X Y Z f g m c hf hfg hg _ hZ ih =>
    obtain ⟨e⟩ := hZ
    let T : ShortComplex (ModuleCat.{u} A) :=
      ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
        (by ext x; exact hfg.apply_apply_eq_zero x)
    have : Mono T.f := (ModuleCat.mono_iff_injective _).2 hf
    have : Epi T.g := (ModuleCat.epi_iff_surjective _).2 hg
    have hT : T.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).2 hfg }
    exact .cons T hT ih ⟨e.toModuleIso⟩ ⟨Iso.refl _⟩

end Modules

section FullSubcategory

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
  [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
  [P.IsClosedUnderFiniteProducts] [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]

/-- **Filtrations in a full subcategory closed under subobjects and quotients**: a filtration of
an object isomorphic to `Y.obj`, with subquotients isomorphic to the objects underlying the
entries of `l'`, is a filtration of `Y` with subquotients `l'`. -/
theorem HasFiltrationList.lift {l : List C} {X : C} (h : HasFiltrationList l X)
    {l' : List P.FullSubcategory} (hl : List.Forall₂ (fun Y Y' => Nonempty (Y ≅ Y'.obj)) l l')
    {Y : P.FullSubcategory} (i : X ≅ Y.obj) : HasFiltrationList l' Y := by
  induction h generalizing l' Y with
  | nil hX =>
    cases hl
    exact .nil ((isZero_fullSubcategory_iff P).2 (hX.of_iso i.symm))
  | @cons Z W l T hT _ h₃ j ih =>
    cases hl with
    | @cons _ W' _ l'' hW hl =>
    have e := j.some ≪≫ i
    have := hT.mono_f
    have := hT.epi_g
    have hP₂ : P T.X₂ := P.prop_of_iso e.symm Y.2
    have hP₁ : P T.X₁ := P.prop_of_mono T.f hP₂
    have hP₃ : P T.X₃ := P.prop_of_epi T.g hP₂
    let T' : ShortComplex P.FullSubcategory :=
      ShortComplex.mk (X₁ := ⟨_, hP₁⟩) (X₂ := ⟨_, hP₂⟩) (X₃ := ⟨_, hP₃⟩)
        (ObjectProperty.homMk T.f) (ObjectProperty.homMk T.g)
        (P.ι.map_injective (by simp))
    have hT' : T'.ShortExact :=
      ShortExact.reflects_shortExact_of_faithful P.ι (S := T')
        (ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
          (Iso.refl _) (by simp [T']) (by simp [T'])).symm hT)
    exact .cons T' hT' (ih hl (Y := ⟨_, hP₁⟩) (Iso.refl _))
      ⟨ObjectProperty.isoMk _ (h₃.some ≪≫ hW.some)⟩ ⟨ObjectProperty.isoMk _ e⟩

end FullSubcategory

section FiniteModules

variable {A : Type u} [Ring A] [IsNoetherianRing A] {ι : Type*} {L : ι → ModuleCat.{u} A}

/-- **The subquotients of a filtration of a finitely generated module over a noetherian ring
are finitely generated.** -/
theorem ModuleFiltration.HasFiltration.finite_of_mem {m : List ι} {X : ModuleCat.{u} A}
    (h : ModuleFiltration.HasFiltration L m X) (hX : Module.Finite A X) {c : ι} (hc : c ∈ m) :
    Module.Finite A (L c) := by
  induction h with
  | zero _ => simp at hc
  | @cons X Y Z f g m c' hf _ hg _ hZ ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · have : Module.Finite A Z := Module.Finite.of_surjective g hg
      exact Module.Finite.equiv hZ.some
    · have : IsNoetherian A Y := isNoetherian_of_isNoetherianRing_of_finite A Y
      have : IsNoetherian A X := isNoetherian_of_injective f hf
      exact ih inferInstance hc

/-- **A module filtration of a finitely generated module over a noetherian ring is a filtration
of finitely generated modules**, with subquotients any finitely generated modules isomorphic to
the `L c`. -/
theorem hasFiltrationList_fg_of_moduleFiltration {m : List ι} {X : FGModuleCat A}
    (h : ModuleFiltration.HasFiltration L m X.obj) (L' : ι → FGModuleCat A)
    (hL : ∀ c ∈ m, Nonempty (L c ≅ (L' c).obj)) : HasFiltrationList (m.map L') X := by
  refine (hasFiltrationList_of_moduleFiltration h).lift (moduleFinite A) ?_ (Iso.refl _)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 hL

end FiniteModules

/-- **A list of indices with no repetition containing every index lists the values of a
function in some order.** -/
theorem perm_map_ofFn_of_nodup {α : Type*} {n : ℕ} (g : Fin n → α) {m : List (Fin n)}
    (hm : m.Nodup) (hall : ∀ j, j ∈ m) : (m.map g).Perm (List.ofFn g) := by
  rw [List.ofFn_eq_map]
  exact ((List.perm_ext_iff_of_nodup hm (List.nodup_finRange n)).2
    fun j => ⟨fun _ => List.mem_finRange j, fun _ => hall j⟩).map g

end Categorification.TensorProductCategorification
