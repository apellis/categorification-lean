/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StratificationTransport
import Categorification.TensorProductCategorification.IdempotentStandardStratification
import Categorification.Algebra.InductionAlongFinite
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Standard stratifications of finitely generated modules

I. Losev, B. Webster, *On uniqueness of tensor products of irreducible categorifications*,
arXiv:1303.1336v3, Definition 2.1, for the category of *finitely generated* modules over a
finite-dimensional algebra `A` with orthogonal idempotents `e : T → A` summing to `1` (the
setting of §2.1, whose blocks are finite-dimensional modules over finite-dimensional algebras).
`idempotentStandardStratification` works with all `A`-modules; here the same data are
restricted to `FGModuleCat A`, with the subquotients `C_ξ` the finitely generated modules over
the corner `ē_ξ (A ⧸ I_ξ) ē_ξ`.

## Main definitions and results

* `isSerreClass_moduleFinite`: finitely generated modules over a left noetherian ring form a
  Serre class (so `FGModuleCat A` is abelian).
* `fgLabelling`: the labelling of `FGModuleCat A` (`SimpleLabelling.pullback` of
  `simpleLabelling` along the inclusion), with `fgLabelling_le_iff`, `fgLabelling_lt_iff`.
* `fgStratumQuotient`, `fgStandardization`, `fgStandardizationAdjunction`,
  `fgStratumQuotient_isLocalization`: `π_ξ` and `Δ_ξ ⊣ π_ξ` restricted to finitely generated
  modules; `π_ξ` is still the Serre quotient `C_{≤ξ} → C_{≤ξ}/C_{<ξ}` (through the fully
  faithful left adjoint `Δ_ξ`, as for `stratumQuotient_isLocalization`).
* `fgStandardStratification`: the `StandardStratification` of `FGModuleCat A`, from the same
  inputs as `idempotentStandardStratification`.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe u

noncomputable section

/-! ### Finitely generated modules -/

section Finite

variable (R : Type u) [Ring R]

/-- The class of finitely generated modules (the objects of `FGModuleCat R`). -/
abbrev moduleFinite : ObjectProperty (ModuleCat.{u} R) := fun M => Module.Finite R M

/-- **Finitely generated modules over a left noetherian ring form a Serre class.** -/
instance isSerreClass_moduleFinite [IsNoetherianRing R] : (moduleFinite R).IsSerreClass where
  exists_zero := ⟨ModuleCat.of R PUnit.{u + 1}, ModuleCat.isZero_of_subsingleton _,
    inferInstanceAs (Module.Finite R PUnit.{u + 1})⟩
  prop_of_mono {X Y} f hf hY := by
    have : Module.Finite R Y := hY
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).1 hf)
  prop_of_epi {X Y} f hf hX := by
    have : Module.Finite R X := hX
    exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 hf)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Module.Finite R S.X₁ := h₁
    have : Module.Finite R S.X₃ := h₃
    exact Module.Finite.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)
      hS.moduleCat_surjective_g

/-- A simple module is finitely generated (it is cyclic). -/
theorem moduleFinite_of_isSimpleModule (L : ModuleCat.{u} R) [IsSimpleModule R L] :
    Module.Finite R L := by
  have := IsSimpleModule.nontrivial R L
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  exact ⟨⟨{x}, by rw [Finset.coe_singleton]; exact IsSimpleModule.span_singleton_eq_top R hx⟩⟩

/-- **The source of a projective cover of a finitely generated module is finitely generated**:
lift a surjection `Rⁿ ⟶ X` through the cover; by essentiality the lift is surjective. -/
theorem moduleFinite_of_isProjectiveCover {P X : ModuleCat.{u} R} {p : P ⟶ X}
    (h : IsProjectiveCover p) (hX : Module.Finite R X) : Module.Finite R P := by
  have := hX
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' R X
  have := h.epi
  obtain ⟨g, hg⟩ := Module.projective_lifting_property p.hom s
    ((ModuleCat.epi_iff_surjective p).1 inferInstance)
  have : Epi (ModuleCat.ofHom g ≫ p) := by
    rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (p.hom ∘ₗ g)
    rw [hg]; exact hs
  have := h.essential (ModuleCat.ofHom g) this
  exact Module.Finite.of_surjective g ((ModuleCat.epi_iff_surjective _).1 this)

end Finite

/-! ### Full subcategories of Serre classes -/

section Serre

variable {C : Type*} [Category* C] [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]

/-- The inclusion of a Serre class preserves finite limits. -/
theorem preservesFiniteLimits_ι : PreservesFiniteLimits P.ι := by
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) P.ι :=
    fun f => P.preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion of a Serre class preserves finite colimits. -/
theorem preservesFiniteColimits_ι : PreservesFiniteColimits P.ι := by
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) P.ι :=
    fun f => P.preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels P.ι

attribute [local instance] preservesFiniteLimits_ι preservesFiniteColimits_ι

/-- Inside a Serre subcategory, the inverse image of a Serre class is a Serre class. -/
theorem isSerreClass_inverseImage_ι (P' : ObjectProperty C) [P'.IsSerreClass] :
    (P'.inverseImage P.ι).IsSerreClass :=
  inferInstance

omit [P.IsSerreClass] in
/-- An object of a full subcategory is zero iff its underlying object is. -/
theorem isZero_fullSubcategory_iff {X : P.FullSubcategory} : IsZero X ↔ IsZero X.obj := by
  refine ⟨fun h => P.ι.map_isZero h, fun h => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact P.ι.map_injective (by rw [P.ι.map_id, P.ι.map_zero]; exact h.eq_of_src _ _)

/-- **Projective covers in a Serre class**: a morphism of the full subcategory whose image is a
projective cover is a projective cover. -/
theorem IsProjectiveCover.of_ι {X Y : P.FullSubcategory} {p : X ⟶ Y}
    (h : IsProjectiveCover (P.ι.map p)) : IsProjectiveCover p where
  projective := ⟨fun {Z W} f g _ => by
    have := h.projective
    obtain ⟨f', hf'⟩ := Projective.factors (P.ι.map f) (P.ι.map g)
    exact ⟨P.ι.preimage f', P.ι.map_injective (by rw [P.ι.map_comp, P.ι.map_preimage, hf'])⟩⟩
  epi := P.ι.epi_of_epi_map h.epi
  essential {W} f hf := P.ι.epi_of_epi_map
    (h.essential (P.ι.map f) (by rw [← Functor.map_comp]; infer_instance))

/-- **Filtrations in a Serre class**: a filtration of an object isomorphic to `Y.obj`, whose
layers lift to objects satisfying `S'`, is a filtration of `Y` in the full subcategory. -/
theorem hasFiltration_of_ι {S : ObjectProperty C} {S' : ObjectProperty P.FullSubcategory}
    (h : ∀ Y : P.FullSubcategory, S Y.obj → S' Y) {X : C} (hX : HasFiltration S X)
    {Y : P.FullSubcategory} (i : X ≅ Y.obj) : HasFiltration S' Y := by
  induction hX generalizing Y with
  | zero hX => exact .zero ((isZero_fullSubcategory_iff P).2 (hX.of_iso i.symm))
  | @extension Z T hT h₁ h₃ j ih =>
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
    exact .extension T' hT' (ih (Y := ⟨_, hP₁⟩) (Iso.refl _)) (h ⟨_, hP₃⟩ h₃)
      ⟨ObjectProperty.isoMk _ e⟩

end Serre

/-! ### The corner as an algebra -/

section CornerAlgebra

variable {k : Type*} [CommSemiring k] {R : Type*} [Semiring R] [Algebra k R] {e : R}

/-- `c • x` stays in the corner `e R e`. -/
theorem corner_smul_mem' (idem : IsIdempotentElem e) (c : k) {x : R}
    (hx : x ∈ Subsemigroup.corner e) : c • x ∈ Subsemigroup.corner e := by
  rw [Subsemigroup.mem_corner_iff idem] at hx ⊢
  rw [mul_smul_comm, smul_mul_assoc, hx.1, hx.2]
  exact ⟨rfl, rfl⟩

/-- The corner `e R e` of a `k`-algebra `R` is a `k`-algebra with unit `e`, acting by
`c • x = c x`. -/
@[instance_reducible]
def idempotentCornerAlgebra (idem : IsIdempotentElem e) : Algebra k idem.Corner where
  smul c x := ⟨c • x.1, corner_smul_mem' idem c x.2⟩
  algebraMap :=
    { toFun := fun c => ⟨c • e, corner_smul_mem' idem c ((Subsemigroup.mem_corner_iff idem).2
        ⟨idem.eq, idem.eq⟩)⟩
      map_one' := Subtype.ext (one_smul k e)
      map_mul' := fun a b => Subtype.ext (by
        change (a * b) • e = (a • e) * (b • e)
        rw [smul_mul_smul_comm, idem.eq])
      map_zero' := Subtype.ext (zero_smul k e)
      map_add' := fun a b => Subtype.ext (add_smul a b e) }
  commutes' c x := Subtype.ext (by
    have hx := (Subsemigroup.mem_corner_iff idem).1 x.2
    change (c • e) * x.1 = x.1 * (c • e)
    rw [smul_mul_assoc, mul_smul_comm, hx.1, hx.2])
  smul_def' c x := Subtype.ext (by
    have hx := (Subsemigroup.mem_corner_iff idem).1 x.2
    change c • x.1 = (c • e) * x.1
    rw [smul_mul_assoc, hx.1])

end CornerAlgebra

/-! ### The labelling of finitely generated modules -/

section Labelling

variable {A : Type u} [Ring A] [IsNoetherianRing A] {T : Type*} [Fintype T] {e : T → A}
  {Ξ₀ : Type u} [PartialOrder Ξ₀] {β : T → Ξ₀} {S : T → ModuleCat.{u} A}
  (hsum : ∑ t, e t = 1) (hK : HasStandardQuotients e β S) (hfin : Finite (SimpleLabel A))

attribute [local instance] preservesFiniteLimits_ι preservesFiniteColimits_ι

/-- Subobjects of finitely generated modules are finitely generated. -/
theorem exists_fg_of_mono {X : FGModuleCat A} {Y : ModuleCat.{u} A}
    (f : Y ⟶ (moduleFinite A).ι.obj X) (_ : Mono f) :
    ∃ Z : FGModuleCat A, Nonempty ((moduleFinite A).ι.obj Z ≅ Y) :=
  ⟨⟨Y, (moduleFinite A).prop_of_mono f X.2⟩, ⟨Iso.refl _⟩⟩

/-- Quotients of finitely generated modules are finitely generated. -/
theorem exists_fg_of_epi {X : FGModuleCat A} {Y : ModuleCat.{u} A}
    (g : (moduleFinite A).ι.obj X ⟶ Y) (_ : Epi g) :
    ∃ Z : FGModuleCat A, Nonempty ((moduleFinite A).ι.obj Z ≅ Y) :=
  ⟨⟨Y, (moduleFinite A).prop_of_epi g X.2⟩, ⟨Iso.refl _⟩⟩

/-- The simple module of a label, as a finitely generated module. -/
abbrev SimpleLabel.fgSimple (l : SimpleLabel A) : FGModuleCat A :=
  ⟨l.simple, moduleFinite_of_isSimpleModule A l.simple⟩

/-- **The labelling of finitely generated modules** (Losev–Webster, arXiv:1303.1336v3,
Definition 2.1): the labelling `simpleLabelling` restricted to `FGModuleCat A`, which contains
every simple module. -/
abbrev fgLabelling : SimpleLabelling (FGModuleCat A) (Set.range β) :=
  (simpleLabelling hsum hK hfin).pullback (moduleFinite A).ι (fun f hf => exists_fg_of_mono f hf)
    SimpleLabel.fgSimple (fun _ => Iso.refl _)

/-- `C_{≤ξ}` of `fgLabelling` consists of the finitely generated modules in `C_{≤ξ}`. -/
theorem fgLabelling_le_iff (ξ : Set.range β) (X : FGModuleCat A) :
    (fgLabelling hsum hK hfin).le ξ X ↔ (simpleLabelling hsum hK hfin).le ξ X.obj :=
  (simpleLabelling hsum hK hfin).pullback_le_iff _ _ (fun g hg => exists_fg_of_epi g hg) _ _ ξ X

/-- `C_{<ξ}` of `fgLabelling` consists of the finitely generated modules in `C_{<ξ}`. -/
theorem fgLabelling_lt_iff (ξ : Set.range β) (X : FGModuleCat A) :
    (fgLabelling hsum hK hfin).lt ξ X ↔ (simpleLabelling hsum hK hfin).lt ξ X.obj :=
  (simpleLabelling hsum hK hfin).pullback_lt_iff _ _ (fun g hg => exists_fg_of_epi g hg) _ _ ξ X

variable (he : OrthogonalIdempotents e)

include he in
/-- `C_{≤ξ}` of `fgLabelling` is a Serre class. -/
theorem isSerreClass_fgLabelling_le (ξ : Set.range β) :
    ((fgLabelling hsum hK hfin).le ξ).IsSerreClass := by
  have := isSerreClass_simpleLabelling_le hsum hK hfin he.idem ξ
  rw [show (fgLabelling hsum hK hfin).le ξ =
      ((simpleLabelling hsum hK hfin).le ξ).inverseImage (moduleFinite A).ι from
    funext fun X => propext (fgLabelling_le_iff hsum hK hfin ξ X)]
  infer_instance

include he in
/-- `C_{<ξ}` of `fgLabelling` is a Serre class inside `C_{≤ξ}`. -/
theorem isSerreClass_fgLabelling_ltIn (ξ : Set.range β)
    [((fgLabelling hsum hK hfin).le ξ).IsSerreClass] :
    ((fgLabelling hsum hK hfin).ltIn ξ).IsSerreClass := by
  have := isSerreClass_lt (β := Set.rangeFactorization β) he.idem _
    (isGreatest_simpleLabelling hsum hK hfin) ξ
  rw [show (fgLabelling hsum hK hfin).ltIn ξ =
      ((simpleLabelling hsum hK hfin).lt ξ).inverseImage
        (((fgLabelling hsum hK hfin).le ξ).ι ⋙ (moduleFinite A).ι) from
    funext fun X => propext (fgLabelling_lt_iff hsum hK hfin ξ X.obj)]
  infer_instance

include he in
/-- For a lower set `U` of labels, the finitely generated modules all of whose simple
subquotients have labels in `U` form a Serre class (they are the finitely generated modules
supported in `U`). -/
theorem isSerreClass_fgLabelling_spannedBy {U : Set (Set.range β)} (hU : IsLowerSet U) :
    (spannedBy fun L => ∃ l, (fgLabelling hsum hK hfin).ρ l ∈ U ∧
      Nonempty (L ≅ (fgLabelling hsum hK hfin).simple l)).IsSerreClass := by
  have := isSerreClass_supportedIn e (Set.rangeFactorization β) he.idem U
  rw [show (spannedBy fun L => ∃ l, (fgLabelling hsum hK hfin).ρ l ∈ U ∧
      Nonempty (L ≅ (fgLabelling hsum hK hfin).simple l)) =
      (supportedIn e (Set.rangeFactorization β) U).inverseImage (moduleFinite A).ι from
    funext fun X => propext (((simpleLabelling hsum hK hfin).pullback_spannedBy_iff _ _
      (fun g hg => exists_fg_of_epi g hg) _ _ (· ∈ U) X).trans (by
        rw [supportedIn_eq_spannedBy he.idem _ (isGreatest_simpleLabelling hsum hK hfin) hU]
        rfl))]
  infer_instance

end Labelling

/-! ### The functors `π_ξ` and `Δ_ξ` on finitely generated modules -/

section Strata

variable (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsNoetherianRing A] {T : Type*} [Fintype T] {e : T → A} {Ξ₀ : Type u} [PartialOrder Ξ₀]
  {β : T → Ξ₀} {S : T → ModuleCat.{u} A} (hsum : ∑ t, e t = 1)
  (hK : HasStandardQuotients e β S) (hfin : Finite (SimpleLabel A)) (he : OrthogonalIdempotents e)

attribute [local instance] preservesFiniteLimits_ι preservesFiniteColimits_ι

omit [IsNoetherianRing A] [Fintype T] in
/-- `A ⧸ I_ξ` is finite-dimensional. -/
theorem finite_stratumRing (ξ : Ξ₀) : Module.Finite k (StratumRing e β ξ) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (stratumIdeal e β ξ)).toLinearMap
    Ideal.Quotient.mk_surjective

omit [IsNoetherianRing A] in
include k in
/-- The corner `ē_ξ (A ⧸ I_ξ) ē_ξ` of a finite-dimensional algebra is left noetherian. -/
theorem isNoetherianRing_stratumCorner (ξ : Ξ₀) :
    IsNoetherianRing (StratumCorner β ξ he) := by
  let _ := idempotentCornerAlgebra (k := k) (isIdempotentElem_stratumIdempotent_mk β ξ he)
  have := finite_stratumRing k (e := e) (β := β) ξ
  have : Module.Finite k (StratumCorner β ξ he) :=
    Module.Finite.of_injective
      ({ toFun := Subtype.val
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : StratumCorner β ξ he →ₗ[k] StratumRing e β ξ)
      fun _ _ h => Subtype.ext h
  exact isNoetherian_of_tower k inferInstance

omit [IsNoetherianRing A] in
include k in
/-- **`π_ξ` preserves finite generation**: `e_ξ M` is a finitely generated module over the
corner when `M` is a finitely generated `A`-module. -/
theorem moduleFinite_labelStratumQuotient (ξ : Set.range β)
    (Y : ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory) (hY : Module.Finite A Y.obj) :
    Module.Finite (StratumCorner β ξ.1 he) ((labelStratumQuotient hsum hK hfin he ξ).obj Y) := by
  let Z := (labelStratumEquiv hsum hK hfin he ξ).functor.obj Y
  let N := (stratumEquivalence e β ξ.1).inverse.obj Z
  let i : (ModuleCat.restrictScalars (Ideal.Quotient.mk (stratumIdeal e β ξ.1))).obj N ≅ Y.obj :=
    (supportedIn e β (Set.Iic ξ.1)).ι.mapIso ((stratumEquivalence e β ξ.1).counitIso.app Z)
  have : Module.Finite A ((ModuleCat.restrictScalars
      (Ideal.Quotient.mk (stratumIdeal e β ξ.1))).obj N) :=
    Module.Finite.equiv i.toLinearEquiv.symm
  have : Module.Finite (StratumRing e β ξ.1) N :=
    Module.Finite.of_surjective_compatible
      (M := (ModuleCat.restrictScalars (Ideal.Quotient.mk (stratumIdeal e β ξ.1))).obj N)
      (AddMonoidHom.id N) Function.surjective_id (Ideal.Quotient.mk _)
      (fun a m => ModuleCat.restrictScalars.smul_def _ a m)
  let _ := idempotentCornerAlgebra (k := k) (isIdempotentElem_stratumIdempotent_mk β ξ.1 he)
  have := finite_stratumRing k (e := e) (β := β) ξ.1
  exact InductionAlong.Res.finite k (φ := stratumCornerIncl β ξ.1 he) (fun _ _ => rfl) (M := N)

omit [FiniteDimensional k A] [IsNoetherianRing A] in
/-- **`Δ_ξ` preserves finite generation**. -/
theorem moduleFinite_labelStandardization (ξ : Set.range β)
    (N : ModuleCat.{u} (StratumCorner β ξ.1 he)) [Module.Finite (StratumCorner β ξ.1 he) N] :
    Module.Finite A ((labelStandardization hsum hK hfin he ξ).obj N).obj := by
  have : Module.Finite (StratumRing e β ξ.1)
      (InductionAlong.Ind N (stratumCornerIncl β ξ.1 he)) := InductionAlong.Ind.finite
  refine Module.Finite.of_surjective_compatible
    (M := InductionAlong.Ind N (stratumCornerIncl β ξ.1 he)) (AddMonoidHom.id _)
    Function.surjective_id (Function.surjInv (Ideal.Quotient.mk_surjective (I :=
      stratumIdeal e β ξ.1))) (fun r m => ?_)
  have h := ModuleCat.restrictScalars.smul_def (Ideal.Quotient.mk (stratumIdeal e β ξ.1))
    (M := (InductionAlong.functor.{u, u} (stratumCornerIncl β ξ.1 he)).obj N)
    (Function.surjInv Ideal.Quotient.mk_surjective r) m
  rw [Function.surjInv_eq (f := Ideal.Quotient.mk (stratumIdeal e β ξ.1))] at h
  exact h.symm

/-- The inclusion of finitely generated `C_{≤ξ}` into `C_{≤ξ}`. -/
abbrev fgLeInclusion (ξ : Set.range β) :
    ((fgLabelling hsum hK hfin).le ξ).FullSubcategory ⥤
      ((simpleLabelling hsum hK hfin).le ξ).FullSubcategory :=
  ((simpleLabelling hsum hK hfin).le ξ).lift
    (((fgLabelling hsum hK hfin).le ξ).ι ⋙ (moduleFinite A).ι)
    (fun X => (fgLabelling_le_iff hsum hK hfin ξ X.obj).1 X.2)

/-- `fgLeInclusion` is fully faithful. -/
def fgLeInclusionFullyFaithful (ξ : Set.range β) :
    (fgLeInclusion hsum hK hfin ξ).FullyFaithful :=
  .ofFullyFaithful _

/-- **The quotient functor** `π_ξ : C_{≤ξ} ⥤ FGModuleCat (ē_ξ (A ⧸ I_ξ) ē_ξ)` on finitely
generated modules, `M ↦ e_ξ M` (Losev–Webster, arXiv:1303.1336v3, Definition 2.1). -/
def fgStratumQuotient (ξ : Set.range β) :
    ((fgLabelling hsum hK hfin).le ξ).FullSubcategory ⥤ FGModuleCat (StratumCorner β ξ.1 he) :=
  (moduleFinite _).lift (fgLeInclusion hsum hK hfin ξ ⋙ labelStratumQuotient hsum hK hfin he ξ)
    (fun X => moduleFinite_labelStratumQuotient k hsum hK hfin he ξ _ X.obj.2)

/-- **The standardization functor** `Δ_ξ` on finitely generated modules (Losev–Webster,
arXiv:1303.1336v3, Definition 2.1). -/
def fgStandardization (ξ : Set.range β) :
    FGModuleCat (StratumCorner β ξ.1 he) ⥤ ((fgLabelling hsum hK hfin).le ξ).FullSubcategory :=
  ((fgLabelling hsum hK hfin).le ξ).lift
    ((moduleFinite A).lift ((moduleFinite _).ι ⋙ labelStandardization hsum hK hfin he ξ ⋙
      ((simpleLabelling hsum hK hfin).le ξ).ι)
      (fun N => by have := N.2; exact moduleFinite_labelStandardization hsum hK hfin he ξ N.obj))
    (fun N => (fgLabelling_le_iff hsum hK hfin ξ _).2
      ((labelStandardization hsum hK hfin he ξ).obj N.obj).2)

/-- **`Δ_ξ ⊣ π_ξ`** on finitely generated modules, restricted from
`labelStandardizationAdjunction`. -/
def fgStandardizationAdjunction (ξ : Set.range β) :
    fgStandardization hsum hK hfin he ξ ⊣ fgStratumQuotient k hsum hK hfin he ξ :=
  (labelStandardizationAdjunction hsum hK hfin he ξ).restrictFullyFaithful
    (moduleFinite _).fullyFaithfulι (fgLeInclusionFullyFaithful hsum hK hfin ξ)
    (Iso.refl _) (Iso.refl _)

/-- **`Δ_ξ` is fully faithful** on finitely generated modules. -/
theorem fgStandardization_full_faithful (ξ : Set.range β) :
    (fgStandardization hsum hK hfin he ξ).Full ∧
      (fgStandardization hsum hK hfin he ξ).Faithful := by
  obtain ⟨h1, h2⟩ := InductionAlong.functor_full_faithful.{u, u} (stratumCornerIncl β ξ.1 he)
    (stratumCornerIncl_injective β ξ.1 he) (stratumCornerIncl_corner β ξ.1 he)
  have : (labelStandardization hsum hK hfin he ξ).Full := by
    unfold labelStandardization; infer_instance
  have : (labelStandardization hsum hK hfin he ξ).Faithful := by
    unfold labelStandardization; infer_instance
  have : (fgStandardization hsum hK hfin he ξ ⋙ fgLeInclusion hsum hK hfin ξ).Full :=
    inferInstanceAs ((moduleFinite _).ι ⋙ labelStandardization hsum hK hfin he ξ).Full
  have : (fgStandardization hsum hK hfin he ξ ⋙ fgLeInclusion hsum hK hfin ξ).Faithful :=
    inferInstanceAs ((moduleFinite _).ι ⋙ labelStandardization hsum hK hfin he ξ).Faithful
  exact ⟨.of_comp_faithful _ (fgLeInclusion hsum hK hfin ξ),
    .of_comp _ (fgLeInclusion hsum hK hfin ξ)⟩

include k in
/-- **`Δ_ξ` is exact** on finitely generated modules when it is on all modules. -/
theorem fgStandardization_preservesMonomorphisms (ξ : Set.range β)
    (hmono : (InductionAlong.functor.{u, u} (stratumCornerIncl β ξ.1 he) ⋙
      (stratumEquivalence e β ξ.1).functor).PreservesMonomorphisms) :
    (fgStandardization hsum hK hfin he ξ).PreservesMonomorphisms := by
  have := isNoetherianRing_stratumCorner k (β := β) he ξ.1
  have := labelStandardization_preservesMonomorphisms hsum hK hfin he ξ hmono
  have : (fgStandardization hsum hK hfin he ξ ⋙
      fgLeInclusion hsum hK hfin ξ).PreservesMonomorphisms :=
    inferInstanceAs
      ((moduleFinite _).ι ⋙ labelStandardization hsum hK hfin he ξ).PreservesMonomorphisms
  exact Functor.preservesMonomorphisms_of_preserves_of_reflects _ (fgLeInclusion hsum hK hfin ξ)

/-- **The kernel of `π_ξ`** on finitely generated modules is `C_{<ξ}`. -/
theorem fgStratumQuotient_kernel (ξ : Set.range β) :
    (fgStratumQuotient k hsum hK hfin he ξ).kernel = (fgLabelling hsum hK hfin).ltIn ξ := by
  funext X
  apply propext
  change IsZero _ ↔ (fgLabelling hsum hK hfin).lt ξ X.obj
  rw [isZero_fullSubcategory_iff, fgLabelling_lt_iff, simpleLabelling_lt hsum hK hfin he.idem]
  exact (congrFun (stratumQuotient_kernel β ξ.1 he)
    ((labelStratumEquiv hsum hK hfin he ξ).functor.obj
      ((fgLeInclusion hsum hK hfin ξ).obj X))).to_iff

/-- **`π_ξ` is the quotient `C_{≤ξ} → C_{≤ξ}/C_{<ξ}`** on finitely generated modules
(Losev–Webster, arXiv:1303.1336v3, Definition 2.1): an exact functor with the fully faithful left
adjoint `Δ_ξ`, whose kernel is `C_{<ξ}`. -/
theorem fgStratumQuotient_isLocalization (ξ : Set.range β)
    [((fgLabelling hsum hK hfin).le ξ).IsSerreClass]
    [((fgLabelling hsum hK hfin).ltIn ξ).IsSerreClass] :
    (fgStratumQuotient k hsum hK hfin he ξ).IsLocalization
      ((fgLabelling hsum hK hfin).ltIn ξ).isoModSerre := by
  have := isNoetherianRing_stratumCorner k (β := β) he ξ.1
  have := isSerreClass_simpleLabelling_le hsum hK hfin he.idem ξ
  obtain ⟨_, _⟩ := fgStandardization_full_faithful hsum hK hfin he ξ
  have : PreservesFiniteLimits (labelStratumQuotient hsum hK hfin he ξ) := by
    unfold labelStratumQuotient stratumQuotient; infer_instance
  have : PreservesFiniteColimits (labelStratumQuotient hsum hK hfin he ξ) := by
    unfold labelStratumQuotient stratumQuotient; infer_instance
  have : PreservesFiniteLimits (fgLeInclusion hsum hK hfin ξ ⋙
      ((simpleLabelling hsum hK hfin).le ξ).ι) :=
    inferInstanceAs (PreservesFiniteLimits (((fgLabelling hsum hK hfin).le ξ).ι ⋙
      (moduleFinite A).ι))
  have : PreservesFiniteColimits (fgLeInclusion hsum hK hfin ξ ⋙
      ((simpleLabelling hsum hK hfin).le ξ).ι) :=
    inferInstanceAs (PreservesFiniteColimits (((fgLabelling hsum hK hfin).le ξ).ι ⋙
      (moduleFinite A).ι))
  have := preservesFiniteLimits_of_reflects_of_preserves (fgLeInclusion hsum hK hfin ξ)
    ((simpleLabelling hsum hK hfin).le ξ).ι
  have := preservesFiniteColimits_of_reflects_of_preserves (fgLeInclusion hsum hK hfin ξ)
    ((simpleLabelling hsum hK hfin).le ξ).ι
  have : PreservesFiniteLimits (fgStratumQuotient k hsum hK hfin he ξ ⋙ (moduleFinite _).ι) :=
    inferInstanceAs (PreservesFiniteLimits
      (fgLeInclusion hsum hK hfin ξ ⋙ labelStratumQuotient hsum hK hfin he ξ))
  have : PreservesFiniteColimits (fgStratumQuotient k hsum hK hfin he ξ ⋙ (moduleFinite _).ι) :=
    inferInstanceAs (PreservesFiniteColimits
      (fgLeInclusion hsum hK hfin ξ ⋙ labelStratumQuotient hsum hK hfin he ξ))
  have := preservesFiniteLimits_of_reflects_of_preserves (fgStratumQuotient k hsum hK hfin he ξ)
    (moduleFinite (StratumCorner β ξ.1 he)).ι
  have := preservesFiniteColimits_of_reflects_of_preserves (fgStratumQuotient k hsum hK hfin he ξ)
    (moduleFinite (StratumCorner β ξ.1 he)).ι
  rw [← isoModSerre_congr (fgStratumQuotient_kernel k hsum hK hfin he ξ)]
  exact Abelian.isLocalization_isoModSerre_kernel_of_fullyFaithful_leftAdjoint _
    (fgStandardizationAdjunction k hsum hK hfin he ξ)

/-- **The standard stratification of finitely generated `A`-modules by idempotents**
(Losev–Webster, arXiv:1303.1336v3, Definition 2.1), for a finite-dimensional algebra `A` with
orthogonal idempotents `e(t)` summing to `1`, labelled by `β`, under the standard-quotient
hypothesis (K): `C_ξ` is the category of finitely generated modules over the corner
`ē_ξ (A ⧸ I_ξ) ē_ξ`. The inputs are those of `idempotentStandardStratification` (for all
modules): the exactness of `Δ_ξ` (`hmono`), the projective covers `P(λ) ⟶ L(λ)` and
`P_ξ(λ) ⟶ π_ξ L(λ)`, and the condition on projectives (`exists_epi`); finite generation of the
projective covers and of the filtrations is automatic. -/
def fgStandardStratification
    [∀ ξ, ((fgLabelling hsum hK hfin).le ξ).IsSerreClass]
    [∀ ξ, ((fgLabelling hsum hK hfin).ltIn ξ).IsSerreClass]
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
    StandardStratification (fgLabelling hsum hK hfin) :=
  have hsimple (l : SimpleLabel A) : Module.Finite A l.simple :=
    moduleFinite_of_isSimpleModule A l.simple
  have hproj (l : SimpleLabel A) : Module.Finite A (proj l) :=
    moduleFinite_of_isProjectiveCover A (isProjectiveCover l) (hsimple l)
  have hsub (l : SimpleLabel A) :
      Module.Finite (StratumCorner β (greatestLabel hsum hK l).1 he) (subProj l) :=
    moduleFinite_of_isProjectiveCover _ (isSubProjectiveCover l)
      (moduleFinite_labelStratumQuotient k hsum hK hfin he _
        ⟨l.simple, (simpleLabelling hsum hK hfin).le_simple l⟩ (hsimple l))
  { Sub := fun ξ => FGModuleCat (StratumCorner β ξ.1 he)
    π := fgStratumQuotient k hsum hK hfin he
    isLocalization := fun ξ => fgStratumQuotient_isLocalization k hsum hK hfin he ξ
    Δ := fgStandardization hsum hK hfin he
    adj := fgStandardizationAdjunction k hsum hK hfin he
    preservesMono := fun ξ =>
      fgStandardization_preservesMonomorphisms k hsum hK hfin he ξ (hmono ξ)
    proj := fun l => ⟨proj l, hproj l⟩
    projCover := fun l => ObjectProperty.homMk (projCover l)
    isProjectiveCover := fun l => IsProjectiveCover.of_ι _ (isProjectiveCover l)
    subProj := fun l => ⟨subProj l, hsub l⟩
    subProjCover := fun l => ObjectProperty.homMk (subProjCover l)
    isSubProjectiveCover := fun l => by
      have := isNoetherianRing_stratumCorner k (β := β) he ((fgLabelling hsum hK hfin).ρ l).1
      exact IsProjectiveCover.of_ι _ (isSubProjectiveCover l)
    exists_epi := fun l => by
      obtain ⟨f, hf, hfil⟩ := exists_epi l
      let g : (⟨proj l, hproj l⟩ : FGModuleCat A) ⟶ ((fgStandardization hsum hK hfin he
          (greatestLabel hsum hK l)).obj ⟨subProj l, hsub l⟩).obj := ObjectProperty.homMk f
      refine ⟨g, (moduleFinite A).ι.epi_of_epi_map hf, ?_⟩
      exact hasFiltration_of_ι (moduleFinite A)
        (fun Y ⟨l', hl', ⟨i⟩⟩ => ⟨l', hl', ⟨ObjectProperty.isoMk _ i⟩⟩) hfil
        (PreservesKernel.iso (moduleFinite A).ι g).symm }

end Strata

end

end Categorification.TensorProductCategorification
