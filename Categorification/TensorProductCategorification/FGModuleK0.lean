/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CompositionFactors
import Categorification.TensorProductCategorification.AbelianK0
import Categorification.TensorProductCategorification.FinitelyGeneratedStratification

/-!
# The Grothendieck group of finitely generated modules over an artinian ring

For a ring `A` that is left noetherian and left artinian (for example a finite-dimensional
algebra over a field), finitely generated modules have finite length, and the Grothendieck
group `G₀(A) = K⁰(FGModuleCat A)` (`AbelianK0`) is free on the classes of the simple modules:
the class `[M]` corresponds to the composition factors of `M` with multiplicity
(Jordan–Hölder, `Module.compositionFactors`). This is the group `K⁰` of the weight spaces of a
tensor product categorification (Losev–Webster, arXiv:1303.1336v3, §3.2, TPC2) when they are
module categories over finite-dimensional algebras.

## Main definitions and results

* `AbelianK0.of_eq_add_of_shortExact_ι`: a short exact sequence of `C` with middle term in a
  Serre class `P` gives a relation in `K⁰` of `P`.
* `fgFactors M`: the composition factors of `M`, with integer multiplicities.
* `fgK0Factors : G₀(A) →+ (SimpleClass A →₀ ℤ)`, `[M] ↦ fgFactors M`.
* `simpleFG c`: a chosen finitely generated simple module of class `c`.
* `fgK0Equiv : G₀(A) ≃+ (SimpleClass A →₀ ℤ)` and `fgK0Basis : Basis (SimpleClass A) ℤ G₀(A)`
  with `fgK0Basis c = [L_c]` (`fgK0Basis_apply`).
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits _root_.Module

universe v

/-! ### Short exact sequences in a Serre class -/

section Serre

variable {C : Type*} [Category* C] [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]

/-- A short exact sequence of `C` whose middle term lies in a Serre class `P`, as a short
complex of the full subcategory of `P`. -/
def liftShortComplex {T : ShortComplex C} (hT : T.ShortExact) (h₂ : P T.X₂) :
    ShortComplex P.FullSubcategory :=
  haveI := hT.mono_f
  haveI := hT.epi_g
  ShortComplex.mk (X₁ := ⟨_, P.prop_of_mono T.f h₂⟩) (X₂ := ⟨_, h₂⟩)
    (X₃ := ⟨_, P.prop_of_epi T.g h₂⟩) (ObjectProperty.homMk T.f) (ObjectProperty.homMk T.g)
    (P.ι.map_injective (by simp))

/-- The lifted short complex is short exact. -/
theorem liftShortComplex_shortExact {T : ShortComplex C} (hT : T.ShortExact) (h₂ : P T.X₂) :
    (liftShortComplex P hT h₂).ShortExact :=
  ShortExact.reflects_shortExact_of_faithful P.ι
    (ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp [liftShortComplex]) (by simp [liftShortComplex])).symm hT)

end Serre

/-! ### Composition factors on `G₀` -/

section FG

variable {A : Type v} [Ring A] [IsNoetherianRing A] [IsArtinianRing A]

attribute [local instance] preservesFiniteLimits_ι preservesFiniteColimits_ι

/-- A finitely generated module over a noetherian artinian ring has finite length. -/
theorem isFiniteLength_fg (M : FGModuleCat A) : IsFiniteLength A M.obj := by
  have : Module.Finite A M.obj := M.2
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

variable (A) in
/-- The composition factors of a finitely generated module, with integer multiplicities. -/
def fgFactors (M : FGModuleCat A) : SimpleClass.{v, v} A →₀ ℤ :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (compositionFactors A M.obj)

/-- `fgFactors` is additive on short exact sequences. -/
theorem fgFactors_shortExact (S : ShortComplex (FGModuleCat A)) (hS : S.ShortExact) :
    fgFactors A S.X₂ = fgFactors A S.X₁ + fgFactors A S.X₃ := by
  have h := compositionFactors_eq_of_shortExact
    (hS.map_of_exact (moduleFinite A).ι) (isFiniteLength_fg S.X₁) (isFiniteLength_fg S.X₃)
  simp only [fgFactors, ← map_add]
  exact congrArg _ h

variable (A) in
/-- **Composition factors on the Grothendieck group**: `[M] ↦ fgFactors M`. -/
def fgK0Factors : AbelianK0 (FGModuleCat A) →+ (SimpleClass.{v, v} A →₀ ℤ) :=
  AbelianK0.lift (fgFactors A) fgFactors_shortExact

/-- `fgK0Factors [M] = fgFactors M`. -/
@[simp]
theorem fgK0Factors_of (M : FGModuleCat A) :
    fgK0Factors A (AbelianK0.of M) = fgFactors A M :=
  AbelianK0.lift_of _ _ M

/-- A chosen simple module of class `c`, as a finitely generated module. -/
def simpleFG (c : SimpleClass.{v, v} A) : FGModuleCat A :=
  haveI := c.out.2
  ⟨c.out.1, moduleFinite_of_isSimpleModule A c.out.1⟩

instance (c : SimpleClass.{v, v} A) : IsSimpleModule A (simpleFG c).obj := c.out.2

omit [IsNoetherianRing A] [IsArtinianRing A] in
/-- The chosen simple module has class `c`. -/
theorem mk_simpleFG (c : SimpleClass.{v, v} A) :
    SimpleClass.mk (R := A) (simpleFG c).obj = c :=
  (congrArg (Quotient.mk _) (Subtype.ext rfl)).trans (Quotient.out_eq c)

omit [IsNoetherianRing A] [IsArtinianRing A] in
/-- The composition factors of a simple module. -/
theorem fgFactors_of_isSimpleModule (L : FGModuleCat A) [IsSimpleModule A L.obj] :
    fgFactors A L = Finsupp.single (SimpleClass.mk (R := A) L.obj) 1 := by
  rw [fgFactors, compositionFactors_of_isSimpleModule]
  simp

variable (A) in
/-- The inverse map: the class `c` goes to `[L_c]`. -/
def fgK0OfFactors : (SimpleClass.{v, v} A →₀ ℤ) →+ AbelianK0 (FGModuleCat A) :=
  Finsupp.liftAddHom fun c => zmultiplesHom _ (AbelianK0.of (simpleFG c))

omit [IsArtinianRing A] in
/-- `fgK0OfFactors` on a single class. -/
theorem fgK0OfFactors_single (c : SimpleClass.{v, v} A) (n : ℤ) :
    fgK0OfFactors A (Finsupp.single c n) = n • AbelianK0.of (simpleFG c) := by
  simp [fgK0OfFactors]

omit [IsArtinianRing A] in
/-- A simple module is the class of its own composition factors. -/
theorem of_eq_fgK0OfFactors_of_isSimpleModule (L : FGModuleCat A) [IsSimpleModule A L.obj] :
    AbelianK0.of L = fgK0OfFactors A (fgFactors A L) := by
  rw [fgFactors_of_isSimpleModule, fgK0OfFactors_single, one_smul]
  obtain ⟨e⟩ := SimpleClass.nonempty_linearEquiv (R := A) (S := L.obj)
    (T := (simpleFG (SimpleClass.mk (R := A) L.obj)).obj) (mk_simpleFG _).symm
  exact AbelianK0.of_eq_of_iso (ObjectProperty.isoMk _ e.toModuleIso)

/-- The number of composition factors of a module. -/
def numFactors (M : FGModuleCat A) : ℕ := (compositionFactors A M.obj).sum fun _ m => m

/-- `numFactors` is additive on short exact sequences. -/
theorem numFactors_shortExact (S : ShortComplex (FGModuleCat A)) (hS : S.ShortExact) :
    numFactors S.X₂ = numFactors S.X₁ + numFactors S.X₃ := by
  have h := compositionFactors_eq_of_shortExact
    (hS.map_of_exact (moduleFinite A).ι) (isFiniteLength_fg S.X₁) (isFiniteLength_fg S.X₃)
  rw [numFactors, numFactors, numFactors]
  change (compositionFactors A (S.map (moduleFinite A).ι).X₂).sum _ = _
  rw [h, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rfl

/-- **Every class is the class of its composition factors**, by induction on the number of
composition factors, splitting off a simple submodule. -/
theorem of_eq_fgK0OfFactors (M : FGModuleCat A) :
    AbelianK0.of M = fgK0OfFactors A (fgFactors A M) := by
  suffices h : ∀ n (M : FGModuleCat A), numFactors M = n →
      AbelianK0.of M = fgK0OfFactors A (fgFactors A M) from h _ M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hn
  by_cases hM : Subsingleton M.obj
  · rw [AbelianK0.of_zero ((isZero_fullSubcategory_iff _).2
      (ModuleCat.isZero_of_subsingleton _)), fgFactors, compositionFactors_of_subsingleton]
    simp
  have : Module.Finite A M.obj := M.2
  have : Nontrivial M.obj := not_subsingleton_iff_nontrivial.1 hM
  obtain ⟨S, hS, -⟩ := (IsAtomic.eq_bot_or_exists_atom_le (⊤ : Submodule A M.obj)).resolve_left
    top_ne_bot
  have : IsSimpleModule A S := isSimpleModule_iff_isAtom.2 hS
  let T : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.mk (ModuleCat.ofHom S.subtype) (ModuleCat.ofHom S.mkQ) (by ext; simp)
  have hT : T.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mpr
        (LinearMap.exact_subtype_mkQ S)
      mono_f := (ModuleCat.mono_iff_injective _).2 S.injective_subtype
      epi_g := (ModuleCat.epi_iff_surjective _).2 S.mkQ_surjective }
  let T' := liftShortComplex (moduleFinite A) hT M.2
  have hT' := liftShortComplex_shortExact (moduleFinite A) hT M.2
  have : IsSimpleModule A T'.X₁.obj := inferInstanceAs (IsSimpleModule A S)
  have h₁ : numFactors T'.X₁ = 1 := by
    rw [numFactors, compositionFactors_of_isSimpleModule, Finsupp.sum_single_index rfl]
  have hlt : numFactors T'.X₃ < n := by
    have := numFactors_shortExact T' hT'
    change numFactors M = _ at this
    omega
  change AbelianK0.of T'.X₂ = fgK0OfFactors A (fgFactors A T'.X₂)
  rw [AbelianK0.of_eq_add_of_shortExact hT', fgFactors_shortExact T' hT', map_add,
    of_eq_fgK0OfFactors_of_isSimpleModule T'.X₁, ih _ hlt T'.X₃ rfl]

variable (A) in
/-- **`G₀` of a noetherian artinian ring is free on the simple modules**: the class of a
finitely generated module corresponds to its composition factors (Jordan–Hölder). -/
def fgK0Equiv : AbelianK0 (FGModuleCat A) ≃+ (SimpleClass.{v, v} A →₀ ℤ) :=
  AddMonoidHom.toAddEquiv (fgK0Factors A) (fgK0OfFactors A)
    (AbelianK0.hom_ext fun M => by simpa using (of_eq_fgK0OfFactors M).symm)
    (Finsupp.addHom_ext fun c n => by
      simp [fgK0OfFactors_single, fgFactors_of_isSimpleModule, mk_simpleFG])

/-- `fgK0Equiv [M] = fgFactors M`. -/
@[simp]
theorem fgK0Equiv_of (M : FGModuleCat A) : fgK0Equiv A (AbelianK0.of M) = fgFactors A M :=
  fgK0Factors_of M

variable (A) in
/-- **The basis of `G₀(A)` given by the simple modules.** -/
def fgK0Basis : Basis (SimpleClass.{v, v} A) ℤ (AbelianK0 (FGModuleCat A)) :=
  Basis.ofRepr (fgK0Equiv A).toIntLinearEquiv

/-- The basis vector of a class `c` is the class of the simple module `L_c`. -/
theorem fgK0Basis_apply (c : SimpleClass.{v, v} A) :
    fgK0Basis A c = AbelianK0.of (simpleFG c) := by
  rw [fgK0Basis, Basis.coe_ofRepr]
  change (fgK0Equiv A).symm (Finsupp.single c 1) = _
  rw [AddEquiv.symm_apply_eq, fgK0Equiv_of, fgFactors_of_isSimpleModule, mk_simpleFG]

end FG

end Categorification.TensorProductCategorification
