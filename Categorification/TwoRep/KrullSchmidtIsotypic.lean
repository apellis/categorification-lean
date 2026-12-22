/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.TwoRep.KrullSchmidt
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Summands of powers of a simple object

The cancellation laws of `TwoRep.KrullSchmidt` (Cautis–Lauda, arXiv:1111.1431v3, §3.1) assume
finite-dimensional Hom spaces, which fails for categories of all modules. For objects built
from one simple object `U` no finiteness is needed: `End U` is a division ring (Schur), and
`Hom(X, U)` is a module over it whose rank counts the copies of `U` in `X`.

In an idempotent complete preadditive category with finite biproducts and kernels:

* `IsRetractOfPow.nonempty_iso`: a retract `X` of `U^{⊕ N}` is isomorphic to `U^{⊕ r}`, where
  `r = rank_{End U} Hom(X, U) ≤ N` (`IsRetractOfPow.finite_and_finrank_le`);
* `eq_of_biproduct_iso`: `U^{⊕ r} ≅ U^{⊕ s}` implies `r = s`;
* `cancel_biprod_of_isRetractOfPow`: the first cancellation law `A ⊕ X ≅ A ⊕ Y ⇒ X ≅ Y` for
  such retracts.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace Categorification.TwoRep

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Hom

/-- Precomposition with an isomorphism, as an `End U`-linear equivalence. -/
def homLinearEquivOfIso {X Y : C} (e : X ≅ Y) (U : C) : (X ⟶ U) ≃ₗ[End U] (Y ⟶ U) where
  toFun f := e.inv ≫ f
  invFun g := e.hom ≫ g
  map_add' f g := Preadditive.comp_add _ _ _ _ _ _
  map_smul' a f := (Category.assoc _ _ _).symm
  left_inv f := by simp
  right_inv g := by simp

variable [HasBinaryBiproducts C]

/-- Maps out of `A ⊞ B` into `U`, as an `End U`-linear equivalence. -/
def biprodHomLinearEquiv (A B U : C) : (A ⊞ B ⟶ U) ≃ₗ[End U] (A ⟶ U) × (B ⟶ U) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  invFun g := biprod.desc g.1 g.2
  map_add' f g := by ext <;> simp
  map_smul' a f := by
    ext
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).symm
  left_inv f := by ext <;> simp
  right_inv g := by ext <;> simp

end Hom

section Biproduct

variable {J : Type} [Fintype J] [HasFiniteBiproducts C] [HasBinaryBiproducts C]

/-- Maps out of a finite biproduct into `U`, as an `End U`-linear equivalence. -/
def biproductHomLinearEquiv (f : J → C) (U : C) : (⨁ f ⟶ U) ≃ₗ[End U] (∀ j, f j ⟶ U) where
  toFun g j := biproduct.ι f j ≫ g
  invFun g := biproduct.desc g
  map_add' g h := by ext; simp
  map_smul' a g := by ext j; exact (Category.assoc _ _ _).symm
  left_inv g := by ext; simp
  right_inv g := by ext; simp

/-- `⨁_{Option J} f ≅ f none ⊞ ⨁_J f ∘ some`. -/
def biproductOptionIso (f : Option J → C) : ⨁ f ≅ f none ⊞ ⨁ fun j => f (some j) where
  hom := biprod.lift (biproduct.π f none) (biproduct.lift fun j => biproduct.π f (some j))
  inv := biprod.desc (biproduct.ι f none) (biproduct.desc fun j => biproduct.ι f (some j))
  hom_inv_id := by
    rw [biprod.lift_desc, biproduct.lift_desc, ← biproduct.total, Fintype.sum_option]
  inv_hom_id := by
    ext <;> simp
    rename_i a b
    by_cases h : a = b
    · subst h; simp
    · rw [biproduct.ι_π_ne _ h, biproduct.ι_π_ne _ ((Option.some_injective J).ne h)]

end Biproduct

section Isotypic

variable [HasFiniteBiproducts C] [HasBinaryBiproducts C] [HasKernels C] (U : C) [Simple U]

omit [HasBinaryBiproducts C] in
/-- `Hom(U^{⊕ r}, U)` has rank `r` over the division ring `End U`. -/
theorem finrank_biproduct_hom (r : ℕ) :
    Module.finrank (End U) ((⨁ fun _ : Fin r => U) ⟶ U) = r := by
  rw [(biproductHomLinearEquiv (fun _ : Fin r => U) U).finrank_eq]
  exact Module.finrank_fin_fun (End U)

omit [HasBinaryBiproducts C] in
/-- **The multiplicity of `U^{⊕ r}` is `r`**: `U^{⊕ r} ≅ U^{⊕ s}` forces `r = s`, for `U`
simple. No finiteness of Hom spaces is needed. -/
theorem eq_of_biproduct_iso {r s : ℕ}
    (e : (⨁ fun _ : Fin r => U) ≅ ⨁ fun _ : Fin s => U) : r = s := by
  rw [← finrank_biproduct_hom U r, ← finrank_biproduct_hom U s]
  exact (homLinearEquivOfIso e U).finrank_eq

/-- A retract of `U^{⊕ N}`: `i ≫ p = 𝟙 X`. -/
structure IsRetractOfPow (X : C) (N : ℕ) where
  /-- The inclusion. -/
  i : X ⟶ ⨁ fun _ : Fin N => U
  /-- The projection. -/
  p : (⨁ fun _ : Fin N => U) ⟶ X
  i_p : i ≫ p = 𝟙 X

variable {U} [IsIdempotentComplete C]

instance : Module.Finite (End U) (U ⟶ U) := inferInstanceAs (Module.Finite (End U) (End U))

omit [HasBinaryBiproducts C] [IsIdempotentComplete C] in
/-- For a retract `X` of `U^{⊕ N}`, `Hom(X, U)` embeds into `Hom(U^{⊕ N}, U)`. -/
theorem IsRetractOfPow.finite_and_finrank_le {X : C} {N : ℕ} (R : IsRetractOfPow U X N) :
    Module.Finite (End U) (X ⟶ U) ∧ Module.finrank (End U) (X ⟶ U) ≤ N := by
  let φ : (X ⟶ U) →ₗ[End U] ((⨁ fun _ : Fin N => U) ⟶ U) :=
    { toFun := fun g => R.p ≫ g
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun _ _ => (Category.assoc _ _ _).symm }
  have hφ : Function.Injective φ := fun g h hgh => by
    have := congrArg (fun t => R.i ≫ t) hgh
    simpa [φ, ← Category.assoc, R.i_p] using this
  have : Module.Finite (End U) ((⨁ fun _ : Fin N => U) ⟶ U) :=
    Module.Finite.equiv (biproductHomLinearEquiv (fun _ : Fin N => U) U).symm
  refine ⟨Module.Finite.of_injective φ hφ, ?_⟩
  rw [← finrank_biproduct_hom U N]
  exact LinearMap.finrank_le_finrank_of_injective hφ

omit [HasBinaryBiproducts C] [IsIdempotentComplete C] in
/-- A nonzero retract of `U^{⊕ N}` has `U` as a retract. -/
theorem IsRetractOfPow.exists_retract {X : C} {N : ℕ} (R : IsRetractOfPow U X N)
    (hX : ¬ IsZero X) : ∃ (f : U ⟶ X) (g : X ⟶ U), f ≫ g = 𝟙 U := by
  have hpi : R.p ≫ R.i ≠ 0 := fun h => hX <| by
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 X = (R.i ≫ R.p) ≫ (R.i ≫ R.p) := by rw [R.i_p, Category.id_comp]
      _ = R.i ≫ (R.p ≫ R.i) ≫ R.p := by simp only [Category.assoc]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  obtain ⟨j, hj⟩ : ∃ j, biproduct.ι (fun _ : Fin N => U) j ≫ R.p ≫ R.i ≠ 0 := by
    by_contra! h
    exact hpi (biproduct.hom_ext' _ _ fun j => by simpa using h j)
  obtain ⟨l, hl⟩ : ∃ l, (biproduct.ι (fun _ : Fin N => U) j ≫ R.p ≫ R.i) ≫
      biproduct.π (fun _ : Fin N => U) l ≠ 0 := by
    by_contra! h
    exact hj (biproduct.hom_ext _ _ fun l => by simpa using h l)
  set a := (biproduct.ι (fun _ : Fin N => U) j ≫ R.p ≫ R.i) ≫
    biproduct.π (fun _ : Fin N => U) l with ha
  have := isIso_of_hom_simple hl
  refine ⟨biproduct.ι (fun _ : Fin N => U) j ≫ R.p,
    R.i ≫ biproduct.π (fun _ : Fin N => U) l ≫ inv a, ?_⟩
  simpa only [ha, Category.assoc] using IsIso.hom_inv_id a

omit [HasBinaryBiproducts C] [IsIdempotentComplete C] in
/-- A retract of a retract of `U^{⊕ N}`. -/
def IsRetractOfPow.ofRetract {X Y : C} {N : ℕ} (R : IsRetractOfPow U X N) (a : Y ⟶ X)
    (b : X ⟶ Y) (hab : a ≫ b = 𝟙 Y) : IsRetractOfPow U Y N where
  i := a ≫ R.i
  p := R.p ≫ b
  i_p := by rw [Category.assoc, ← Category.assoc R.i, R.i_p, Category.id_comp, hab]

omit [HasBinaryBiproducts C] [IsIdempotentComplete C] in
/-- A retract of `U^{⊕ N}` with `Hom(X, U) = 0` is zero. -/
theorem IsRetractOfPow.isZero_of_finrank_eq_zero {X : C} {N : ℕ} (R : IsRetractOfPow U X N)
    (h : Module.finrank (End U) (X ⟶ U) = 0) : IsZero X := by
  by_contra hX
  obtain ⟨f, g, hfg⟩ := R.exists_retract hX
  have := R.finite_and_finrank_le.1
  have hg : g ≠ 0 := fun hg => Simple.not_isZero U (by
    rw [IsZero.iff_id_eq_zero, ← hfg, hg, comp_zero])
  have : Nontrivial (X ⟶ U) := ⟨⟨g, 0, hg⟩⟩
  exact ((Module.finrank_pos_iff_of_free (End U) (X ⟶ U)).mpr this).ne' h

/-- **A summand of `U^{⊕ N}`, for `U` simple, is `U^{⊕ r}`**, with `r` the rank of `Hom(X, U)`
over the division ring `End U` (so `r ≤ N`, `eq_of_biproduct_iso` shows `r` is determined).
This needs an idempotent complete preadditive category with finite biproducts and kernels,
and no finiteness of Hom spaces. -/
theorem IsRetractOfPow.nonempty_iso {X : C} {N : ℕ} (R : IsRetractOfPow U X N) :
    Nonempty (X ≅ ⨁ fun _ : Fin (Module.finrank (End U) (X ⟶ U)) => U) := by
  suffices H : ∀ (n : ℕ) (X : C), IsRetractOfPow U X N →
      Module.finrank (End U) (X ⟶ U) = n → Nonempty (X ≅ ⨁ fun _ : Fin n => U) from
    H _ X R rfl
  intro n
  induction n with
  | zero =>
    intro X R h
    have h0 : IsZero (⨁ fun _ : Fin 0 => U) := by
      rw [IsZero.iff_id_eq_zero]
      exact biproduct.hom_ext _ _ fun j => j.elim0
    exact ⟨(R.isZero_of_finrank_eq_zero h).iso h0⟩
  | succ n ih =>
    intro X R h
    have hX : ¬ IsZero X := fun hX => by
      have : Subsingleton (X ⟶ U) := ⟨fun a b => hX.eq_of_src a b⟩
      have := R.finite_and_finrank_le.1
      rw [Module.finrank_eq_zero_of_subsingleton (End U) (X ⟶ U)] at h
      exact Nat.succ_ne_zero n h.symm
    obtain ⟨f, g, hfg⟩ := R.exists_retract hX
    obtain ⟨Y, ⟨e⟩⟩ := exists_iso_biprod_of_retract f g hfg
    have RY : IsRetractOfPow U Y N :=
      R.ofRetract (biprod.inr ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)
    have := RY.finite_and_finrank_le.1
    have hY : Module.finrank (End U) (Y ⟶ U) = n := by
      have h1 := (homLinearEquivOfIso e U).finrank_eq
      rw [(biprodHomLinearEquiv U Y U).finrank_eq, Module.finrank_prod,
        show Module.finrank (End U) (U ⟶ U) = 1 from Module.finrank_self (End U), h] at h1
      omega
    obtain ⟨eY⟩ := ih Y RY hY
    exact ⟨e ≪≫ biprod.mapIso (Iso.refl U) eY ≪≫
      (biproductOptionIso fun _ : Option (Fin n) => U).symm ≪≫
      (biproduct.whiskerEquiv (finSuccEquiv n) fun _ => Iso.refl U).symm⟩

/-- **First cancellation law for isotypic objects** (cf. Cautis–Lauda, arXiv:1111.1431v3, §3.1,
there for Hom-finite categories): for retracts `A`, `X`, `Y` of powers of a simple `U`,
`A ⊕ X ≅ A ⊕ Y` implies `X ≅ Y`. -/
theorem cancel_biprod_of_isRetractOfPow {A X Y : C} {N : ℕ} (RA : IsRetractOfPow U A N)
    (RX : IsRetractOfPow U X N) (RY : IsRetractOfPow U Y N) (e : A ⊞ X ≅ A ⊞ Y) :
    Nonempty (X ≅ Y) := by
  have := RA.finite_and_finrank_le.1
  have := RX.finite_and_finrank_le.1
  have := RY.finite_and_finrank_le.1
  have h := (homLinearEquivOfIso e U).finrank_eq
  rw [(biprodHomLinearEquiv A X U).finrank_eq, (biprodHomLinearEquiv A Y U).finrank_eq,
    Module.finrank_prod, Module.finrank_prod] at h
  have hXY : Module.finrank (End U) (X ⟶ U) = Module.finrank (End U) (Y ⟶ U) := by omega
  obtain ⟨eX⟩ := RX.nonempty_iso
  obtain ⟨eY⟩ := RY.nonempty_iso
  rw [hXY] at eX
  exact ⟨eX ≪≫ eY.symm⟩

end Isotypic

end Categorification.TwoRep
