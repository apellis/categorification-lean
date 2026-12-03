/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.ExtTorDualityModule
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Injectivity of the middle trace test

The trace proof of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, tests the two
composites on projective outer factors with an injective middle factor. The field dual
of the right regular middle block is injective as a left module. Evaluating at one
reduces extension of a module map to extension of a linear functional over the field.
-/

noncomputable section

namespace Categorification

open CategoryTheory

variable (k A : Type) [Field k] [Ring A] [Algebra k A]

/-- The field dual of the right regular module is an injective left module. In the
singleton tests of Webster v3, Lemma 7.19, this applies to the middle block. -/
theorem injective_regularRightDual : Injective (ModuleCat.of A (RightDual k A)) := by
  constructor
  intro X Y f i hi
  let : Module k X := Module.compHom X (algebraMap k A)
  let : Module k Y := Module.compHom Y (algebraMap k A)
  let iField : X →ₗ[k] Y :=
    { toFun := i.hom
      map_add' := map_add i.hom
      map_smul' c x := i.hom.map_smul (algebraMap k A c) x }
  have hiField : LinearMap.ker iField = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective i).1 hi)
  obtain ⟨r, hr⟩ := iField.exists_leftInverse_of_injective hiField
  let atOne : X →ₗ[k] k :=
    { toFun := fun x => (f.hom x).toDual 1
      map_add' x y := by
        rw [map_add]
        rfl
      map_smul' c x := by
        change (f.hom ((algebraMap k A c) • x)).toDual 1 = _
        rw [map_smul, rightDual_smul_apply]
        change (f.hom x).toDual (1 * algebraMap k A c) = _
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul]
        rfl }
  let extension := atOne.comp r
  let lift : Y →ₗ[A] RightDual k A :=
    { toFun := fun y => show RightDual k A from
        { toFun := fun a => extension (a • y)
          map_add' a b := by rw [add_smul, map_add]
          map_smul' c a := by
            change extension ((c • a) • y) = c • extension (a • y)
            rw [Algebra.smul_def, mul_smul]
            exact extension.map_smul c (a • y) }
      map_add' y z := LinearMap.ext fun a => by
        change extension (a • (y + z)) = extension (a • y) + extension (a • z)
        rw [smul_add, map_add]
      map_smul' a y := LinearMap.ext fun b => by
        change extension (b • (a • y)) = extension ((b * a) • y)
        rw [mul_smul] }
  refine ⟨ModuleCat.ofHom lift, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro a
  change extension (a • i.hom x) = (f.hom x).toDual a
  rw [← map_smul]
  have h := congrArg atOne (LinearMap.congr_fun hr (a • x))
  change extension (i.hom (a • x)) = atOne (a • x) at h
  rw [h]
  change (f.hom (a • x)).toDual 1 = _
  rw [map_smul, rightDual_smul_apply]
  change (f.hom x).toDual (1 * a) = _
  rw [one_mul]

/-- The middle field-dual test has no positive Ext from the cap module (or any other
ordinary module), as required on the right-hand side of Webster v3, Lemma 7.19. -/
theorem subsingleton_ext_regularRightDual (X : ModuleCat.{0} A) (n : ℕ) (hn : 0 < n) :
    Subsingleton (Abelian.Ext.{0} X (ModuleCat.of A (RightDual k A)) n) := by
  let : Injective (ModuleCat.of A (RightDual k A)) := injective_regularRightDual k A
  cases n with
  | zero => exact False.elim (by omega)
  | succ n => exact Abelian.Ext.subsingleton_of_injective X (ModuleCat.of A (RightDual k A)) n

end Categorification
