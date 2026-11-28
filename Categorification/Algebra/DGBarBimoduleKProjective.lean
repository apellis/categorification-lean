/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DGBarBimodule
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# K-projectivity of the bar resolution over an algebra over a field

Let `U` be an algebra over a field `k`, regarded as a dg ring concentrated in degree `0`, and `N`
a dg `U`-module concentrated in degree `0`. Then every term `U ⊗_ℤ (U⟦1⟧)^{⊗ n} ⊗_ℤ N` of the bar
construction `Bar(U, N)` (`DG.Bar`) is concentrated in degree `-n` and is a projective
`U`-module, since `U ⊗_ℤ V ≅ U ⊗_k (k ⊗_ℤ V)` is free over `U`. A dg module concentrated in one
degree whose underlying module is projective is K-projective (`isKProjective_of_concentrated`),
so `Bar(U, N)` is K-projective (`isKProjective_bar`). With the bimodule structure of
`Categorification.BarBimodule`, the augmentation `Bar(U, N) → N` is then a K-projective bimodule
resolution of an `(U, B)`-bimodule concentrated in degree `0` (`barResolution_isKProjective`).

It supplies the bimodule resolution in the bimodule form of B. Webster, *Knot invariants and
higher representation theory*, arXiv:1309.3796v3, proof of Proposition 7.22 (b). The results
are generic dg algebra.

## Main results

* `Categorification.isKProjective_of_concentrated`: a dg module over a ring in degree `0`,
  concentrated in one degree and projective as a module, is K-projective.
* `Categorification.projective_tensor_int`: `U ⊗_ℤ V` is a projective `U`-module for an algebra
  `U` over a field.
* `Categorification.BarBimodule.isKProjective_bar`: `Bar(U, N)` is K-projective over `U`.
-/

open DG DG.Bar TensorProduct DirectSum

open scoped DG.DegreeZero

universe w u

noncomputable section

namespace Categorification

section Concentrated

variable {X : Type*} [AddCommGroup X] [DGAddCommGroup X]

theorem eq_zero_of_mem_grading_of_mem_grading {i j : ℤ} (hij : i ≠ j) {x : X}
    (hi : x ∈ grading i) (hj : x ∈ grading j) : x = 0 := by
  have h := DirectSum.decompose_of_mem_ne (grading (M := X)) hi hij
  rwa [DirectSum.decompose_of_mem_same _ hj] at h

theorem d_eq_zero_of_concentrated {j : ℤ} (hX : ∀ x : X, x ∈ grading j) (x : X) : d x = 0 :=
  eq_zero_of_mem_grading_of_mem_grading (by omega : j + 1 ≠ j) (d_mem (hX x)) (hX (d x))

theorem tensor_concentrated {Y : Type*} [AddCommGroup Y] [DGAddCommGroup Y] {i j : ℤ}
    (hX : ∀ x : X, x ∈ grading i) (hY : ∀ y : Y, y ∈ grading j) (z : X ⊗[ℤ] Y) :
    z ∈ grading (i + j) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact tmul_mem_grading (hX x) (hY y)
  | add z z' hz hz' => exact add_mem hz hz'

theorem shift_concentrated {j : ℤ} (hX : ∀ x : X, x ∈ grading j) (n : ℤ) (x : Shift n X) :
    x ∈ grading (j - n) := by
  obtain ⟨x, rfl⟩ := Shift.mk_surjective x
  rw [Shift.mem_grading_iff, sub_add_cancel]
  exact hX x

end Concentrated

section KProjective

variable {A : Type u} [Ring A]
  {P : Type u} [AddCommGroup P] [DGAddCommGroup P] [Module A P] [DGModule A P]

omit [DGModule A P] in
private theorem twist_degreeZero (k : ℤ) (a : A) : Shift.twist A k a = a := by
  rw [Shift.twist_of_mem (DegreeZero.mem_grading_iff.mpr (Or.inl rfl) : a ∈ grading 0),
    mul_zero, koszulSign_zero, one_smul]

open scoped Classical in
/-- **A dg module concentrated in one degree with projective underlying module is
K-projective**, over a ring concentrated in degree `0`: it is a direct summand of a shift of the
free dg module `⨁_{p ∈ P} A`. -/
theorem isKProjective_of_concentrated {j : ℤ} (hP : ∀ p : P, p ∈ grading j)
    [Module.Projective A P] : IsKProjective.{w} A P := by
  let F := ⨁ _ : P, A
  have hF : ∀ x : F, x ∈ grading 0 := fun x i =>
    DegreeZero.mem_grading_iff.mpr (Or.inl rfl)
  have hdF : ∀ x : F, d x = 0 := d_eq_zero_of_concentrated hF
  have hdP : ∀ p : P, d p = 0 := d_eq_zero_of_concentrated hP
  let ε : F →ₗ[A] P := DirectSum.toModule A P P fun p => LinearMap.toSpanSingleton A P p
  have hε : Function.Surjective ε := fun p =>
    ⟨DirectSum.lof A P (fun _ => A) p 1, by
      change DirectSum.toModule A P P (fun p => LinearMap.toSpanSingleton A P p)
        (DirectSum.lof A P (fun _ => A) p 1) = p
      rw [DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply, one_smul]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ε LinearMap.id hε
  have hK : IsKProjective.{w} A (Shift (-j) F) :=
    (IsKProjective.directSum fun _ => isKProjective_self A).shift (-j)
  let r : Shift (-j) F →ᵈᵍ[A] P :=
    { toFun := fun x => ε (Shift.unmk (-j) x)
      map_add' := fun x y => by rw [Shift.unmk_add, map_add]
      map_smul' := fun a x => by
        rw [Shift.unmk_smul_eq, twist_degreeZero, map_smul]; rfl
      map_mem' := fun {n x} hx => by
        by_cases hn : n = j
        · subst hn; exact hP _
        · have hx' : Shift.unmk (-j) x ∈ grading (n + -j) := Shift.unmk_mem_grading hx
          have h0 : Shift.unmk (-j) x = 0 :=
            eq_zero_of_mem_grading_of_mem_grading (by omega) hx' (hF _)
          change ε (Shift.unmk (-j) x) ∈ grading n
          rw [h0, map_zero]
          exact zero_mem _
      map_d' := fun x => by
        rw [Shift.unmk_d, hdF, smul_zero, map_zero, hdP] }
  let i : P →ᵈᵍ[A] Shift (-j) F :=
    { toFun := fun p => Shift.mk (-j) (s p)
      map_add' := fun p q => by rw [map_add, Shift.mk_add]
      map_smul' := fun a p => by
        rw [map_smul, RingHom.id_apply, Shift.smul_mk_eq, twist_degreeZero]
      map_mem' := fun {n p} hp => by
        by_cases hn : n = j
        · subst hn
          rw [Shift.mem_grading_iff, add_neg_cancel]
          exact hF _
        · rw [eq_zero_of_mem_grading_of_mem_grading hn hp (hP p), map_zero, Shift.mk_zero]
          exact zero_mem _
      map_d' := fun p => by
        rw [hdP, map_zero, Shift.mk_zero, Shift.d_mk, hdF, smul_zero, Shift.mk_zero] }
  refine hK.of_retract i r (Homotopic.of_eq ?_)
  ext p
  exact LinearMap.congr_fun hs p

end KProjective

section Projective

variable (k : Type u) [Field k] (U : Type u) [Ring U] [Algebra k U] (V : Type u) [AddCommGroup V]

include k in
/-- **`U ⊗_ℤ V` is a projective `U`-module** for an algebra `U` over a field `k`: it is
`U ⊗_k (k ⊗_ℤ V)`, and `k ⊗_ℤ V` is free over `k`. -/
theorem projective_tensor_int : Module.Projective U (U ⊗[ℤ] V) := by
  let b := Module.Free.chooseBasis k (k ⊗[ℤ] V)
  let e : (Module.Free.ChooseBasisIndex k (k ⊗[ℤ] V) →₀ U) ≃ₗ[U] U ⊗[ℤ] V :=
    (finsuppScalarRight k U U _).symm ≪≫ₗ
      (AlgebraTensorModule.congr (LinearEquiv.refl U U) b.repr).symm ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange ℤ k U U V
  exact Module.Projective.of_equiv' e

end Projective

namespace BarBimodule

variable {k : Type u} [Field k] {U : Type u} [Ring U] [Algebra k U]
  {N : Type u} [AddCommGroup N] [DGAddCommGroup N] [Module U N] [DGModule U N]

theorem level_concentrated (hN : ∀ m : N, m ∈ grading 0) (n : ℕ) (x : T U N n) :
    x ∈ grading (-(n : ℤ)) := by
  induction n with
  | zero => exact (hN x : _)
  | succ n ih =>
    have h := tensor_concentrated (shift_concentrated (X := U)
      (fun a => DegreeZero.mem_grading_iff.mpr (Or.inl rfl)) 1) ih
      (show Shift 1 U ⊗[ℤ] T U N n from x)
    have he : (0 : ℤ) - 1 + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he] at h
    exact h

theorem term_concentrated (hN : ∀ m : N, m ∈ grading 0) (n : ℕ) (y : Term U N n) :
    y ∈ grading (-(n : ℤ)) := by
  have h := tensor_concentrated (X := U) (fun a => DegreeZero.mem_grading_iff.mpr (Or.inl rfl))
    (level_concentrated hN n) y
  rwa [zero_add] at h

variable (k) in
include k in
theorem isKProjective_term (hN : ∀ m : N, m ∈ grading 0) (n : ℕ) :
    IsKProjective.{w} U (Term U N n) :=
  have := projective_tensor_int k U (T U N n)
  isKProjective_of_concentrated (term_concentrated hN n)

variable (k) in
include k in
/-- **`Bar(U, N)` is K-projective over `U`**, for an algebra `U` over a field and a dg module
`N` concentrated in degree `0`. -/
theorem isKProjective_bar (hN : ∀ m : N, m ∈ grading 0) : IsKProjective.{w} U (Bar U N) :=
  Bar.isKProjective (isKProjective_term k hN)

end BarBimodule

end Categorification
