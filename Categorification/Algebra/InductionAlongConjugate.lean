/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.InductionAlong

/-!
# Induction along conjugate maps

Two maps `f, g : A → B` are conjugate by `U, U' ∈ B` (`IsConjugateMaps`) if
`g x = U f(x) U'`, `f(x) U' = U' g(x)` and `f(x) U' U = f(x)`. For nonunital ring maps, induction
along `f` and along `g` are then isomorphic, by `z ⊗ m ↦ z U' ⊗ m` with inverse
`w ⊗ m ↦ w U ⊗ m` (`InductionAlong.conjugateIso`). This is how moving a strand past a block of
strands it crosses freely identifies two inductions of cyclotomic KLR modules (Webster,
arXiv:1309.3796v3, Corollary 5.27).
-/

namespace Categorification

/-- `f` and `g` are conjugate by `U` and `U'`: `g x = U f(x) U'`, `f(x) U' = U' g(x)` and
`f(x) U' U = f(x)`. -/
structure IsConjugateMaps {A B : Type*} [Mul B] (f g : A → B) (U U' : B) : Prop where
  eq : ∀ x, g x = U * f x * U'
  intertwine : ∀ x, f x * U' = U' * g x
  cancel : ∀ x, f x * U' * U = f x

namespace IsConjugateMaps

variable {A A' B B' : Type*} [Mul B] {f g : A → B} {U U' : B}

theorem congr {f' g' : A → B} (h : IsConjugateMaps f g U U') (hf : ∀ x, f x = f' x)
    (hg : ∀ x, g x = g' x) : IsConjugateMaps f' g' U U' where
  eq x := by rw [← hf, ← hg]; exact h.eq x
  intertwine x := by rw [← hf, ← hg]; exact h.intertwine x
  cancel x := by rw [← hf]; exact h.cancel x

theorem precomp (h : IsConjugateMaps f g U U') (ρ : A' → A) :
    IsConjugateMaps (fun x => f (ρ x)) (fun x => g (ρ x)) U U' where
  eq x := h.eq (ρ x)
  intertwine x := h.intertwine (ρ x)
  cancel x := h.cancel (ρ x)

theorem map [Mul B'] {F : Type*} [FunLike F B B'] [MulHomClass F B B']
    (h : IsConjugateMaps f g U U') (θ : F) :
    IsConjugateMaps (fun x => θ (f x)) (fun x => θ (g x)) (θ U) (θ U') where
  eq x := by rw [h.eq, map_mul, map_mul]
  intertwine x := by rw [← map_mul, h.intertwine, map_mul]
  cancel x := by rw [← map_mul, ← map_mul, h.cancel]

end IsConjugateMaps

noncomputable section

namespace InductionAlong

open CategoryTheory

universe u w

variable {A B : Type u} [Ring A] [Ring B] {φ ψ : A →ₙ+* B} {U U' : B}

theorem intertwines_of_isConjugateMaps (h : IsConjugateMaps φ ψ U U') : Intertwines φ ψ U' :=
  h.intertwine

theorem intertwines_symm_of_isConjugateMaps (h : IsConjugateMaps φ ψ U U') :
    Intertwines ψ φ U := fun a => by
  rw [h.eq, mul_assoc U (φ a) U', mul_assoc U, h.cancel]

/-- **Induction along conjugate maps**: `z ⊗ m ↦ z U' ⊗ m`, with inverse `w ⊗ m ↦ w U ⊗ m`. -/
def conjugateIso (h : IsConjugateMaps φ ψ U U') : functor.{u, w} φ ≅ functor ψ where
  hom := natTrans (intertwines_of_isConjugateMaps h)
  inv := natTrans (intertwines_symm_of_isConjugateMaps h)
  hom_inv_id := by
    rw [natTrans_comp, natTrans_eq_of_unit_mul _ (Intertwines.unit φ)
      (by rw [← mul_assoc, h.cancel, unit_mul_unit]), natTrans_unit]
  inv_hom_id := by
    have hc : φ 1 * (U' * U) = φ 1 := by rw [← mul_assoc, h.cancel]
    have h1 : ψ 1 * (U * U') = ψ 1 := by
      rw [h.eq 1]
      simp only [mul_assoc]
      rw [← mul_assoc U' U U', ← mul_assoc (φ 1), hc]
    rw [natTrans_comp, natTrans_eq_of_unit_mul _ (Intertwines.unit ψ)
      (by rw [h1, unit_mul_unit]), natTrans_unit]

@[simp] theorem conjugateIso_hom (h : IsConjugateMaps φ ψ U U') :
    (conjugateIso.{u, w} h).hom = natTrans (intertwines_of_isConjugateMaps h) :=
  rfl

end InductionAlong

end

end Categorification
