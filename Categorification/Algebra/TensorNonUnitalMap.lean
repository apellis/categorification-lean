/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.TensorProduct.Basic
import Categorification.Algebra.PiTensorProductNonUnitalMap

/-!
# Tensor products of nonunital algebra maps

The tensor product `f ⊗ g : A ⊗ B → A' ⊗ B'` of two nonunital algebra maps is a nonunital algebra
map (`tensorMapNonUnital`). If `f` is onto and the image of `g` contains the corner `e B' e`, the
image of `f ⊗ g` contains the corner `(1 ⊗ e)(A' ⊗ B')(1 ⊗ e)`
(`exists_tensorMapNonUnital_eq`). This is used to assemble the corner of the cyclotomic KLR
algebra of `g^{⊕n}` at the copy-sorted idempotent, for Webster, arXiv:1309.3796v3,
Corollary 5.27, where the maps of the copies are nonunital.
-/

namespace Categorification

open scoped TensorProduct

variable {R A B A' B' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [Ring A'] [Algebra R A'] [Ring B'] [Algebra R B']

/-- The tensor product of two nonunital algebra maps. -/
noncomputable def tensorMapNonUnital (f : A →ₙₐ[R] A') (g : B →ₙₐ[R] B') :
    A ⊗[R] B →ₙₐ[R] A' ⊗[R] B' where
  toFun := TensorProduct.map f.linear g.linear
  map_smul' c x := LinearMap.map_smul _ c x
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' x y := by
    induction x with
    | tmul a b =>
      induction y with
      | tmul a' b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          NonUnitalAlgHom.linear, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]

@[simp] theorem tensorMapNonUnital_tmul (f : A →ₙₐ[R] A') (g : B →ₙₐ[R] B') (a : A) (b : B) :
    tensorMapNonUnital f g (a ⊗ₜ b) = f a ⊗ₜ g b :=
  rfl

/-- **The image of `f ⊗ g` contains a corner.** If `f` is onto and every `e b e` is a value of `g`,
every `(1 ⊗ e) w (1 ⊗ e)` is a value of `f ⊗ g`. -/
theorem exists_tensorMapNonUnital_eq (f : A →ₙₐ[R] A') (g : B →ₙₐ[R] B')
    (hf : Function.Surjective f) {e : B'} (hg : ∀ b, ∃ x, g x = e * b * e) (w : A' ⊗[R] B') :
    ∃ x, tensorMapNonUnital f g x = (1 ⊗ₜ e) * w * (1 ⊗ₜ e) := by
  induction w with
  | tmul a' b' =>
    obtain ⟨a, rfl⟩ := hf a'
    obtain ⟨x, hx⟩ := hg b'
    refine ⟨a ⊗ₜ x, ?_⟩
    rw [tensorMapNonUnital_tmul, hx, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add w w' hw hw' =>
    obtain ⟨x, hx⟩ := hw
    obtain ⟨x', hx'⟩ := hw'
    exact ⟨x + x', by rw [map_add, hx, hx', mul_add, add_mul]⟩

end Categorification
