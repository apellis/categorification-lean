/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.PiTensorProductNonUnitalMap
import Categorification.Algebra.PiTensorProductCons
import Categorification.Algebra.TensorNonUnitalMap

/-!
# Splitting off the first factor of a tensor product of nonunital maps

Splitting off the first factor (`PiTensorProduct.consAlgEquiv`) takes the tensor product
`⊗_r f_r` of nonunital algebra maps (`PiTensorProduct.nonUnitalMap`) to
`f_0 ⊗ (⊗_j f_{j+1})` (`PiTensorProduct.consAlgEquiv_nonUnitalMap`). This is used for induction
on one factor of the tensor product of cyclotomic KLR algebras of the copies of `g^{⊕n}`
(Webster, arXiv:1309.3796v3, Corollary 5.27).
-/

namespace PiTensorProduct

open Categorification
open scoped TensorProduct

variable {R : Type*} [CommRing R]

section Fixed

variable {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
  [∀ i, Algebra R (A i)]

/-- A tensor product of maps that fix every element fixes every element. -/
theorem nonUnitalMap_apply_of_forall {f : ∀ i, A i →ₙₐ[R] A i} (hf : ∀ i a, f i a = a)
    (x : ⨂[R] i, A i) : nonUnitalMap f x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, nonUnitalMap_tprod]
    congr 2
    funext i
    exact hf i (a i)
  | add x x' hx hx' => rw [map_add, hx, hx']

theorem nonUnitalMap_congr {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra R (B i)]
    {f g : ∀ i, A i →ₙₐ[R] B i} (h : ∀ i, f i = g i) (x : ⨂[R] i, A i) :
    nonUnitalMap f x = nonUnitalMap g x := by
  rw [funext h]

end Fixed

/-- **Splitting off the first factor of `⊗_r f_r`.** -/
theorem consAlgEquiv_nonUnitalMap {n : ℕ} {A B : Fin (n + 1) → Type*} [∀ r, Ring (A r)]
    [∀ r, Algebra R (A r)] [∀ r, Ring (B r)] [∀ r, Algebra R (B r)]
    (f : ∀ r, A r →ₙₐ[R] B r) (x : ⨂[R] r, A r) :
    consAlgEquiv R B (nonUnitalMap f x) =
      tensorMapNonUnital (f 0) (nonUnitalMap fun j : Fin n => f j.succ) (consAlgEquiv R A x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, map_smul, map_smul, map_smul, nonUnitalMap_tprod, consAlgEquiv_tprod,
      consAlgEquiv_tprod, tensorMapNonUnital_tmul, nonUnitalMap_tprod]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]

end PiTensorProduct
