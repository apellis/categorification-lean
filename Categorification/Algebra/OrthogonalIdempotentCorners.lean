/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Corners at a sum of orthogonal idempotents

For a finite family of orthogonal idempotents `e_x` of an algebra `B` over a field and
`E = Σ_x e_x`, the corner `E B E` is the direct sum of the corners `e_x B e_y`
(`orthogonalCornerEquiv`), so its dimension is the sum of their dimensions
(`finrank_corner_sum`).

This is the dimension count of Webster, arXiv:1309.3796v3, Corollary 5.27, for the copy-sorted
corner of the cyclotomic KLR algebra of `g^{⊕n}`.
-/

namespace Categorification

variable {k B : Type*} [Field k] [Ring B] [Algebra k B]

variable (k) in
/-- The corner `x B y` of an algebra, as a subspace. -/
def cornerSpace (x y : B) : Submodule k B :=
  LinearMap.range ((LinearMap.mulLeft k x).comp (LinearMap.mulRight k y))

theorem mem_cornerSpace {x y z : B} : z ∈ cornerSpace k x y ↔ ∃ b, x * (b * y) = z := by
  simp [cornerSpace]

variable {X : Type*} [Fintype X] [DecidableEq X] {e : X → B} (he : OrthogonalIdempotents e)
include he

omit [Fintype X] in
theorem mul_mul_of_mem_cornerSpace {x y : X} {z : B}
    (hz : z ∈ cornerSpace k (e x) (e y)) (x' y' : X) :
    e x' * z * e y' = if x' = x ∧ y = y' then z else 0 := by
  obtain ⟨b, rfl⟩ := mem_cornerSpace.1 hz
  have hl : e x' * e x = if x' = x then e x else 0 := by
    split_ifs with h
    · subst h; exact (he.idem x').eq
    · exact he.ortho h
  have hr : e y * e y' = if y = y' then e y else 0 := by
    split_ifs with h
    · subst h; exact (he.idem y).eq
    · exact he.ortho h
  calc e x' * (e x * (b * e y)) * e y' = (e x' * e x) * b * (e y * e y') := by
        simp only [mul_assoc]
    _ = _ := by
      rw [hl, hr]
      by_cases h1 : x' = x <;> by_cases h2 : y = y' <;> simp [h1, h2, mul_assoc]

omit [DecidableEq X] in
theorem sum_mul_self (x : X) : (∑ y, e y) * e x = e x := by
  rw [Finset.sum_mul, Finset.sum_eq_single x (fun y _ h => he.ortho h) (by simp),
    (he.idem x).eq]

omit [DecidableEq X] in
theorem mul_sum_self (x : X) : e x * (∑ y, e y) = e x := by
  rw [Finset.mul_sum, Finset.sum_eq_single x (fun y _ h => he.ortho (Ne.symm h)) (by simp),
    (he.idem x).eq]

omit he [DecidableEq X] in
/-- The sum of the corners `e_x B e_y`, as a linear map to `B`. -/
def orthogonalCornerSum (e : X → B) :
    (Π p : X × X, cornerSpace k (e p.1) (e p.2)) →ₗ[k] B where
  toFun c := ∑ p, (c p : B)
  map_add' c d := by simp [Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum]

omit he [DecidableEq X] in
theorem orthogonalCornerSum_apply (c : Π p : X × X, cornerSpace k (e p.1) (e p.2)) :
    orthogonalCornerSum e c = ∑ p, (c p : B) := rfl

theorem mul_orthogonalCornerSum_mul
    (c : Π p : X × X, cornerSpace k (e p.1) (e p.2)) (x y : X) :
    e x * orthogonalCornerSum e c * e y = c (x, y) := by
  rw [orthogonalCornerSum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single (x, y)]
  · rw [mul_mul_of_mem_cornerSpace he (c (x, y)).2]; simp
  · intro p _ hp
    rw [mul_mul_of_mem_cornerSpace he (c p).2, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact absurd (Prod.ext h1.symm h2) hp
  · simp

theorem orthogonalCornerSum_injective :
    Function.Injective (orthogonalCornerSum (k := k) e) := by
  intro c d h
  funext p
  apply Subtype.ext
  rw [← mul_orthogonalCornerSum_mul he c p.1 p.2, ← mul_orthogonalCornerSum_mul he d p.1 p.2, h]

omit [DecidableEq X] in
theorem range_orthogonalCornerSum :
    LinearMap.range (orthogonalCornerSum (k := k) e) = cornerSpace k (∑ x, e x) (∑ x, e x) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    refine mem_cornerSpace.2 ⟨orthogonalCornerSum e c, ?_⟩
    rw [orthogonalCornerSum_apply]
    set z := ∑ p, (c p : B)
    have h1 : z * ∑ x, e x = z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨b, hb⟩ := mem_cornerSpace.1 (c p).2
      rw [← hb, mul_assoc, mul_assoc, mul_sum_self he]
    have h2 : (∑ x, e x) * z = z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨b, hb⟩ := mem_cornerSpace.1 (c p).2
      rw [← hb, ← mul_assoc, sum_mul_self he]
    rw [h1, h2]
  · intro z hz
    obtain ⟨b, rfl⟩ := mem_cornerSpace.1 hz
    refine ⟨fun p => ⟨e p.1 * (b * e p.2), mem_cornerSpace.2 ⟨b, rfl⟩⟩, ?_⟩
    rw [orthogonalCornerSum_apply, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm

/-- The corner `E B E` at a sum `E = Σ_x e_x` of orthogonal idempotents is the direct sum of the
corners `e_x B e_y`. -/
noncomputable def orthogonalCornerEquiv :
    (Π p : X × X, cornerSpace k (e p.1) (e p.2)) ≃ₗ[k]
      cornerSpace k (∑ x, e x) (∑ x, e x) :=
  (LinearEquiv.ofInjective _ (orthogonalCornerSum_injective he)).trans
    (LinearEquiv.ofEq _ _ (range_orthogonalCornerSum he))

/-- The dimension of the corner `E B E` at a sum of orthogonal idempotents is the sum of the
dimensions of the corners `e_x B e_y`. -/
theorem finrank_corner_sum [FiniteDimensional k B] :
    Module.finrank k (cornerSpace k (∑ x, e x) (∑ x, e x)) =
      ∑ p : X × X, Module.finrank k (cornerSpace k (e p.1) (e p.2)) := by
  rw [← (orthogonalCornerEquiv he).finrank_eq, Module.finrank_pi_fintype]

/-- For a complete family of orthogonal idempotents, the dimension of the algebra is the sum of
the dimensions of the corners `e_x B e_y`. -/
theorem finrank_eq_sum_of_sum_eq_one [FiniteDimensional k B]
    (h1 : ∑ x, e x = 1) :
    Module.finrank k B = ∑ p : X × X, Module.finrank k (cornerSpace k (e p.1) (e p.2)) := by
  rw [← finrank_corner_sum he, h1]
  have : cornerSpace k (1 : B) 1 = ⊤ :=
    eq_top_iff.2 fun z _ => mem_cornerSpace.2 ⟨z, by simp⟩
  rw [this, finrank_top]

end Categorification
