/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.EndCornerPart

/-!
# The corner of a sum of orthogonal actions

Used for Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half: the window part
`e · S_+(X)` splits over the loadings `s` of `λ` into the corners `e'_s S_+(X)`.

Let `ψ = ∑ᵢ ψᵢ` be a finite sum of non-unital actions of a ring `R` on `V` that are orthogonal,
`ψᵢ(g) ψⱼ(g') = 0` for `i ≠ j`, and let `e ∈ R` be idempotent with `ψᵢ(e)` commuting with
`ψᵢ(R)` and `ψᵢ(1) ψᵢ(e) = ψᵢ(e)`. Then the corner `ψ(e) V` is the product of the corners
`ψᵢ(e) V`, as `R`-modules (`EndCornerPart.orthPiEquiv`), by `x ↦ (ψᵢ(e) x)ᵢ` with inverse
`(yᵢ) ↦ ∑ᵢ yᵢ`.

## Main definitions

* `Categorification.EndCornerPart.orthPiEquiv`.
-/

universe u

namespace Categorification

namespace EndCornerPart

open scoped BigOperators

variable {k : Type*} [CommRing k] {R : Type u} [Ring R] {V : Type u} [AddCommGroup V]
  [Module k V] {ι : Type*} [Fintype ι]
  (ψ : R →ₙ+* Module.End k V) (ψs : ι → R →ₙ+* Module.End k V) (e : R)
  (hsum : ∀ g, ψ g = ∑ i, ψs i g)
  (horth : ∀ i i', i ≠ i' → ∀ g g', ψs i g * ψs i' g' = 0) (he : e * e = e)
  (hcomm : ∀ g, ψ e * ψ g = ψ g * ψ e) (hone : ψ 1 * ψ e = ψ e)
  (hcomms : ∀ i g, ψs i e * ψs i g = ψs i g * ψs i e) (hones : ∀ i, ψs i 1 * ψs i e = ψs i e)

omit [Fintype ι] in
include horth in
/-- Orthogonality applied to a vector. -/
theorem orth_apply {i i' : ι} (h : i ≠ i') (g g' : R) (v : V) :
    ψs i g (ψs i' g' v) = 0 := by
  rw [← Module.End.mul_apply, horth i i' h g g', LinearMap.zero_apply]

include hsum horth in
/-- `ψᵢ(g) ψ(g') = ψᵢ(g) ψᵢ(g')`. -/
theorem single_mul_sum_apply (i : ι) (g g' : R) (v : V) :
    ψs i g (ψ g' v) = ψs i g (ψs i g' v) := by
  rw [hsum g', LinearMap.sum_apply, map_sum, Finset.sum_eq_single i
    (fun i' _ h => orth_apply ψs horth (Ne.symm h) g g' v) (fun h => absurd (Finset.mem_univ i) h)]

omit [Fintype ι] in
include he in
/-- `ψᵢ(e)` is idempotent. -/
theorem single_idem (i : ι) (v : V) : ψs i e (ψs i e v) = ψs i e v := by
  rw [← Module.End.mul_apply, ← map_mul, he]

/-- The `i`-th component of an element of the corner of `ψ(e)`. -/
def orthComp (i : ι) (x : EndCornerPart ψ (ψ e) hcomm hone) :
    EndCornerPart (ψs i) (ψs i e) (hcomms i) (hones i) :=
  mk (ψs i e x.val) (single_idem ψs e he i x.val)

include hsum horth in
theorem orthComp_smul (i : ι) (g : R) (x : EndCornerPart ψ (ψ e) hcomm hone) :
    orthComp ψ ψs e he hcomm hone hcomms hones i (g • x) =
      g • orthComp ψ ψs e he hcomm hone hcomms hones i x := by
  refine ext ?_
  change ψs i e (ψ g x.val) = ψs i g (ψs i e x.val)
  rw [single_mul_sum_apply ψ ψs hsum horth, ← Module.End.mul_apply, hcomms i g,
    Module.End.mul_apply]

include hsum horth in
/-- A sum of elements of the corners of the `ψᵢ(e)` lies in the corner of `ψ(e)`. -/
theorem sum_mem (y : ∀ i, EndCornerPart (ψs i) (ψs i e) (hcomms i) (hones i)) :
    ψ e (∑ i, (y i).val) = ∑ i, (y i).val := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum e, LinearMap.sum_apply, Finset.sum_eq_single i
    (fun i' _ h => by rw [← (y i).prop]; exact orth_apply ψs horth h e e _)
    (fun h => absurd (Finset.mem_univ i) h)]
  exact (y i).prop

include horth in
/-- The `i`-th component of a sum. -/
theorem single_sum (y : ∀ i, EndCornerPart (ψs i) (ψs i e) (hcomms i) (hones i)) (i : ι) :
    ψs i e (∑ i', (y i').val) = (y i).val := by
  rw [map_sum, Finset.sum_eq_single i
    (fun i' _ h => by rw [← (y i').prop]; exact orth_apply ψs horth (Ne.symm h) e e _)
    (fun h => absurd (Finset.mem_univ i) h)]
  exact (y i).prop

/-- **The corner of a sum of orthogonal actions is the product of the corners**:
`ψ(e) V ≃ ∏ᵢ ψᵢ(e) V` as `R`-modules, `x ↦ (ψᵢ(e) x)ᵢ`. -/
def orthPiEquiv :
    EndCornerPart ψ (ψ e) hcomm hone ≃ₗ[R]
      ∀ i, EndCornerPart (ψs i) (ψs i e) (hcomms i) (hones i) where
  toFun x i := orthComp ψ ψs e he hcomm hone hcomms hones i x
  map_add' x y := funext fun i => ext (map_add (ψs i e) x.val y.val)
  map_smul' g x := funext fun i => orthComp_smul ψ ψs e hsum horth he hcomm hone hcomms hones i g x
  invFun y := mk (∑ i, (y i).val) (sum_mem ψ ψs e hsum horth hcomms hones y)
  left_inv x := ext (by
    change ∑ i, ψs i e x.val = x.val
    rw [← LinearMap.sum_apply, ← hsum e]
    exact x.prop)
  right_inv y := funext fun i => ext (single_sum ψs e horth hcomms hones y i)

theorem orthPiEquiv_apply_val (x : EndCornerPart ψ (ψ e) hcomm hone) (i : ι) :
    (orthPiEquiv ψ ψs e hsum horth he hcomm hone hcomms hones x i).val = ψs i e x.val :=
  rfl

theorem orthPiEquiv_symm_apply_val
    (y : ∀ i, EndCornerPart (ψs i) (ψs i e) (hcomms i) (hones i)) :
    ((orthPiEquiv ψ ψs e hsum horth he hcomm hone hcomms hones).symm y).val =
      ∑ i, (y i).val :=
  rfl

end EndCornerPart

end Categorification
