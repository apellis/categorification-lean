/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.EndCornerPart

/-!
# The corner of the image of a map along which the action is intertwined

Let `ψ` act on `L` and let `u : J → L` be `k`-linear with `ψ(g) u = u ∘ a(g)` for maps
`a(g) : J → J`. The corner of the idempotent `ψ(e)` on the image of `u` is the image of
`v ↦ ψ(e) u(v)` (`endCornerImageMap`, `endCornerImageMap_surjective`), which intertwines `a(g)`
with the action of `g` (`endCornerImageMap_act`).

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, `u` is a window
induction into an inner Mackey layer, and this presents the window corner of its image as an
image of the window induction.
-/

universe u

noncomputable section

namespace Categorification

variable {k : Type*} [CommRing k] {R : Type u} [Ring R] {L : Type u} [AddCommGroup L]
  [Module k L] (ψ : R →ₙ+* Module.End k L) (e : R) (hcomm : ∀ g, ψ e * ψ g = ψ g * ψ e)
  (hone : ψ 1 * ψ e = ψ e) {J : Type*} [AddCommGroup J] [Module k J] (u : J →ₗ[k] L)
  (hF : ∀ g : R, ∀ y ∈ LinearMap.range u, ψ g y ∈ LinearMap.range u)

theorem endCornerImage_fixed (he : e * e = e) (v : J) : ψ e (ψ e (u v)) = ψ e (u v) := by
  rw [← Module.End.mul_apply, ← map_mul, he]

/-- **The corner of the image of `u`**, `v ↦ ψ(e) u(v)`. -/
def endCornerImageMap (he : e * e = e) :
    J →+ endCornerSub ψ (ψ e) hcomm hone (LinearMap.range u) hF where
  toFun v := ⟨EndCornerPart.mk (ψ e (u v)) (endCornerImage_fixed ψ e u he v),
    hF e (u v) (LinearMap.mem_range_self u v)⟩
  map_zero' := Subtype.ext (EndCornerPart.ext (by
    change ψ e (u 0) = 0
    rw [map_zero, map_zero]))
  map_add' v w := Subtype.ext (EndCornerPart.ext (by
    change ψ e (u (v + w)) = ψ e (u v) + ψ e (u w)
    rw [map_add, map_add]))

theorem endCornerImageMap_val (he : e * e = e) (v : J) :
    ((endCornerImageMap ψ e hcomm hone u hF he v :
      EndCornerPart ψ (ψ e) hcomm hone)).val = ψ e (u v) := rfl

theorem endCornerImageMap_surjective (he : e * e = e) :
    Function.Surjective (endCornerImageMap ψ e hcomm hone u hF he) := by
  rintro ⟨y, hy⟩
  obtain ⟨v, hv⟩ := hy
  refine ⟨v, Subtype.ext (EndCornerPart.ext ?_)⟩
  change ψ e (u v) = y.val
  rw [hv]
  exact y.prop

theorem endCornerImageMap_eq_zero_iff (he : e * e = e) (v : J) :
    endCornerImageMap ψ e hcomm hone u hF he v = 0 ↔ ψ e (u v) = 0 :=
  ⟨fun h => congrArg (fun x : endCornerSub ψ (ψ e) hcomm hone (LinearMap.range u) hF =>
      (x : EndCornerPart ψ (ψ e) hcomm hone).val) h,
    fun h => Subtype.ext (EndCornerPart.ext h)⟩

/-- **The corner map intertwines the action on `J` with that of `R`.** -/
theorem endCornerImageMap_act (he : e * e = e) (a : R → J → J)
    (hu : ∀ g v, ψ g (u v) = u (a g v)) (g : R) (v : J) :
    endCornerImageMap ψ e hcomm hone u hF he (a g v) =
      g • endCornerImageMap ψ e hcomm hone u hF he v := by
  refine Subtype.ext (EndCornerPart.ext ?_)
  change ψ e (u (a g v)) = ψ g (ψ e (u v))
  rw [← hu, ← Module.End.mul_apply, hcomm, Module.End.mul_apply]

end Categorification
