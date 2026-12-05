/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.EndCornerIndependent
import Categorification.Algebra.ExtensionClosed

/-!
# Extension-closed properties of a corner from pieces on which the action is diagonal

Let `ψ` act on `L`, and let `L` contain independent pieces `π(range u_x)` such that `ψ(g)` acts
on the piece `x` through the piece itself when `x` is good and by zero otherwise. If the image of
the idempotent `ψ(e)` lies in the sum of the pieces, a property of modules over a quotient of the
acting ring that is closed under extensions (`ExtensionClosed`), such as right orthogonality or
the vanishing of all Ext groups from a fixed module, holds for the corner of `ψ(e)` as soon as it
holds for the corners of the good pieces (`kerKilled_endCornerSub_piece_of_not_good`, `kerKilled_endCorner_of_iSupIndep`).

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the pieces are the
window-induced pieces of an inner Mackey layer and the good ones have the prefix loading of the
window.
-/

universe u

noncomputable section

namespace Categorification

open IsRightOrthogonal

variable {k : Type*} [CommRing k] {R Rb : Type u} [Ring R] [Ring Rb] {L : Type u}
  [AddCommGroup L] [Module k L] (ψ : R →ₙ+* Module.End k L)
  {M : Type*} [AddCommGroup M] [Module k M] (π : M →ₗ[k] L)
  {ι : Type*} {J : ι → Type*} [∀ x, AddCommGroup (J x)] [∀ x, Module k (J x)]
  (u : ∀ x, J x →ₗ[k] M) (good : ι → Prop) [DecidablePred good] (dact : ∀ x, R → J x → J x)
  (hact : ∀ x g v, ψ g (π (u x v)) = if good x then π (u x (dact x g v)) else 0)

include hact in
/-- The pieces are stable. -/
theorem piece_mem_of_ite (x : ι) :
    ∀ g, ∀ y ∈ (LinearMap.range (u x)).map π, ψ g y ∈ (LinearMap.range (u x)).map π := by
  rintro g _ ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [hact x g v]
  split_ifs
  · exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  · exact zero_mem _

variable (e : R) (he : e * e = e) (hcomm : ∀ g, ψ e * ψ g = ψ g * ψ e) (hone : ψ 1 * ψ e = ψ e)
  (ρ : R →+* Rb) (hρ : Function.Surjective ρ)
  (hV : ∀ a, ρ a = 0 → ∀ x : EndCornerPart ψ (ψ e) hcomm hone, a • x = 0)
  {Orth : ∀ (G : Type u) [AddCommGroup G] [Module Rb G], Prop}
  (hOrth : ExtensionClosed Rb Orth)

include hact in
/-- The idempotent kills a piece that is not good. -/
theorem idem_eq_zero_of_not_good (x : ι) (hx : ¬ good x) :
    ∀ y ∈ (LinearMap.range (u x)).map π, ψ e y = 0 := by
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact (hact x e v).trans (ite_eq_right_iff.2 fun h => (hx h).elim)

include hact in
/-- The corner of a piece that is not good is zero. -/
theorem endCornerSub_piece_eq_bot (x : ι) (hx : ¬ good x) :
    endCornerSub ψ (ψ e) hcomm hone ((LinearMap.range (u x)).map π)
      (piece_mem_of_ite ψ π u good dact hact x) = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  rw [mem_endCornerSub] at hy
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hy
  refine (Submodule.mem_bot R).2 (EndCornerPart.ext ?_)
  rw [← y.prop, ← hv, hact x e v, ite_eq_right_iff.2 fun h => (hx h).elim]
  rfl

include hact hOrth in
/-- A property closed under extensions holds for the corner of a piece that is not good. -/
theorem kerKilled_endCornerSub_piece_of_not_good
    (hB : ∀ x, ∀ g : R, ∀ y ∈ (LinearMap.range (u x)).map π,
      ψ g y ∈ (LinearMap.range (u x)).map π) (x : ι) (hx : ¬ good x) :
    letI := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone
      ((LinearMap.range (u x)).map π) (hB x)) (ker_smul_submodule _ hV)
    Orth (endCornerSub ψ (ψ e) hcomm hone
      ((LinearMap.range (u x)).map π) (hB x)) := by
  let _ := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone
    ((LinearMap.range (u x)).map π) (hB x)) (ker_smul_submodule _ hV)
  have : Subsingleton (endCornerSub ψ (ψ e) hcomm hone ((LinearMap.range (u x)).map π)
      (hB x)) := by
    rw [endCornerSub_piece_eq_bot ψ π u good dact hact e hcomm hone x hx]
    infer_instance
  exact hOrth.of_subsingleton

omit [Module k M] in
include hOrth in
/-- A property closed under extensions holds for the corner of a stable submodule killed by the
idempotent. -/
theorem kerKilled_endCornerSub_of_idem_eq_zero (B : Submodule k L)
    (hB : ∀ g : R, ∀ y ∈ B, ψ g y ∈ B) (hkill : ∀ y ∈ B, ψ e y = 0) :
    letI := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone B hB)
      (ker_smul_submodule _ hV)
    Orth (endCornerSub ψ (ψ e) hcomm hone B hB) := by
  let _ := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone B hB)
    (ker_smul_submodule _ hV)
  have : Subsingleton (endCornerSub ψ (ψ e) hcomm hone B hB) := by
    refine ⟨fun y z => Subtype.ext ?_⟩
    have h0 : ∀ w : endCornerSub ψ (ψ e) hcomm hone B hB,
        (w : EndCornerPart ψ (ψ e) hcomm hone) = 0 := fun w =>
      EndCornerPart.ext ((w : EndCornerPart ψ (ψ e) hcomm hone).prop.symm.trans (hkill _ w.2))
    rw [h0 y, h0 z]
  exact hOrth.of_subsingleton

end Categorification

namespace Categorification

open IsRightOrthogonal

variable {k : Type*} [CommRing k] {R Rb : Type u} [Ring R] [Ring Rb] {L : Type u}
  [AddCommGroup L] [Module k L] (ψ : R →ₙ+* Module.End k L) (e : R) (he : e * e = e)
  (hcomm : ∀ g, ψ e * ψ g = ψ g * ψ e) (hone : ψ 1 * ψ e = ψ e)
  (ρ : R →+* Rb) (hρ : Function.Surjective ρ)
  (hV : ∀ a, ρ a = 0 → ∀ x : EndCornerPart ψ (ψ e) hcomm hone, a • x = 0)
  {Orth : ∀ (G : Type u) [AddCommGroup G] [Module Rb G], Prop}
  (hOrth : ExtensionClosed Rb Orth)
  {ι : Type*} [Finite ι] (P : ι → Submodule k L) (hB : ∀ x, ∀ g : R, ∀ y ∈ P x, ψ g y ∈ P x)

include he hOrth in
/-- **An extension-closed property holds for the corner when it holds for the corners of the
pieces of an independent decomposition.** It suffices that the pieces are independent, stable and contain the image
of the idempotent. -/
theorem kerKilled_endCorner_of_iSupIndep (hind : iSupIndep P) (hεB : ∀ v, ψ e v ∈ ⨆ x, P x)
    (hall : ∀ x,
      letI := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone (P x) (hB x))
        (ker_smul_submodule _ hV)
      Orth (endCornerSub ψ (ψ e) hcomm hone (P x) (hB x))) :
    letI := moduleOfKerKilled ρ hρ (EndCornerPart ψ (ψ e) hcomm hone) hV
    Orth (EndCornerPart ψ (ψ e) hcomm hone) :=
  hOrth.kerKilled_of_iSupIndep hV (iSupIndep_endCornerSub ψ (ψ e) hcomm hone P hB hind)
    (iSup_endCornerSub_eq_top ψ (ψ e) hcomm hone P hB (by rw [← map_mul, he])
      (fun x => hB x e) hεB) hall

end Categorification
