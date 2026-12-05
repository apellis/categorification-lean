/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.EndCornerPart
import Mathlib.Order.SupIndep

/-!
# Independent decompositions of a corner

Used for Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half: the corner of a
head-strand layer under the window idempotent splits over Mackey data and suffix loadings.

Let `B i` be an independent family of `k`-submodules of `V`, each preserved by every `ψ(g)` and
by the idempotent `ε`, whose sum contains `ε V`. Then the corner pieces `B i ∩ ε V` are independent
`R`-submodules of the corner `ε V` (`iSupIndep_endCornerSub`) and span it
(`iSup_endCornerSub_eq_top`).
-/

universe u

namespace Categorification

variable {k : Type*} [CommRing k] {R : Type u} [Ring R] {V : Type u} [AddCommGroup V]
  [Module k V] (ψ : R →ₙ+* Module.End k V) (ε : Module.End k V)
  (hcomm : ∀ g, ε * ψ g = ψ g * ε) (hone : ψ 1 * ε = ε)
  {ι : Type*} (B : ι → Submodule k V) (hB : ∀ i, ∀ g : R, ∀ v ∈ B i, ψ g v ∈ B i)

/-- A supremum of `ψ`-stable submodules is `ψ`-stable. -/
theorem iSup_psi_stable {κ : Sort*} {C : κ → Submodule k V}
    (hC : ∀ j, ∀ g : R, ∀ v ∈ C j, ψ g v ∈ C j) :
    ∀ g : R, ∀ v ∈ ⨆ j, C j, ψ g v ∈ ⨆ j, C j := fun g _ hv =>
  (iSup_le fun j w hw => (le_iSup C j) (hC j g w hw) :
    (⨆ j, C j) ≤ (⨆ j, C j).comap (ψ g)) hv

include hB in
/-- **The corner pieces of an independent family are independent.** -/
theorem iSupIndep_endCornerSub (hind : iSupIndep B) :
    iSupIndep fun i => endCornerSub ψ ε hcomm hone (B i) (hB i) := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hC : ∀ j, ∀ g : R, ∀ v ∈ ⨆ (_ : j ≠ i), B j, ψ g v ∈ ⨆ (_ : j ≠ i), B j :=
    fun j => iSup_psi_stable ψ (C := fun _ : j ≠ i => B j) fun _ => hB j
  have hle : (⨆ (j : ι) (_ : j ≠ i), endCornerSub ψ ε hcomm hone (B j) (hB j)) ≤
      endCornerSub ψ ε hcomm hone (⨆ (j : ι) (_ : j ≠ i), B j) (iSup_psi_stable ψ hC) :=
    iSup₂_le fun j hj => endCornerSub_mono ψ ε hcomm hone (le_iSup₂_of_le j hj le_rfl)
  have h0 : x.val ∈ B i := (mem_endCornerSub ψ ε hcomm hone).1 hx
  have h1 : x.val ∈ ⨆ (j : ι) (_ : j ≠ i), B j := (mem_endCornerSub ψ ε hcomm hone).1 (hle hx')
  exact EndCornerPart.ext (Submodule.disjoint_def.1 (hind i) _ h0 h1)

include hB in
/-- **The corner pieces of a family stable under the idempotent and containing its image span
the corner.** -/
theorem iSup_endCornerSub_eq_top (hidem : ε * ε = ε) (hε : ∀ i, ∀ v ∈ B i, ε v ∈ B i)
    (hεB : ∀ v, ε v ∈ ⨆ i, B i) :
    ⨆ i, endCornerSub ψ ε hcomm hone (B i) (hB i) = ⊤ := by
  have hεε : ∀ v, ε (ε v) = ε v := fun v => by rw [← Module.End.mul_apply, hidem]
  refine eq_top_iff.2 fun x _ => ?_
  have hv : x.val ∈ ⨆ i, B i := x.prop ▸ hεB x.val
  have key : ∀ v ∈ ⨆ i, B i, (EndCornerPart.mk (ε v) (hεε v) : EndCornerPart ψ ε hcomm hone) ∈
      ⨆ i, endCornerSub ψ ε hcomm hone (B i) (hB i) := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem i v hv => exact Submodule.mem_iSup_of_mem i (hε i v hv)
    | zero =>
      have : (EndCornerPart.mk (ε 0) (hεε 0) : EndCornerPart ψ ε hcomm hone) = 0 :=
        EndCornerPart.ext (map_zero ε)
      rw [this]; exact Submodule.zero_mem _
    | add v w _ _ hv hw =>
      have : (EndCornerPart.mk (ε (v + w)) (hεε (v + w)) : EndCornerPart ψ ε hcomm hone) =
          EndCornerPart.mk (ε v) (hεε v) + EndCornerPart.mk (ε w) (hεε w) :=
        EndCornerPart.ext (map_add ε v w)
      rw [this]; exact Submodule.add_mem _ hv hw
  have hx : x = EndCornerPart.mk (ε x.val) (hεε x.val) := EndCornerPart.ext x.prop.symm
  rw [hx]; exact key _ hv

end Categorification
