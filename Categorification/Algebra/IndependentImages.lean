/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.SupIndep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Direct sum decompositions: refinement, idempotents and images

Three ways to produce independent families of submodules (`iSupIndep`) spanning a module:

* **refinement**: if `B i` are independent and each `B i` is the independent sum of `C i j`, the
  family `C i j`, indexed by pairs, is independent (`iSupIndep_sigma_of_le`);
* **idempotents**: the ranges of a complete family of orthogonal idempotent endomorphisms
  (`iSupIndep_range_of_orthogonal`, `iSup_range_of_sum_eq_id`);
* **images**: if `f : X → Y` is surjective with the same kernel as an endomorphism `P` of `X`
  preserving each `A i`, then the images `f (A i)` of an independent spanning family are
  independent and span `Y` (`iSupIndep_map_of_ker_eq`, `iSup_map_eq_top`).

These assemble the Mackey decompositions of the head-strand layers in the trace half of
B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof of
Lemma 7.19: the layer of an induced module is the sum over Mackey data and fixed suffix loadings
(refinement and idempotents), and the passage to partial standardization has the kernel of the
ordered-loading projector (images).
-/

namespace Categorification

open Submodule

variable {R : Type*} [Ring R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y]

/-- **Refining an independent family by independent families inside each member.** -/
theorem iSupIndep_sigma_of_le {ι : Type*} {κ : ι → Type*} {B : ι → Submodule R X}
    {C : (i : ι) → κ i → Submodule R X} (hB : iSupIndep B) (hC : ∀ i, iSupIndep (C i))
    (hle : ∀ i j, C i j ≤ B i) : iSupIndep (fun p : Σ i, κ i => C p.1 p.2) := by
  classical
  rintro ⟨i, j⟩
  have hsup : (⨆ (p : Σ i, κ i) (_ : p ≠ ⟨i, j⟩), C p.1 p.2) ≤
      (⨆ (j' : κ i) (_ : j' ≠ j), C i j') ⊔ ⨆ (i' : ι) (_ : i' ≠ i), B i' := by
    refine iSup₂_le fun ⟨i', j'⟩ hp => ?_
    by_cases hi : i' = i
    · subst hi
      exact le_sup_of_le_left (le_iSup₂_of_le j' (fun h => hp (by rw [h])) le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i' hi (hle i' j'))
  refine (Disjoint.mono_right hsup ?_)
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
  have hyB : y ∈ B i := (iSup₂_le fun j' _ => hle i j') hy
  have hz0 : z = 0 := by
    have hzB : z ∈ B i := by
      have h := sub_mem (hle i j hx) hyB
      rwa [add_sub_cancel_left] at h
    exact Submodule.disjoint_def.1 (hB i) z hzB hz
  subst hz0
  rw [add_zero] at hx ⊢
  exact Submodule.disjoint_def.1 (hC i j) y hx hy

/-- The refined family spans what the coarse family spans. -/
theorem iSup_sigma_eq {ι : Type*} {κ : ι → Type*} {B : ι → Submodule R X}
    {C : (i : ι) → κ i → Submodule R X} (hC : ∀ i, ⨆ j, C i j = B i) :
    (⨆ p : Σ i, κ i, C p.1 p.2) = ⨆ i, B i := by
  rw [iSup_sigma]
  exact iSup_congr hC

section Idempotents

variable {T : Type*} [Fintype T] (p : T → X →ₗ[R] X)

omit [Fintype T] in
/-- The ranges of orthogonal idempotents are independent. -/
theorem iSupIndep_range_of_orthogonal (hidem : ∀ t x, p t (p t x) = p t x)
    (horth : ∀ t t', t ≠ t' → ∀ x, p t (p t' x) = 0) :
    iSupIndep fun t => LinearMap.range (p t) := by
  intro t
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ hy
  have hzero : (⨆ (t' : T) (_ : t' ≠ t), LinearMap.range (p t')) ≤ LinearMap.ker (p t) := by
    refine iSup₂_le fun t' ht => ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, horth t t' (Ne.symm ht)]
  have h : p t (p t x) = 0 := hzero hy
  rwa [hidem] at h

/-- Idempotents summing to the identity have ranges spanning the module. -/
theorem iSup_range_of_sum_eq_id (hsum : ∀ x, ∑ t, p t x = x) :
    ⨆ t, LinearMap.range (p t) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← hsum x]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.mem_iSup_of_mem t (LinearMap.mem_range_self _ _)

end Idempotents

section Images

variable (f : X →ₗ[R] Y) (P : X →ₗ[R] X) (hker : ∀ x, f x = 0 ↔ P x = 0)
  {ι : Type*} {A : ι → Submodule R X} (hP : ∀ i, ∀ x ∈ A i, P x ∈ A i)

include hker hP in
/-- **Images through a map with the kernel of a projector preserving the pieces are
independent.** -/
theorem iSupIndep_map_of_ker_eq (hind : iSupIndep A) :
    iSupIndep fun i => (A i).map f := by
  intro i
  rw [Submodule.disjoint_def]
  intro y hy hy'
  obtain ⟨a, ha, rfl⟩ := hy
  have hmap : (⨆ (j : ι) (_ : j ≠ i), (A j).map f) = (⨆ (j : ι) (_ : j ≠ i), A j).map f := by
    simp only [Submodule.map_iSup]
  rw [hmap] at hy'
  obtain ⟨b, hb, hfb⟩ := hy'
  have hle : (⨆ (j : ι) (_ : j ≠ i), A j) ≤ (⨆ (j : ι) (_ : j ≠ i), A j).comap P :=
    iSup₂_le fun j hj y hy => (le_iSup₂ (f := fun j (_ : j ≠ i) => A j) j hj) (hP j y hy)
  have hPb : P b ∈ ⨆ (j : ι) (_ : j ≠ i), A j := hle hb
  have hPab : P a = P b := by
    rw [← sub_eq_zero, ← map_sub, ← hker, map_sub, hfb, sub_self]
  have h0 : P a = 0 := Submodule.disjoint_def.1 (hind i) _ (hP i a ha) (hPab ▸ hPb)
  exact (hker a).2 h0

/-- The images of a spanning family under a surjection span. -/
theorem iSup_map_eq_top (hf : Function.Surjective f) (htop : ⨆ i, A i = ⊤) :
    ⨆ i, (A i).map f = ⊤ := by
  rw [← Submodule.map_iSup, htop, Submodule.map_top, LinearMap.range_eq_top.2 hf]

/-- Independence is preserved by pulling back along a linear equivalence. -/
theorem iSupIndep_comap_symm (e : X ≃ₗ[R] Y) {ι : Type*} {A : ι → Submodule R X}
    (hind : iSupIndep A) : iSupIndep fun i => (A i).comap e.symm.toLinearMap := by
  refine (congrArg iSupIndep (funext fun i => ?_)).mp
    (hind.map_orderIso (Submodule.orderIsoMapComap e))
  exact Submodule.orderIsoMapComap_apply' e (A i)

/-- Pulling back along a linear equivalence commutes with suprema. -/
theorem iSup_comap_symm (e : X ≃ₗ[R] Y) {ι : Type*} (A : ι → Submodule R X) :
    ⨆ i, (A i).comap e.symm.toLinearMap = (⨆ i, A i).comap e.symm.toLinearMap := by
  exact (iSup_congr fun i => (Submodule.orderIsoMapComap_apply' e (A i)).symm).trans
    (((Submodule.orderIsoMapComap e).map_iSup A).symm.trans
      (Submodule.orderIsoMapComap_apply' e _))

end Images

end Categorification
