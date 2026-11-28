/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.GradedHomDecomposition
import Categorification.TensorProductCategorification.StandardlyStratified
import Categorification.WeightedKLR.RedStrands.SimpleTopGrading

/-!
# Indecomposable graded projectives are ungraded projective covers

Let `A` be a finite-dimensional `ℤ`-graded algebra over a field `k`, and let `P_b = rep b` be an
indecomposable object of `A-pmod` with graded simple top `π : P_b → S_b`. Forgetting the grading,
`ker π` is the unique maximal submodule of `P_b`: every ungraded simple module is the underlying
module of a graded simple one (`Stendhal.exists_indecClass_of_simple`), and every `A`-linear map
from `P_b` to a graded simple module is the sum of its homogeneous components
(`Graded.eq_sum_homComponent`), each of which kills `ker π` (`GProj.IsIndec.ker_le_ker`).
Hence `P_b` stays indecomposable without the grading, and `π` is a projective cover of the simple
module `S_b`.

This is the comparison of graded and ungraded indecomposable projectives used in
Khovanov–Lauda I (arXiv:0803.4121v2, §2.5) to pass between `K₀` of graded and of ungraded
projective modules, as needed for the cyclotomic algebras at `q = 1` (Kang–Kashiwara,
arXiv:1102.4677v4; Webster, arXiv:1309.3796v3, §3.4).

## Main results

* `IndecClass.ker_topMap_le_ker`: an `A`-linear map from `P_b` to a simple module kills `ker π`.
* `IndecClass.le_ker_topMap`: `ker π` is the unique maximal submodule of `P_b`.
* `IndecClass.eq_zero_or_eq_one_of_isIdempotentElem`: `P_b` is indecomposable as an
  ungraded module.
* `IndecClass.isProjectiveCover_topMap`: `π : P_b → S_b` is a projective cover in `A-Mod`.
-/

universe u v

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Categorification.Graded Categorification.Graded.GProj

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] [HasGdim 𝒜] [Module.Finite k A]

namespace IndecClass

omit [GradedAlgebra 𝒜] [HasGdim 𝒜] in
/-- The underlying vector space of an object of `A-pmod` is finite-dimensional. -/
theorem finiteDimensional_carrier (P : GProj 𝒜) : FiniteDimensional k P.carrier :=
  Module.Finite.trans A P.carrier

omit [HasGdim 𝒜] in
/-- A graded simple module over a finite-dimensional graded algebra is finite-dimensional. -/
theorem finiteDimensional_top (b : GProj.IndecClass 𝒜) : FiniteDimensional k b.top :=
  (GProj.IndecClass.isGradedSimple_top b).finiteDimensional (⊥ : Submodule k A)
    (fun a ha m => by rw [(Submodule.mem_bot k).mp ha, zero_smul])

/-- **An `A`-linear map from `P_b` to a graded simple top kills `ker π`**, with no
degree condition on the map: each homogeneous component does (`GProj.IsIndec.ker_le_ker`). -/
theorem ker_topMap_le_ker_of_top (b b' : GProj.IndecClass 𝒜) (φ : b.rep.carrier →ₗ[A] b'.top) :
    LinearMap.ker b.topMap ≤ LinearMap.ker φ := by
  classical
  have := finiteDimensional_carrier (k := k) b.rep
  have := finiteDimensional_top (k := k) b'
  set S := (finite_setOf_ne_bot (ℳ := b.rep.grading)).toFinset
  set T := (finite_setOf_ne_bot (ℳ := b'.top.grading)).toFinset
  have hS : ∀ j ∉ S, b.rep.grading j = ⊥ := fun j hj => by
    by_contra h
    exact hj ((Set.Finite.mem_toFinset _).2 h)
  have hT : ∀ e ∉ T, b'.top.grading e = ⊥ := fun e hj => by
    by_contra h
    exact hj ((Set.Finite.mem_toFinset _).2 h)
  intro x hx
  rw [LinearMap.mem_ker, eq_sum_homComponent 𝒜 hS hT φ, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases h0 : homComponent 𝒜 b.rep.grading b'.top.grading d φ = 0
  · rw [h0, LinearMap.zero_apply]
  · exact b.isIndec_rep.ker_le_ker ((GProj.IndecClass.isGradedSimple_top b').shift d)
      (GProj.IndecClass.preservesGrading_topMap b) (GProj.IndecClass.topMap_ne_zero b)
      (preservesGrading_degZero 𝒜 φ) h0 hx

/-- **An `A`-linear map from `P_b` to a simple module kills `ker π`.** -/
theorem ker_topMap_le_ker (b : GProj.IndecClass 𝒜) {T : Type*} [AddCommGroup T] [Module A T]
    [IsSimpleModule A T] (φ : b.rep.carrier →ₗ[A] T) :
    LinearMap.ker b.topMap ≤ LinearMap.ker φ := by
  obtain ⟨b', ⟨e⟩⟩ := Stendhal.exists_indecClass_of_simple 𝒜 T
  intro x hx
  have h := ker_topMap_le_ker_of_top b b' (e.toLinearMap ∘ₗ φ) hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff] at h
  exact h

omit [HasGdim 𝒜] in
/-- `ker π` is a maximal submodule of `P_b`. -/
theorem isCoatom_ker_topMap (b : GProj.IndecClass 𝒜) : IsCoatom (LinearMap.ker b.topMap) := by
  have := finiteDimensional_top (k := k) b
  have := (GProj.IndecClass.isGradedSimple_top b).isSimpleModule
  have hs : Function.Surjective b.topMap :=
    surjective_of_isGradedSimple (GProj.IndecClass.isGradedSimple_top b)
      (GProj.IndecClass.preservesGrading_topMap b) (GProj.IndecClass.topMap_ne_zero b)
  rw [← isSimpleModule_iff_isCoatom]
  exact IsSimpleModule.congr (b.topMap.quotKerEquivOfSurjective hs)

/-- **`ker π` is the unique maximal submodule of `P_b`**: every proper submodule lies in it. -/
theorem le_ker_topMap (b : GProj.IndecClass 𝒜) {N : Submodule A b.rep.carrier} (hN : N ≠ ⊤) :
    N ≤ LinearMap.ker b.topMap := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have : IsNoetherian A b.rep.carrier := isNoetherian_of_isNoetherianRing_of_finite A _
  obtain ⟨L, hL, hNL⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN
  have := isSimpleModule_iff_isCoatom.2 hL
  have hle : LinearMap.ker b.topMap ≤ L := by
    have h := ker_topMap_le_ker b L.mkQ
    rwa [Submodule.ker_mkQ] at h
  have heq : LinearMap.ker b.topMap = L :=
    (((isCoatom_ker_topMap b).le_iff.1 hle).resolve_left hL.1).symm
  exact heq ▸ hNL

/-- `ker π` is superfluous in `P_b`. -/
theorem eq_top_of_sup_ker_topMap (b : GProj.IndecClass 𝒜) {N : Submodule A b.rep.carrier}
    (hN : N ⊔ LinearMap.ker b.topMap = ⊤) : N = ⊤ := by
  by_contra h
  rw [sup_eq_right.2 (le_ker_topMap b h)] at hN
  exact (isCoatom_ker_topMap b).1 hN

/-- **`P_b` is indecomposable as an ungraded module**: its only idempotent `A`-linear
endomorphisms are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem (b : GProj.IndecClass 𝒜)
    {e : Module.End A b.rep.carrier} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_contra h
  simp only [not_or] at h
  have hr : LinearMap.range e ≠ ⊤ := fun ht => h.2 <| by
    ext x
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 ht x
    rw [Module.End.one_apply, ← Module.End.mul_apply, he.eq]
  have hr' : LinearMap.range (1 - e) ≠ ⊤ := fun ht => h.1 <| by
    ext x
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 ht x
    rw [LinearMap.zero_apply, ← Module.End.mul_apply, mul_sub, mul_one, he.eq, sub_self,
      LinearMap.zero_apply]
  have hsup : LinearMap.range e ⊔ LinearMap.range (1 - e) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : x = e x + (1 - e) x := by
      rw [LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel]
    rw [this]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self e x)
      (LinearMap.mem_range_self (1 - e) x)
  have htop : LinearMap.ker b.topMap = ⊤ := by
    rw [eq_top_iff, ← hsup]
    exact sup_le (le_ker_topMap b hr) (le_ker_topMap b hr')
  exact GProj.IndecClass.topMap_ne_zero b (LinearMap.ker_eq_top.1 htop)

/-- **The graded top `π : P_b → S_b` is a projective cover** of the simple module `S_b` in the
category of ungraded `A`-modules. -/
theorem isProjectiveCover_topMap (b : GProj.IndecClass 𝒜) :
    IsProjectiveCover (ModuleCat.ofHom (R := A) (X := b.rep.carrier) (Y := b.top.carrier)
      b.topMap) := by
  have hs : Function.Surjective b.topMap := by
    have := finiteDimensional_top (k := k) b
    exact surjective_of_isGradedSimple (GProj.IndecClass.isGradedSimple_top b)
      (GProj.IndecClass.preservesGrading_topMap b) (GProj.IndecClass.topMap_ne_zero b)
  refine ⟨inferInstance, (ModuleCat.epi_iff_surjective _).2 hs, fun {Y} f hf => ?_⟩
  rw [ModuleCat.epi_iff_surjective] at hf ⊢
  have hN : LinearMap.range f.hom ⊔ LinearMap.ker b.topMap = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := hf (b.topMap x)
    refine Submodule.mem_sup.2 ⟨f.hom y, LinearMap.mem_range_self _ y, x - f.hom y, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hy.symm
    · rw [add_sub_cancel]
  exact LinearMap.range_eq_top.1 (eq_top_of_sup_ker_topMap b hN)

end IndecClass

end Categorification.TensorProductCategorification
