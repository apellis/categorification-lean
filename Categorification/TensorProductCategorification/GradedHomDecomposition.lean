/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.ProjectiveCover

/-!
# Homogeneous components of linear maps between graded modules

Let `A` be a `ℤ`-graded algebra and `M`, `N` graded `A`-modules. Every `A`-linear map
`f : M → N` (not necessarily degree-preserving) has homogeneous components
`f_d : M_j → N_{j-d}`, `x ↦ (f x)_{j - d}` (`shiftComponent`), which are again `A`-linear, and when
`M` and `N` are concentrated in finitely many degrees, `f = ∑_d f_d` over a finite set of degrees
(`eq_sum_shiftComponent`). This is the decomposition `Hom_A(M, N) = ⊕_d HOM(M, N)_d` of
Khovanov–Lauda I (arXiv:0803.4121v2, §2.5) for finite-dimensional graded modules, used to compare
ungraded and graded projective modules over a finite-dimensional graded algebra (the cyclotomic
algebras of Kang–Kashiwara, arXiv:1102.4677v4, and Webster, arXiv:1309.3796v3, §3.4).

`Graded.homComponent` (`Algebra/Graded/Duality.lean`) is the component raising degrees by `d`,
bundled as a `k`-linear map on `Hom`; `shiftComponent d` is defined as the degree-zero part of
`f : M → N{d}`, the form taken by `GProj.IsIndec.ker_le_ker`.

## Main definitions and results

* `shiftComponent 𝒜 ℳ 𝒩 d f`: the component of `f` lowering degrees by `d`;
  `shiftComponent_apply_of_mem`, `shiftComponent_mem`.
* `eq_sum_decompose_of_bot`: an element is the sum of its components over a set of degrees
  outside which the grading vanishes.
* `eq_sum_shiftComponent`: `f = ∑_d f_d` for modules concentrated in finitely many degrees.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
  [GradedAlgebra 𝒜]
  {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
  (ℳ : ℤ → Submodule k M) [Decomposition ℳ] (𝒩 : ℤ → Submodule k N) [Decomposition 𝒩]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul 𝒜 𝒩]

/-- The **homogeneous component** of degree `-d` of an `A`-linear map: `x ∈ M_j ↦ (f x)_{j-d}`,
the degree-preserving part of `f` viewed as a map `M → N{d}`. -/
def shiftComponent (d : ℤ) (f : M →ₗ[A] N) : M →ₗ[A] N :=
  degZero 𝒜 ℳ (shift 𝒩 d) f

variable {ℳ 𝒩}

/-- `shiftComponent d f x = (f x)_{j - d}` for `x ∈ M_j`. -/
theorem shiftComponent_apply_of_mem (d : ℤ) (f : M →ₗ[A] N) {x : M} {j : ℤ} (hx : x ∈ ℳ j) :
    shiftComponent 𝒜 ℳ 𝒩 d f x = decompose 𝒩 (f x) (j - d) := by
  rw [shiftComponent, degZero_apply_of_mem 𝒜 f hx]
  have h := decompose_shift 𝒩 d (f x) (j - d)
  rw [sub_add_cancel] at h
  exact h

/-- `shiftComponent d f` maps `M_j` into `N_{j - d}`. -/
theorem shiftComponent_mem (d : ℤ) (f : M →ₗ[A] N) {x : M} {j : ℤ} (hx : x ∈ ℳ j) :
    shiftComponent 𝒜 ℳ 𝒩 d f x ∈ 𝒩 (j - d) := by
  rw [shiftComponent_apply_of_mem 𝒜 d f hx]
  exact (decompose 𝒩 (f x) (j - d)).2

omit [IsScalarTower k A N] in
/-- An element is the sum of its homogeneous components over any set of degrees outside which
the grading vanishes. -/
theorem eq_sum_decompose_of_bot {T : Finset ℤ} (hT : ∀ e ∉ T, 𝒩 e = ⊥) (y : N) :
    y = ∑ e ∈ T, (decompose 𝒩 y e : N) := by
  classical
  conv_lhs => rw [← sum_support_decompose 𝒩 y]
  refine Finset.sum_subset (fun e he => ?_) (fun e _ he => ?_)
  · by_contra h
    rw [DFinsupp.mem_support_iff] at he
    apply he
    have hm : (decompose 𝒩 y e : N) ∈ (⊥ : Submodule k N) := hT e h ▸ (decompose 𝒩 y e).2
    exact Subtype.ext ((Submodule.mem_bot k).1 hm)
  · rw [DFinsupp.notMem_support_iff] at he
    rw [he, ZeroMemClass.coe_zero]

/-- **An `A`-linear map is the sum of its homogeneous components** when `M` and `N` are
concentrated in the finite sets of degrees `S` and `T`. -/
theorem eq_sum_shiftComponent {S T : Finset ℤ} (hS : ∀ j ∉ S, ℳ j = ⊥)
    (hT : ∀ e ∉ T, 𝒩 e = ⊥) (f : M →ₗ[A] N) :
    f = ∑ d ∈ (S ×ˢ T).image (fun p => p.1 - p.2), shiftComponent 𝒜 ℳ 𝒩 d f := by
  classical
  refine linearMap_ext_of_homogeneous (ℳ := ℳ) fun j x hx => ?_
  rw [LinearMap.sum_apply]
  by_cases hj : j ∈ S
  · simp_rw [shiftComponent_apply_of_mem 𝒜 _ f hx]
    conv_lhs => rw [eq_sum_decompose_of_bot hT (f x)]
    set D := (S ×ˢ T).image (fun p => p.1 - p.2)
    have hinj : Set.InjOn (fun d => j - d) D := fun a _ b _ h => by
      simpa using h
    rw [← Finset.sum_image (f := fun e => (decompose 𝒩 (f x) e : N)) hinj]
    refine Finset.sum_subset (fun e he => ?_) (fun e _ he => ?_)
    · refine Finset.mem_image.2 ⟨j - e, Finset.mem_image.2 ⟨(j, e), ?_, rfl⟩, by ring⟩
      exact Finset.mem_product.2 ⟨hj, he⟩
    · have hm : (decompose 𝒩 (f x) e : N) ∈ (⊥ : Submodule k N) :=
        hT e he ▸ (decompose 𝒩 (f x) e).2
      exact (Submodule.mem_bot k).1 hm
  · rw [hS j hj, Submodule.mem_bot] at hx
    subst hx
    simp

end Categorification.Graded
