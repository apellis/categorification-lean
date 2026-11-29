/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.KrullSchmidtUnique

/-!
# Finitely many indecomposable graded projectives up to shift

Let `A` be a graded algebra over a field `k` with a graded dimension (`HasGdim 𝒜`, e.g. `A`
finite-dimensional). Every graded simple top `S_b` of an indecomposable graded projective `P_b`
receives a nonzero degree-preserving map from a shift of the regular module (`a ↦ a s` for a
homogeneous `s ≠ 0`), so `P_b` occurs in the Krull–Schmidt decomposition of a shift of `A`
(`K0.homRank_top_shift`). Hence `b` lies in the support of the coordinates of `[A]` in the basis
`K0.indecBasis`, and there are only finitely many classes `b` (`IndecClass.finite`). This is the
familiar finiteness of the set `B(ν)` of Khovanov–Lauda I (arXiv:0803.4121v2), §2.5.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum Module

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] [HasGdim 𝒜]

namespace GProj.IndecClass

omit [GradedAlgebra 𝒜] [HasGdim 𝒜] in
/-- A graded simple top `S_b` contains a nonzero homogeneous element. -/
theorem exists_homogeneous_top_ne_zero (b : IndecClass 𝒜) :
    ∃ (d : ℤ) (s : b.top), s ∈ b.top.grading d ∧ s ≠ 0 := by
  classical
  have := (isGradedSimple_top b).nontrivial
  obtain ⟨m, hm⟩ := exists_ne (0 : b.top)
  by_contra h
  push Not at h
  apply hm
  rw [← sum_support_decompose b.top.grading m]
  exact Finset.sum_eq_zero fun j _ => h j _ (decompose b.top.grading m j).2

/-- `P_b` occurs in the Krull–Schmidt decomposition of the regular module `A`: some coordinate
of `[A]` at `b` is nonzero. -/
theorem repr_regular_ne_zero (b : IndecClass 𝒜) :
    (K0.indecBasis 𝒜).repr (K0.of (GProj.regular 𝒜)) b ≠ 0 := by
  obtain ⟨d, s, hs, hs0⟩ := exists_homogeneous_top_ne_zero b
  have hpres : PreservesGrading (GProj.regular 𝒜).grading (b.top.shift (-d)).grading
      (LinearMap.toSpanSingleton A b.top s) := by
    intro e x hx
    have hx' : (show A from x) ∈ 𝒜 e := hx
    show (show A from x) • s ∈ b.top.grading (e - -d)
    rw [sub_neg_eq_add]
    exact SetLike.GradedSMul.smul_mem hx' hs
  have hne : K0.homRank (b.top.shift (-d)) (K0.of (GProj.regular 𝒜)) ≠ 0 := by
    refine (K0.homRank_of_ne_zero_iff _).2 ⟨_, hpres, fun h0 => hs0 ?_⟩
    have := LinearMap.congr_fun h0 1
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at this
  rw [K0.homRank_top_shift] at hne
  intro h0
  apply hne
  rw [K0.mult, h0]
  simp

/-- **There are finitely many indecomposable graded projectives up to isomorphism and shift.** -/
theorem finite : Finite (IndecClass 𝒜) := by
  classical
  let s := ((K0.indecBasis 𝒜).repr (K0.of (GProj.regular 𝒜))).support
  exact Finite.of_injective (β := s) (fun b => ⟨b, Finsupp.mem_support_iff.2
    (repr_regular_ne_zero b)⟩) fun b b' h => congrArg Subtype.val h

end GProj.IndecClass

end Categorification.Graded
