/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.UpResolution
import Categorification.Algebra.Graded.HomForm
import Categorification.Algebra.Graded.ProjectiveCover

/-!
# The class of `RHom(M, N)` in `ℤ((q))` from a resolution in `C↑`

Let `A` be a finite-dimensional graded algebra over a field `k`. B. Webster, *Knot invariants
and higher representation theory*, arXiv:1309.3796v3, Definition 4.8 and Theorem 5.28, works
with complexes in `C↑`, whose classes are well defined in the completion
`K₀ ⊗_{ℤ[q,q⁻¹]} ℤ((q))`: in each graded degree such a complex is finite. Webster's grading
convention is `[V(i)] = q^i [V]` with `V(i)_n = V_{i+n}` (§1, "Notation"), so a graded vector
space concentrated in degree `d` has class `q^{-d}`.

For a resolution `⋯ → P_1 → P_0 → M` in `C↑` (`GFin.UpResolution M c`, `P_n` vanishing in
degrees `< n - c`) and a finite-dimensional graded module `N`, the complex `HOM(P_•, N)` has
`HOM(P_n, N)` vanishing in degrees `> t + c - n` (`t` the top degree of `N`), so its class

  `[HOM(P_•, N)] = Σ_n (-1)^n \overline{gdim HOM(P_n, N)} ∈ ℤ((q))`

(with `\overline{q^d} = q^{-d}`) is a convergent sum: only the terms `n ≤ m + c + t` contribute
to the coefficient of `q^m` (`GFin.UpResolution.homSeries`). This is the graded Euler
characteristic of `RHom(M, N)` in Webster's completed Grothendieck group; for a finite resolution
it is the bar conjugate of the finite alternating sum.

## Main definitions and results

* `coeff_gdimPoly_eq_zero`, `homGrade_eq_bot_of_lt`, `homGrade_eq_bot_of_gt` : vanishing of
  graded `HOM` spaces outside the degrees allowed by the supports.
* `GFin.UpResolution.homTerm R N n = (-1)^n \overline{gdim HOM(P_n, N)}`.
* `GFin.UpResolution.homSeries R N` : the sum of the `homTerm`s, a Laurent series.
* `GFin.UpResolution.coeff_homSeries_sub_sum_eq_zero` : the truncation estimate: the coefficients
  of `homSeries R N - Σ_{j<n} homTerm R N j` vanish below `n - c - t`.
* `GFin.UpResolution.syz_vanish` : the syzygies `Ω_n` vanish in degrees `< n - c`;
  `GFin.UpResolution.termProj` : `P_n` as a graded projective module.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum Function Module

universe u

section Vanishing

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [AddCommGroup N] [Module A N]
  [Module k N] [IsScalarTower k A N] {ℳ : ℤ → Submodule k M} {𝒩 : ℤ → Submodule k N}

omit [Module A M] in
/-- The coefficient of `q^d` in `gdimPoly ℳ` vanishes when `ℳ d = 0`. -/
theorem coeff_gdimPoly_eq_zero {d : ℤ} (h : ℳ d = ⊥) : (gdimPoly ℳ).coeff d = 0 := by
  unfold gdimPoly
  split_ifs with hf
  · simp [Finsupp.ofSupportFinite_coe]
    rw [h, finrank_bot]
  · rfl

/-- `HOM(M, N)_d = 0` when `M` vanishes above `U`, `N` vanishes below `m` and `d < m - U`. -/
theorem homGrade_eq_bot_of_lt [Decomposition ℳ] {U m d : ℤ} (hM : ∀ e, U < e → ℳ e = ⊥)
    (hN : ∀ j, j < m → 𝒩 j = ⊥) (hd : d < m - U) : homGrade A ℳ 𝒩 d = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  refine linearMap_ext_of_homogeneous (ℳ := ℳ) fun j x hx => ?_
  rw [LinearMap.zero_apply]
  by_cases hj : U < j
  · rw [hM j hj, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  · have h := hf hx
    rwa [hN (j + d) (by omega), Submodule.mem_bot] at h

/-- `HOM(M, N)_d = 0` when `M` vanishes below `a`, `N` vanishes above `t` and `t - a < d`. -/
theorem homGrade_eq_bot_of_gt [Decomposition ℳ] {a t d : ℤ} (hM : ∀ e, e < a → ℳ e = ⊥)
    (hN : ∀ j, t < j → 𝒩 j = ⊥) (hd : t - a < d) : homGrade A ℳ 𝒩 d = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  refine linearMap_ext_of_homogeneous (ℳ := ℳ) fun j x hx => ?_
  rw [LinearMap.zero_apply]
  by_cases hj : j < a
  · rw [hM j hj, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  · have h := hf hx
    rwa [hN (j + d) (by omega), Submodule.mem_bot] at h

end Vanishing

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

namespace GFin.UpResolution

variable {L : GFin 𝒜} {c : ℤ}

/-- The `n`-th term `(-1)^n \overline{gdim HOM(P_n, N)}` of the class of `HOM(P_•, N)` in
Webster's convention (a vector space in degree `d` has class `q^{-d}`). -/
def homTerm (R : UpResolution L c) (N : GFin 𝒜) (n : ℕ) : LaurentSeries ℤ :=
  (-1 : ℤ) ^ n • toLaurentSeries
    (LaurentPolynomial.invert (gdimPoly (homGrade A (R.term n).grading N.grading)))

theorem coeff_homTerm (R : UpResolution L c) (N : GFin 𝒜) (n : ℕ) (m : ℤ) :
    (R.homTerm N n).coeff m =
      (-1 : ℤ) ^ n * (gdimPoly (homGrade A (R.term n).grading N.grading)).coeff (-m) := by
  rw [homTerm, HahnSeries.coeff_smul, coeff_toLaurentSeries, LaurentPolynomial.invert_apply,
    smul_eq_mul]

/-- The coefficient of `q^m` in the `n`-th term vanishes for `m < n - c - t`, where `N`
vanishes above `t`. -/
theorem coeff_homTerm_eq_zero (R : UpResolution L c) (N : GFin 𝒜) {t : ℤ}
    (ht : ∀ j, t < j → N.grading j = ⊥) (n : ℕ) {m : ℤ} (hm : m < n - c - t) :
    (R.homTerm N n).coeff m = 0 := by
  rw [coeff_homTerm, coeff_gdimPoly_eq_zero, mul_zero]
  exact homGrade_eq_bot_of_gt (a := n - c) (t := t) (fun e he => R.vanish n e he) ht (by omega)

theorem exists_top (N : GFin 𝒜) : ∃ t : ℤ, ∀ j, t < j → N.grading j = ⊥ := by
  obtain ⟨_, U, h⟩ := exists_bounds (ℳ := N.grading)
  exact ⟨U, fun j hj => h j (Or.inr hj)⟩

/-- The terms of the class of `HOM(P_•, N)` form a summable family. -/
def homFamily (R : UpResolution L c) (N : GFin 𝒜) : HahnSeries.SummableFamily ℤ ℤ ℕ where
  toFun := R.homTerm N
  isPWO_iUnion_support' := by
    obtain ⟨t, ht⟩ := exists_top N
    refine (BddBelow.isWF ⟨-c - t, ?_⟩).isPWO
    intro m hm
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hm
    by_contra hlt
    exact hn (R.coeff_homTerm_eq_zero N ht n (by rw [not_le] at hlt; omega))
  finite_co_support' m := by
    obtain ⟨t, ht⟩ := exists_top N
    refine (Set.finite_Iic (m + c + t).toNat).subset fun n hn => ?_
    by_contra hlt
    simp only [Set.mem_Iic, not_le] at hlt
    exact hn (R.coeff_homTerm_eq_zero N ht n (by omega))

/-- **The class of `RHom(M, N)` in `ℤ((q))`** computed from a resolution `P_•` of `M` in `C↑`:
`Σ_n (-1)^n \overline{gdim HOM(P_n, N)}` (Webster, arXiv:1309.3796v3, Definition 4.8 and
Theorem 5.28; a vector space in degree `d` has class `q^{-d}`). -/
def homSeries (R : UpResolution L c) (N : GFin 𝒜) : LaurentSeries ℤ :=
  (R.homFamily N).hsum

theorem coeff_homSeries (R : UpResolution L c) (N : GFin 𝒜) (m : ℤ) :
    (R.homSeries N).coeff m = ∑ᶠ n, (R.homTerm N n).coeff m :=
  rfl

/-- **Truncation**: the coefficients of `homSeries R N - Σ_{j<n} homTerm R N j` vanish below
`n - c - t`, where `N` vanishes above `t`. -/
theorem coeff_homSeries_sub_sum_eq_zero (R : UpResolution L c) (N : GFin 𝒜) {t : ℤ}
    (ht : ∀ j, t < j → N.grading j = ⊥) (n : ℕ) {m : ℤ} (hm : m < n - c - t) :
    (R.homSeries N - ∑ j ∈ Finset.range n, R.homTerm N j).coeff m = 0 := by
  rw [HahnSeries.coeff_sub, coeff_homSeries, HahnSeries.coeff_sum,
    finsum_eq_sum_of_support_subset (s := Finset.range n), sub_self]
  intro j hj
  rw [Function.mem_support] at hj
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hjn
  exact hj (R.coeff_homTerm_eq_zero N ht j (by omega))

/-- The syzygy `Ω_n`, a quotient of `P_n`, vanishes in degrees `< n - c`. -/
theorem syz_vanish (R : UpResolution L c) (n : ℕ) (j : ℤ) (hj : j < n - c) :
    (R.syz n).grading j = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨⟨x, hx⟩, hxy⟩ := surjective_restrict (g := (R.ses n).g.restrictScalars k)
    (R.ses n).preservesGrading_g (R.ses n).surjective j ⟨y, hy⟩
  rw [R.vanish n j hj, Submodule.mem_bot] at hx
  have h := congrArg Subtype.val hxy
  subst hx
  rw [Submodule.mem_bot]
  exact h.symm.trans (map_zero (R.ses n).g)

/-- The projective term `P_n` as a graded projective module. -/
def termProj [Module.Finite k A] (R : UpResolution L c) (n : ℕ) : GProj 𝒜 :=
  letI := R.projective n
  (R.term n).toGProj

theorem termProj_toGFin [Module.Finite k A] (R : UpResolution L c) (n : ℕ) :
    (R.termProj n).toGFin = R.term n :=
  rfl

end GFin.UpResolution

end Categorification.Graded
