/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.ClassicalHighestWeight
import LieLean.Algebra.QuantumGroup.ChangeOfRings.HighestWeightClassical

/-!
# The contravariant form of `V₁(λ)` on lowering words

For a dominant weight `λ`, the classical module `V₁(λ) = ℚ ⊗_{q = 1} V_𝒜(λ)` (`hwClassical`)
carries the specialization at `q = 1` of the contravariant form of Lusztig, *Introduction to
quantum groups*, 19.1.2 (`LieLean.QuantumGroup.classicalForm`). This file records the facts
about it used to identify `V₁(λ)` with the Grothendieck group of a cyclotomic categorification:

* `hwClassicalF_eq_classicalF`, `hwClassicalE_eq_classicalE`: the divided powers on `V₁(λ)` are
  those of the classical limit;
* `hwWordVec_cons`: the vectors `F_w u_λ` of words are built by the lowering operators;
* `eq_zero_of_forall_classicalForm_wordVec`: a vector orthogonal to every `F_w u_λ` is zero (the
  form is nondegenerate on each weight space, and weight spaces of different weights are
  orthogonal).
-/

noncomputable section

namespace Categorification.Stendhal.ClassicalTensor

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open scoped TensorProduct

local notation "𝕍" => (RatFunc.X : RatFunc ℚ)
local notation "LP" => LaurentPolynomial ℤ
local instance : NeZero 𝕍 := ⟨RatFunc.X_ne_zero⟩

attribute [local instance] evalOneAlgebra

variable {I Y : Type*} [Finite I] [DecidableEq I] [AddCommGroup Y]
    {D : LusztigCartanDatum I} {R : D.RootDatum Y}

/-- `q ↦ 1` sends `q` to `1`. -/
theorem algebraMap_T_one : algebraMap LP ℚ (LaurentPolynomial.T 1) = 1 := by
  change evalOne _ = 1
  simp [evalOne]

/-- `Fᵢ^{(N)}` on `V₁(λ)` is the divided power of the classical limit. -/
theorem hwClassicalF_eq_classicalF (Λ : Dom R) (i : I) (N : ℕ) :
    hwClassicalF Λ i N = classicalF Λ ℚ i N := rfl

/-- `Eᵢ^{(N)}` on `V₁(λ)` is the divided power of the classical limit. -/
theorem hwClassicalE_eq_classicalE (hR : R.IsXRegular) (Λ : Dom R) (i : I) (N : ℕ) :
    hwClassicalE hR Λ i N = classicalE hR Λ ℚ i N := rfl

/-- `u_λ` of `V₁(λ)` is the highest weight vector of the classical limit. -/
theorem hwClassicalHwv_eq_classicalHwv (Λ : Dom R) :
    hwClassicalHwv Λ = classicalHwv Λ ℚ := rfl

/-- `F_{j w} u_λ = Fⱼ F_w u_λ`. -/
theorem hwWordVec_cons (Λ : Dom R) (j : I) (w : List I) :
    hwWordVec Λ (j :: w) = hwIntegralF Λ j 1 (hwWordVec Λ w) := by
  refine Subtype.ext ?_
  change frobVec Λ 1 (FreeAlgebra.wordBasis LP I (j :: w)) =
    qDivPow (𝕍 ^ D.d j) 1 (F R 𝕍 j) • frobVec Λ 1 (FreeAlgebra.wordBasis LP I w)
  rw [← FreeAlgebra.ι_mul_wordBasis, frobVec_ι_mul, frobOrder_one]

/-- `F_∅ u_λ = u_λ`. -/
theorem hwWordVec_nil (Λ : Dom R) :
    hwWordVec Λ [] = ⟨IrreducibleModule.hwv R 𝕍 Λ.1, hwv_mem_hwIntegral Λ⟩ :=
  Subtype.ext (by
    change frobVec Λ 1 (FreeAlgebra.wordBasis LP I []) = _
    rw [FreeAlgebra.wordBasis_nil, frobVec_one])

/-- The weight spaces `W_ν` span `V₁(λ)`. -/
theorem iSup_classicalWt (hR : R.IsXRegular) (Λ : Dom R) :
    ⨆ ν, classicalWt hR Λ ℚ ν = ⊤ := by
  rw [eq_top_iff, ← ((hwIntegralBasis hR Λ).baseChange ℚ).span_eq, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  exact Submodule.mem_iSup_of_mem (hwbWt Λ b) (Submodule.subset_span ⟨b, rfl, rfl⟩)

/-- **A vector of `V₁(λ)` orthogonal to every `F_w u_λ` is zero.** -/
theorem eq_zero_of_forall_classicalForm_wordVec (hR : R.IsXRegular) (Λ : Dom R)
    {x : ClassicalLimit D ℚ Λ}
    (h : ∀ w : List I, classicalForm hR Λ ℚ ((1 : ℚ) ⊗ₜ hwWordVec Λ w) x = 0) : x = 0 := by
  have hx : x ∈ ⨆ ν, classicalWt hR Λ ℚ ν := by rw [iSup_classicalWt]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
  have h0 : ∀ ν, f ν = 0 := fun ν =>
    eq_zero_of_classicalPairing_eq_zero hR Λ algebraMap_T_one ν (hf ν) (funext fun w => by
      change classicalForm hR Λ ℚ _ (f ν) = 0
      have hw := h w.1
      rw [Finsupp.sum, map_sum] at hw
      rw [← hw, Finset.sum_eq_single ν]
      · intro ν' _ hν'
        exact classicalForm_eq_zero_of_mem_classicalWt hR Λ (Ne.symm hν')
          (wordVec_mem_classicalWt hR Λ w) (hf ν')
      · intro hν
        rw [Finsupp.notMem_support_iff.1 hν, map_zero])
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun ν _ => h0 ν

end Categorification.Stendhal.ClassicalTensor
