/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.OrthogonalIdempotentRangeSum

/-!
# Summed equivalences of orthogonal idempotent images are natural blockwise

Used for Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the
naturality of (T) in the module).

Let `T i : P i M ≃ P' i M'` and `T₂ i : P₂ i N ≃ P₂' i N'` be two families of equivalences of
images of idempotents, and `F : M → N`, `F' : M' → N'` linear maps with `F ∘ P i = P₂ i ∘ F`.
If `T₂ i (F y) = F' (T i y)` for all `i` and `y ∈ P i M`, then the summed maps satisfy
`orthSumMap (F x) = F' (orthSumMap x)` (`orthSumMap_natural`), and so do the summed
equivalences `orthRangeSumEquiv` (`orthRangeSumEquiv_natural`).

## Main results

* `Categorification.orthSumMap_natural`, `Categorification.orthRangeSumEquiv_natural`.
-/

namespace Categorification

open LinearMap

variable {R M M' N N' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  {ι : Type*} [DecidableEq ι] {s : Finset ι}

omit [DecidableEq ι] in
/-- **Blockwise naturality gives naturality** of `orthSumMap`. -/
theorem orthSumMap_natural {P : ι → M →ₗ[R] M} {P' : ι → M' →ₗ[R] M'}
    {P₂ : ι → N →ₗ[R] N} {P₂' : ι → N' →ₗ[R] N'}
    (T : ∀ i, range (P i) ≃ₗ[R] range (P' i)) (T₂ : ∀ i, range (P₂ i) ≃ₗ[R] range (P₂' i))
    (F : M →ₗ[R] N) (F' : M' →ₗ[R] N') (hF : ∀ i ∈ s, ∀ x, F (P i x) = P₂ i (F x))
    (hT : ∀ i ∈ s, ∀ (y : range (P i)) (hy : F y ∈ range (P₂ i)),
      (T₂ i ⟨F y, hy⟩ : N') = F' (T i y))
    (x : M) :
    orthSumMap s P₂ P₂' T₂ (F x) = F' (orthSumMap s P P' T x) := by
  rw [orthSumMap_apply, orthSumMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hy : F (P i x) ∈ range (P₂ i) := ⟨F x, (hF i hi x).symm⟩
  have e : (⟨P₂ i (F x), mem_range_self _ _⟩ : range (P₂ i)) = ⟨F (P i x), hy⟩ :=
    Subtype.ext (hF i hi x).symm
  rw [e]
  exact hT i hi ⟨P i x, mem_range_self _ _⟩ hy

/-- **Blockwise naturality gives naturality** of `orthRangeSumEquiv`. -/
theorem orthRangeSumEquiv_natural {P : ι → M →ₗ[R] M} {P' : ι → M' →ₗ[R] M'}
    {P₂ : ι → N →ₗ[R] N} {P₂' : ι → N' →ₗ[R] N'}
    (hP : OrthIdem s P) (hP' : OrthIdem s P') (hP₂ : OrthIdem s P₂) (hP₂' : OrthIdem s P₂')
    (T : ∀ i, range (P i) ≃ₗ[R] range (P' i)) (T₂ : ∀ i, range (P₂ i) ≃ₗ[R] range (P₂' i))
    (F : M →ₗ[R] N) (F' : M' →ₗ[R] N') (hF : ∀ i ∈ s, ∀ x, F (P i x) = P₂ i (F x))
    (hT : ∀ i ∈ s, ∀ (y : range (P i)) (hy : F y ∈ range (P₂ i)),
      (T₂ i ⟨F y, hy⟩ : N') = F' (T i y))
    (x : range (∑ i ∈ s, P i)) (hx : F x ∈ range (∑ i ∈ s, P₂ i)) :
    (orthRangeSumEquiv hP₂ hP₂' T₂ ⟨F x, hx⟩ : N') = F' (orthRangeSumEquiv hP hP' T x) :=
  orthSumMap_natural T T₂ F F' hF hT x

end Categorification
