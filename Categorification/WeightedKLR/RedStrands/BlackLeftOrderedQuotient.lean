/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackLeftOrderedShuffle
import Categorification.WeightedKLR.RedStrands.LastRedShuffleModule
import Categorification.WeightedKLR.RedStrands.ParabolicStandardExact

/-!
# Inducing the ordered coefficient quotient

For a black first block, the ordered projector of Webster v3, §7.3, Lemma 7.19
is detected on every shuffle coordinate by a single projector on the coefficient.
Consequently induction of its kernel quotient has exactly the ordered-image kernel.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I k : Type} [DecidableEq I] [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  {ν ν' : Multiset (I ⊕ Fin ℓ)}

set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "D" => TensorKLR S ν ν'

variable (hsym : KLRSymm S) (N : Type*) [AddCommGroup N] [Module k N]
  [Module D N] [IsScalarTower k D N]

include hsym in
open Classical in
/-- On the identity shuffle the full ordered projector acts by the second factor. -/
theorem redOrdered_smul_indShuffleUnit (hν : ∀ x ∈ ν, x.isLeft) (n : N) :
    eSum S (Finset.univ.filter (IsRedOrdered (μ := ν + ν'))) •
      indShuffleUnit (Q := S) (ν := ν) (ν' := ν') N n =
    indShuffleUnit (Q := S) (ν := ν) (ν' := ν') N
      ((((1 : KLRAlgebra k S ν) ⊗ₜ eSum S (Finset.univ.filter (IsRedOrdered (μ := ν')))) : D) • n) := by
  apply (indDecomp hsym N).injective
  funext u
  rw [indDecomp_redOrdered_smul hsym N hν, indShuffleUnit, indDecomp_tmul_oneConcat,
    indShuffleUnit, indDecomp_tmul_oneConcat]
  by_cases hu : u = shufOne
  · subst u
    simp
  · simp [Pi.single_eq_of_ne hu]

include hsym in
open Classical in
/-- Induction of the quotient by the second-factor projector's kernel has
the very same kernel as the full ordered-loading projector. -/
theorem indMapRight_mkQ_eq_zero_iff_redOrdered (hν : ∀ x ∈ ν, x.isLeft)
    (K : Submodule D N)
    (hK : ∀ n : N, n ∈ K ↔
      ((((1 : KLRAlgebra k S ν) ⊗ₜ eSum S (Finset.univ.filter (IsRedOrdered (μ := ν')))) : D) • n = 0))
    (y : Ind S ν ν' N) :
    (BalancedTensor.mapRight (k := k) (B := KLRAlgebra k S (ν + ν')) (M := IndBimod S ν ν') K.mkQ) y = 0 ↔
      eSum S (Finset.univ.filter (IsRedOrdered (μ := ν + ν'))) • y = 0 := by
  rw [← (indDecomp hsym (N ⧸ K)).map_eq_zero_iff, ← (indDecomp hsym N).map_eq_zero_iff]
  simp only [funext_iff, Pi.zero_apply, indDecomp_mapRight_apply, indDecomp_redOrdered_smul hsym N hν]
  exact forall_congr' fun u => (Submodule.Quotient.mk_eq_zero K).trans (hK (indDecomp hsym N y u))

end Categorification.Stendhal
