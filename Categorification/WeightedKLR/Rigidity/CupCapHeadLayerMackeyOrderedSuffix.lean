/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeyIndIdempotent
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeySpectator

/-!
# The loading projector at a fixed Mackey suffix

For the trace of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the red-ordered
projector selects the full loadings in partial standardization. Once the suffix of
a Mackey term is fixed, this becomes the sum of the first-block loading idempotents
whose concatenations with that suffix lie in the chosen set.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open scoped TensorProduct
open TypeA

variable {I k : Type*} [DecidableEq I] [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' a b : Multiset I}

theorem castAlg_symm_eSum {A B : Multiset I} (e : A = B) (D : Finset (Seq B)) :
    (castAlg Q e).symm (eSum Q D) = eSum Q (D.image (seqCast e.symm)) := by
  subst e
  exact castAlg_eSum (Q := Q) rfl D

/-- First-block loadings which, followed by the given suffix, lie in the full loading set. -/
def loadingsAtSuffix (h : a + b = ν + ν') (T : Finset (Seq (a + b))) (t : Seq ν') :
    Finset (Seq ν) :=
  Finset.univ.filter fun i => seqCast h.symm (i.append t) ∈ T

theorem concatLoadIdem_mul_atSuffix (h : a + b = ν + ν') (T : Finset (Seq (a + b))) (t : Seq ν') :
    concatLoadIdem Q h T * ((1 : KLRAlgebra k Q ν) ⊗ₜ e t : TensorKLR Q ν ν') =
      (eSum Q (loadingsAtSuffix h T t) ⊗ₜ e t : TensorKLR Q ν ν') := by
  classical
  rw [concatLoadIdem, Fintype.sum_prod_type, eSum, TensorProduct.sum_tmul, loadingsAtSuffix,
    Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_eq_single t]
  · by_cases hi : seqCast h.symm (i.append t) ∈ T <;>
      simp [hi, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self]
  · intro j _ hj
    by_cases hi : seqCast h.symm (i.append j) ∈ T <;>
      simp [hi, Algebra.TensorProduct.tmul_mul_tmul, e_mul_e, hj]
  · simp

/-- Window loadings which, preceded by the fixed prefix, lie in the first-block loading set. -/
def loadingsAtPrefix (h : a + b = ν + ν') (T : Finset (Seq (a + b))) (s : Seq ν) :
    Finset (Seq ν') :=
  Finset.univ.filter fun j => seqCast h.symm (s.append j) ∈ T

theorem concatLoadIdem_mul_atPrefix (h : a + b = ν + ν') (T : Finset (Seq (a + b))) (s : Seq ν) :
    concatLoadIdem Q h T * (e s ⊗ₜ (1 : KLRAlgebra k Q ν') : TensorKLR Q ν ν') =
      (e s ⊗ₜ eSum Q (loadingsAtPrefix h T s) : TensorKLR Q ν ν') := by
  classical
  rw [concatLoadIdem, Fintype.sum_prod_type, eSum, TensorProduct.tmul_sum, loadingsAtPrefix,
    Finset.sum_filter, Finset.sum_mul, Finset.sum_eq_single s]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : seqCast h.symm (s.append j) ∈ T <;>
      simp [hj, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self]
  · intro i _ hi
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : seqCast h.symm (i.append j) ∈ T <;>
      simp [hj, Algebra.TensorProduct.tmul_mul_tmul, e_mul_e, hi]
  · simp

variable (q : MackeyQuad ν ν' a b) (N : Type*) [AddCommGroup N] [Module k N]
  [Module (TensorKLR Q a b) N]

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

variable (t : Seq (q.γ + q.δ))

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := Q) q N t)
set_option hygiene false in
local notation "inc" => mackeySpectatorFixedInclusion (Q := Q) q N t

/-- The fixed-suffix inclusion intertwines the first-block action. -/
theorem mackeySpectatorFixedInclusion_smul (c : KLRAlgebra k Q (q.α + q.β))
    (v : Ind Q q.α q.β F) :
    inc (c • v) = (castAlg Q q.h₁ c ⊗ₜ (1 : KLRAlgebra k Q ν') : TensorKLR Q ν ν') • inc v := by
  have h1 : mackeySpectatorAct (Q := Q) q N 1 = LinearMap.id :=
    LinearMap.ext fun z => one_smul _ z
  have he := mackeySpectatorEquiv_smul q N c 1
    (BalancedTensor.mapRight (MackeySpectatorFixedCoef (Q := Q) q N t).subtype v)
  simpa only [h1, BalancedTensor.mapRight_id, LinearMap.id_apply, map_one, mackeySpectatorFixedInclusion,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul, LinearEquiv.coe_coe] using he

/-- The full loading projector acts on the suffix-fixed term by the explicit sum in its
ordinary first induction. -/
theorem concatLoadIdem_smul_mackeySpectatorFixedInclusion (h : a + b = ν + ν')
    (T : Finset (Seq (a + b))) (v : Ind Q q.α q.β F) :
    concatLoadIdem Q h T • inc v = inc
      (eSum Q ((loadingsAtSuffix h T (seqCast q.h₂ t)).image (seqCast q.h₁.symm)) • v) := by
  rw [← castAlg_symm_eSum (Q := Q) q.h₁]
  let e' := e (seqCast q.h₂ t) (Q := Q)
  have hf : ((1 : KLRAlgebra k Q ν) ⊗ₜ e' : TensorKLR Q ν ν') • inc v = inc v := by
    simpa only [castAlg_e, e'] using
      (mem_range_mackeySpectatorFixedInclusion (Q := Q) q N t (inc v)).1 ⟨v, rfl⟩
  rw [mackeySpectatorFixedInclusion_smul, AlgEquiv.apply_symm_apply]
  conv_lhs => rw [← hf, smul_smul, concatLoadIdem_mul_atSuffix]
  conv_rhs => rw [← hf, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- At fixed prefix and prefix shuffle, the first-block loading projector becomes
the sum of the compatible loading idempotents of the induced window module. -/
theorem concatLoadIdem_smul_mackeyWindowFixed (h : a + b = ν + ν') (T : Finset (Seq (a + b)))
    (hsym : KLRSymm Q) (s : Seq (q.α + q.β)) (u : Shuffle (Seq.card_add' q.α q.β))
    (v : Ind Q q.γ q.δ (MackeyWindowFixedCoef (Q := Q) q N s u)) :
    let m := BalancedTensor.mapRight (k := k) (M := IndBimod Q q.γ q.δ)
      (B := KLRAlgebra k Q (q.γ + q.δ)) (MackeyWindowFixedCoef (Q := Q) q N s u).subtype
    let g := mackeyWindowShuffleMap (Q := Q) q N u
    concatLoadIdem Q h T • g (m v) = g (m
      ((castAlg Q q.h₂).symm (eSum Q (loadingsAtPrefix h T (seqCast q.h₁ s))) • v)) := by
  intro m g
  have hs := (mackeyWindowShuffleMap_fixed_iff q N hsym s u (m v)).2 ⟨v, rfl⟩
  rw [castAlg_e] at hs
  rw [map_smul]
  change _ = mackeyWindowShuffleMap (Q := Q) q N u (_ • m v)
  rw [mackeyWindowShuffleMap_smul, AlgEquiv.apply_symm_apply]
  change _ = _ • g (m v)
  change _ • g (m v) = g (m v) at hs
  conv_lhs => rw [← hs, smul_smul, concatLoadIdem_mul_atPrefix]
  conv_rhs => rw [← hs, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The same loading identity after the actual Mackey layer map. -/
theorem indMackeyLayerAct_eSum_mackeyWindowFixed (h : a + b = ν + ν') (T : Finset (Seq (a + b)))
    (hsym : KLRSymm Q) {c : ℕ} (hc : q.β.card = c) (s : Seq (q.α + q.β))
    (u : Shuffle (Seq.card_add' q.α q.β)) (v : Ind Q q.γ q.δ (MackeyWindowFixedCoef (Q := Q) q N s u)) :
    let m := BalancedTensor.mapRight (k := k) (M := IndBimod Q q.γ q.δ)
      (B := KLRAlgebra k Q (q.γ + q.δ)) (MackeyWindowFixedCoef (Q := Q) q N s u).subtype
    let g := mackeyWindowShuffleMap (Q := Q) q N u
    let i := indMackeyLeftMap (Q := Q) h N q hc
    indMackeyLayerAct N (eSum Q T) (eSum_preserves T) c (i (g (m v))) =
      i (g (m (eSum Q ((loadingsAtPrefix h T (seqCast q.h₁ s)).image (seqCast q.h₂.symm)) • v))) := by
  intro m g i
  have he := indMackeyLayerAct_eSum_indMackeyLeftMap (Q := Q) h N T q hc (g (m v))
  have hw := concatLoadIdem_smul_mackeyWindowFixed (Q := Q) q N h T hsym s u v
  change concatLoadIdem Q h T • g (m v) = g (m (_ • v)) at hw
  rw [castAlg_symm_eSum (Q := Q) q.h₂] at hw
  exact he.trans (congrArg i hw)

end Categorification.KLR.KLRAlgebra
