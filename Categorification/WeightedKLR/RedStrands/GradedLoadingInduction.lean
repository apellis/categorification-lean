/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.GradedTensorFactorInduction
import Categorification.WeightedKLR.RedStrands.ParabolicStandardTensorProj
import Categorification.WeightedKLR.RedStrands.Projectives
import Categorification.Algebra.Graded.InductionAlongIdempotent

/-!
# Black induction of the graded loading projectives

Graded induction along a black strand at the right takes the projective `T^λ e(s)` to
`T^λ e(s i)`, and the cyclotomic projective `R^{λ_ℓ} e(u)` to `R^{λ_ℓ} e(u i)`, with no grading
shift. This is the graded form of `Fᵢ (T^λ e(s)) ≅ T^λ e(s i)` in B. Webster, *Knot
invariants and higher representation theory*, arXiv:1309.3796v3, §4.6, used for the terms of
the resolutions in the proof of Proposition 7.6.

## Main definitions

* `blackIndSequenceProjIso` : `Fᵢ (T^λ e(s)) ≅ T^λ e(s i)`, for `T^λ`.
* `oldIndSequenceProjIso` : the same for `T^{λ'}`, `λ' = (λ_1, …, λ_{ℓ})`.
* `cycSequenceProj u` : the graded projective `R^{λ_ℓ} e(u)`.
* `cycIndSequenceProjIso` : `Fᵢ (R^{λ_ℓ} e(u)) ≅ R^{λ_ℓ} e(u i)`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (i : I)

local notation "Si" j => (Singleton.singleton j : Multiset I)
local notation "old" => Λ ∘ Fin.castSucc
local notation "aΛ" => fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j
local notation "Cyc" => CycKLR k Q (aΛ)
local notation "Rgr" => tensorProductGrade (restrictRedGrading Q Λ G)
local notation "Cgr" => CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ))

/-! ### `T^λ` -/

section Tensor

variable (ν : Multiset I) [Module.Finite k (TensorProductAlgebra k Q Λ ν)]
  [Module.Finite k (TensorProductAlgebra k Q Λ ({i} + ν))]

/-- **`Fᵢ (T^λ e(s)) ≅ T^λ e(s i)`**, graded, with no shift. -/
def blackIndSequenceProjIso (s : Seq (stendhalWeight (ℓ + 1) ν)) (hs : IsRedOrdered s) :
    (blackIndGFin Λ G i ν (sequenceProj G s hs).toGFin).Iso
      (sequenceProj G (appendBlackLoading i ν s) (appendBlackLoading_ordered i ν s hs)).toGFin :=
  GFin.indAlongOfIdempotentIsoOfEq (𝒜 := tensorProductGrade G ν)
    (ℬ := tensorProductGrade G ({i} + ν))
    (φ := NonUnitalRingHomClass.toNonUnitalRingHom (appendBlack Q Λ i ν))
    (hk := fun c t => map_smul (appendBlack Q Λ i ν) c t)
    (hφ := fun hx => appendBlack_mem_grade Q Λ i ν G hx) (isIdempotentElem_mk_e s hs)
    (mk_e_mem_tensorProductGrade G ν s hs) (appendBlack_mk_e Q Λ i ν s hs)
    (isIdempotentElem_mk_e _ _) (mk_e_mem_tensorProductGrade G _ _ _)

end Tensor

/-! ### `T^{λ'}` -/

section Old

variable (θ : Multiset I) [Module.Finite k (TensorProductAlgebra k Q (Λ ∘ Fin.castSucc) θ)]
  [Module.Finite k (TensorProductAlgebra k Q (Λ ∘ Fin.castSucc) ({i} + θ))]

/-- **`Fᵢ (T^{λ'} e(t)) ≅ T^{λ'} e(t i)`**, graded, with no shift. -/
def oldIndSequenceProjIso (t : Seq (stendhalWeight ℓ θ)) (ht : IsRedOrdered t) :
    (oldIndGFin Λ G i θ (sequenceProj (restrictRedGrading Q Λ G) t ht).toGFin).Iso
      (sequenceProj (restrictRedGrading Q Λ G) (appendBlackLoading i θ t)
        (appendBlackLoading_ordered i θ t ht)).toGFin := by
  unfold oldIndGFin sequenceProj
  apply GFin.indAlongOfIdempotentIsoOfEq
  case hφ => exact fun hx => appendBlack_mem_grade Q _ i θ _ hx
  case h => exact appendBlack_mk_e Q (old) i θ t ht

end Old

/-! ### `R^{λ_ℓ}` -/

section Cyclotomic

variable (β : Multiset I)

theorem cyc_e_mem_grade (u : Seq β) :
    CycKLR.mk k Q (aΛ) β (e u) ∈
      CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) β 0 :=
  Graded.mem_map_of_mem _ _ ((restrictBlackGrading Q Λ G).e_mem_grade u)

variable [Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j) β)]

/-- The graded projective `R^{λ_ℓ}_β e(u)`. -/
def cycSequenceProj (u : Seq β) :
    GProj (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) β) :=
  GProj.ofIdempotent _ (isIdempotentElem_cyc_e Q Λ β u) (cyc_e_mem_grade Λ G β u)

variable [Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j)
  ({i} + β))]

/-- **`Fᵢ (R^{λ_ℓ} e(u)) ≅ R^{λ_ℓ} e(u i)`**, graded, with no shift. -/
def cycIndSequenceProjIso (u : Seq β) :
    (cycIndGFin Λ G i β (cycSequenceProj Λ G β u).toGFin).Iso
      (cycSequenceProj Λ G ((Si i) + β) (Seq.cast (add_comm β (Si i)) (u.append default))).toGFin := by
  unfold cycIndGFin cycSequenceProj
  apply GFin.indAlongOfIdempotentIsoOfEq
  case hφ => exact fun hx => CycKLR.cyclotomicLast_mem_grade _ _ i β hx
  case h => exact cyclotomicLast_mk_e Q Λ i β u

end Cyclotomic

end Categorification.Stendhal
