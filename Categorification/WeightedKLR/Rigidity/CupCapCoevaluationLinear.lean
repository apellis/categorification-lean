/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapCapRestrictZero
import Categorification.Algebra.DegreewiseTensorLinear

/-!
# Linearity of the coevaluation functor

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Definition
7.18. The two actions of `k` on the cap bimodule `K^{λ⁺}_λ` agree
(`CupCap.capBimodule_algebraMap_smul`), so the ordinary tensor product with it is `k`-linear
(`CupCap.ordTensor_capBimodule_linear`, from `ordTensor_linear`). The coevaluation functor
`𝕂_β` on Mathlib's derived categories is the derived functor of that tensor product
(`CupCap.moduleCoevaluationOrdIso`), hence additive and `k`-linear
(`CupCap.moduleCoevaluationFunctor_additive`, `CupCap.moduleCoevaluationFunctor_linear`). This
is needed to regard `𝕂` as a `1`-morphism of `k`-linear categories in the proof of
Proposition 7.22.

## Main results

* `CupCap.ordTensor_capBimodule_linear`, `CupCap.moduleCoevaluationOrdIso`.
* `CupCap.moduleCoevaluationFunctor_additive`, `CupCap.moduleCoevaluationFunctor_linear`.

Route hypotheses (tracked): those of `CupCap.moduleCapEIso`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra MulOpposite DG.DegreeZero
open scoped TensorProduct

universe u

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

section Central

variable {I : Type u} [DecidableEq I] {k : Type u} [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν ν₀ : Multiset I}
  {L : Type u} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]

/-- The scalar `c ∈ k` acts the same way through both factors of the enveloping algebra. -/
theorem envLeft_algebraMap (c : k) :
    envLeft k Q Λ Λc j hj ν ν₀ (algebraMap k _ c) =
      envRight k Q Λ Λc j hj ν ν₀ (op (algebraMap k _ c)) := by
  change (algebraMap k _ c ⊗ₜ[k] 1 : StendhalAlgebra k Q Λ ν ⊗[k]
      (StendhalAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀))ᵐᵒᵖ) = 1 ⊗ₜ[k] algebraMap k _ c
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **The two actions of `k` on `K^{λ⁺}_λ` agree.** -/
theorem capBimodule_algebraMap_smul (c : k) (z : CapBimodule k Q Λ Λc j hj ν ν₀ L) :
    (algebraMap k (TensorProductAlgebra k Q Λ ν) c • z : CapBimodule k Q Λ Λc j hj ν ν₀ L) =
      op (algebraMap k (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀)) c) • z := by
  change capLeftHom k Q Λ Λc j hj ν ν₀ L _ z = capRightHom k Q Λ Λc j hj ν ν₀ L _ z
  exact congrArg (fun e : Env k Q Λ Λc j hj ν ν₀ => e • (show Cap k Q Λ Λc j hj ν ν₀ L from z))
    (envLeft_algebraMap c)

/-- **The two actions of `k` on `OpBimodule T^λ K` agree**, in the form of `ordTensor_linear`. -/
theorem opCapBimodule_algebraMap_smul (c : k)
    (m : InDegreeZero (OpBimodule (TensorProductAlgebra k Q Λ ν)
      (CapBimodule k Q Λ Λc j hj ν ν₀ L))) :
    (op (algebraMap k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ c) • m : InDegreeZero (OpBimodule
        (TensorProductAlgebra k Q Λ ν) (CapBimodule k Q Λ Λc j hj ν ν₀ L))) =
      algebraMap k (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀))ᵐᵒᵖ c • m :=
  capBimodule_algebraMap_smul c (show CapBimodule k Q Λ Λc j hj ν ν₀ L from m)

/-- **The ordinary tensor product with `K^{λ⁺}_λ` is `k`-linear.** -/
instance ordTensor_capBimodule_linear :
    (ordTensor (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀))ᵐᵒᵖ
      (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
      (OpBimodule (TensorProductAlgebra k Q Λ ν) (CapBimodule k Q Λ Λc j hj ν ν₀ L))).Linear k :=
  ordTensor_linear opCapBimodule_algebraMap_smul

end Central

section Derived

attribute [local instance] OpBimodule.projective_opOp

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hP : PullOff k Q Λc ν₀ L) (hPL : PullOffLeft k Q Λc ν₀ L)
  (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i'))
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  (hQ : KLRSymm Q)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (β : Multiset I)

set_option hygiene false in
local notation "TA" => TensorProductAlgebra k Q Λ β
set_option hygiene false in
local notation "TPp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (β + ν₀)
set_option hygiene false in
local notation "OrdK" => ordTensor TPpᵐᵒᵖ TAᵐᵒᵖ (OpBimodule TA (CapBimodule k Q Λ Λc j hj β ν₀ L))

/-- **`𝕂_β` on Mathlib's derived categories is the derived functor of `- ⊗ K_β`**, for `K_β`
projective as a left module (`CupCap.projective_midCapBimodule`). -/
def moduleCoevaluationOrdIso [Module.Projective TA (CapBimodule k Q Λ Λc j hj β ν₀ L)] :
    moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β ≅ (OrdK).mapDerivedCategory :=
  ((derivedComparisonEquivalence.{0, 0} TAᵐᵒᵖ).symm.congrLeft.fullyFaithfulFunctor).preimageIso
    ((moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L β).symm ≪≫
      coevaluationComparisonOrdIso.{0, 0} k Q Λ Λc j hj ν₀ L β)

include hL hP hPL hκ hQ hfin hproj in
/-- **The coevaluation functor `𝕂_β` is additive** on Mathlib's derived categories. Route
hypotheses (tracked): those of `CupCap.moduleCapEIso`. -/
theorem moduleCoevaluationFunctor_additive :
    (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β).Additive :=
  have := projective_midCapBimodule (j := j) (hj := hj) (Λ := Λ) (ν := β) hL hQ hκ hP hPL
    hfin hproj
  Functor.additive_of_iso (moduleCoevaluationOrdIso β).symm

include hL hP hPL hκ hQ hfin hproj in
/-- **The coevaluation functor `𝕂_β` is `k`-linear** on Mathlib's derived categories (Webster,
arXiv:1309.3796v3, Definition 7.18). Route hypotheses (tracked): those of
`CupCap.moduleCapEIso`. -/
theorem moduleCoevaluationFunctor_linear :
    (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β).Linear k :=
  have := projective_midCapBimodule (j := j) (hj := hj) (Λ := Λ) (ν := β) hL hQ hκ hP hPL
    hfin hproj
  Functor.linear_of_iso _ (moduleCoevaluationOrdIso β).symm

end Derived

end Categorification.Stendhal.CupCap
