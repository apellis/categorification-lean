/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.PartialStandardizationPlusOuterTensor
import Categorification.WeightedKLR.Rigidity.CupCapTraceExteriorExt

/-!
# The ordinary target of the outer singleton trace test

In the proof of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the regular dual of
the singleton input algebra separates into the outer singleton duals and the
middle regular dual. The two outer standardizations act only on the outer
factor.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA
open scoped TensorProduct

attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower

variable {I k : Type} [DecidableEq I] [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q)
variable {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ) (j : ℕ) (hj : j ≤ ℓ)
  (β : Multiset I) (θh : Fin j → Multiset I) (θt : Fin (ℓ - j) → Multiset I)

set_option hygiene false in
local notation "Sh" => singAlg Q j (Λ ∘ Fin.castLE hj) θh
set_option hygiene false in
local notation "St" => singAlg Q (ℓ - j) (plusTailLabels Λ j hj) θt
set_option hygiene false in
local notation "Cp" => TensorProductAlgebra k Q Λc β
set_option hygiene false in
local notation "Hd" => TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) (singWeight j θh)
set_option hygiene false in
local notation "Tl" => TensorProductAlgebra k Q (plusTailLabels Λ j hj) (singWeight (ℓ - j) θt)
set_option hygiene false in
local notation "E" => plusSingAlg Q Λ Λc j hj β θh θt
set_option hygiene false in
local notation "F" => plusOuterStd Q hQ Λ Λc j hj β θh θt
set_option hygiene false in
local notation "Z" => ModuleCat.of (Sh ⊗[k] St) (ExtTensor k (RightDual k Sh) (RightDual k St))

set_option hygiene false in
local notation "Zout" => plusOuterPair Q hQ Λ j hj θh θt Z

variable [FiniteDimensional k Sh] [FiniteDimensional k Cp] [FiniteDimensional k St]

/-- The outer standardizations of the singleton regular dual are the exterior
product of the standardized outer duals and the middle regular dual. This is the
ordinary target of the nonnegative trace test in Webster v3, Lemma 7.19. -/
def plusOuterRegularDualIso :
    TraceExterior.midSpectObj k Hd Cp Tl Zout (ModuleCat.of Cp (RightDual k Cp)) ≅
      (F).obj (ModuleCat.of E (RightDual k E)) :=
  (TraceExterior.midSpectRegularDualObjIso k Hd Cp Tl Zout).symm ≪≫
    plusOuterTensorIso Q hQ Λ Λc j hj β θh θt Z (RightDual k Cp) ≪≫
    (F).mapIso (TraceExterior.midSpectRegularDualBundledIso k Sh Cp St Z (LinearEquiv.refl _ _))

end Categorification.Stendhal.CupCap
