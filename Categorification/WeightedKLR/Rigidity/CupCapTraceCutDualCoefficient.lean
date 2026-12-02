/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.RightDualCoefficient
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMate

/-!
# The Ext coefficient for the trace exchange at the cut

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. At the cut, the field dual
of the right `T⁺`-module `S₊^∨` is `S₊ ⊗_E Hom_k(E, k)`, where `E` is the algebra of the
three blocks. The right `E`-module `S₊` is finitely generated projective by standardization.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped RightDualModule

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ)
  (θ γ ν₀ : Multiset I) (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "Spb" => KappaSp j hj Q Λ Λc θ γ ν₀ hQ

/-- The coefficient dual to the right `T⁺`-module in the Tor condition for the trace half of
Webster v3, Lemma 7.19, is standardization of the field dual of the right regular block module. -/
def traceCutDualCoefficientEquiv :
    DG.TensorProductOver PF Spb (RightDual k PF) ≃ₗ[Tp] RightDual k (RightDualModule PF Spb) :=
  RightDualModule.tensorRightDualEquiv k PF Tp Spb

end Categorification.Stendhal.CupCap
