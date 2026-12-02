/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.ExtLinearShift
import Categorification.Algebra.TorVanishingOfExt
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutDualCoefficient

/-!
# The Tor condition for the trace exchange from Ext vanishing

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. The off-zero Tor hypothesis
of `traceCutExchangeIso` follows from positive-degree Ext vanishing from the reflected cap
`K^σ` into `S₊ ⊗_E Hom_k(E, k)`. The coefficient equivalence identifies this standardization
with the field dual of `S₊^∨`. The Ext vanishing is the remaining input in this reduction.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA DG
open scoped RightDualModule DG.DegreeZero

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ)
  (θ γ ν₀ : Multiset I) (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "Spb" => KappaSp j hj Q Λ Λc θ γ ν₀ hQ
set_option hygiene false in
local notation "Kσ" => ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L')

local instance : SMulCommClass PF Tpᵐᵒᵖ (RightDualModule PF Spb) where
  smul_comm _ _ _ := RightDualModule.ext fun _ => rfl

variable [DG.HasDerivedCategory.{0, 0} Tp] [DG.HasDerivedCategory.{0, 0} PF]

/-- **The Tor input of the cut trace exchange** (Webster v3, §7.3, Lemma 7.19) follows if
`Extⁿ_{T⁺}(K^σ, S₊ ⊗_E Hom_k(E,k)) = 0` for every `n > 0`. The hypothesis `hExt` is the
remaining vanishing input. -/
theorem traceCutTorVanishesOffZero_of_subsingleton_ext
    (hExt : ∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext.{0} (ModuleCat.of Tp Kσ)
        (ModuleCat.of Tp (DG.TensorProductOver PF Spb (RightDual k PF))) n)) :
    TorVanishesOffZero PF Tp (RightDualModule PF Spb) Kσ := by
  let := DG.HasDerivedCategory.small ℤ
  refine torVanishesOffZero_of_subsingleton_ext_rightDual (k := k)
    (RightDualModule PF Spb) Kσ fun n hn => ?_
  let e := (traceCutDualCoefficientEquiv j hj Q Λ Λc θ γ ν₀ hQ).toModuleIso
  exact (Abelian.Ext.linearEquivOfIsoRight ℤ (ModuleCat.of Tp Kσ) e n).subsingleton_congr.1 (hExt n hn)

end Categorification.Stendhal.CupCap
