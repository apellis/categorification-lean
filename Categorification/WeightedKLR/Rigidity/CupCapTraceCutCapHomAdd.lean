/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutCapHomSplit

/-!
# Additivity of the loading-by-loading cap Hom map

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half: the map
`capHomPlusCut`, sending `h : Hom_{T⁺}(K^σ, S₊ ⊗_E X)` to its components at the red-ordered
loadings, is additive.

## Main results

* `Stendhal.CupCap.capHomPlusCut_add`, `Stendhal.CupCap.capHomPlusCut_zero`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

/- As in `CupCapTraceCutMatePass`: declarations with a `CupCap` name component are kept out of
library-suggestion premise selection, whose triggers take many minutes per theorem to compute
for the statements of this chain when the module is written. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "CupCap"

namespace Categorification

namespace Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA MulOpposite TensorRepresented
open scoped TensorProduct DG.TensorProductOver.RightAction

section Chain

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Rc" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "PFc" => plusFactorAlgCat Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)

variable (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure. -/
private abbrev pfNonAssocSemiringC : NonAssocSemiring PF := Semiring.toNonAssocSemiring

attribute [local instance high] pfNonAssocSemiringC

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (as for modules over the bundled algebra). -/
private abbrev pfSemiringC : Semiring PF := Ring.toSemiring

attribute [local instance high] pfSemiringC

set_option hygiene false in
local notation "Kσ" => ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L')
set_option hygiene false in
local notation "Spb" => KappaSp j hj Q Λ Λc θ γ ν₀ hQ

variable {hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : CapCoef Q Λc ν₀ L'), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0}
  (hR : MidKLRRel j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L') hL)
  (hP : PullOff k Q Λc ν₀ (CapCoef Q Λc ν₀ L')) (hPL : PullOffLeft k Q Λc ν₀ (CapCoef Q Λc ν₀ L'))
  (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))
  (X : Type) [AddCommGroup X] [Module PF X]

set_option hygiene false in
local notation "Xw" => PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X)
set_option hygiene false in
local notation "Mx" => DG.TensorProductOver PF Spb X

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
theorem capHomPlusCut_add (f₁ f₂ : Kσ →ₗ[Tp] Mx) :
    capHomPlusCut hQ L' hR hP hPL hκ X (f₁ + f₂) =
      capHomPlusCut hQ L' hR hP hPL hκ X f₁ + capHomPlusCut hQ L' hR hP hPL hκ X f₂ := by
  funext s
  apply LinearMap.ext
  intro w
  simp only [capHomPlusCut, plusWindowHomCutFamily, plusWindowHomCut, map_add, Pi.add_apply,
    LinearMap.add_apply, LinearMap.comp_apply]

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
theorem capHomPlusCut_zero : capHomPlusCut hQ L' hR hP hPL hκ X 0 = 0 := by
  funext s
  apply LinearMap.ext
  intro w
  simp only [capHomPlusCut, plusWindowHomCutFamily, plusWindowHomCut, map_zero, Pi.zero_apply,
    LinearMap.zero_apply, LinearMap.comp_apply]

end Chain

end Stendhal.CupCap

end Categorification
