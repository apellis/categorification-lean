/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMateSpan
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutExchange
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyOrthogonal

/-!
# The exchange map at the cut is bijective

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, at the cut at the `j`-th red
strand. The Hom form `Θ_X` of the exchange map `Φ : S₊^∨ ⊗_{T⁺} K^σ → K_b ⊗_D S^∨` is bijective
for every `E`-module `X` (`mateTheta_bijective`), so `Φ` is bijective by the Yoneda argument
(`exchangeCut_bijective_of_forall_mateTheta`).

## Main results

* `Stendhal.CupCap.exchangeCut_bijective`.

The head layers of the window corners of `S₊ ⊗_E X` from the first on are right orthogonal to
the cap coefficient at every loading (`headLayersRightOrthogonal_windowCoef`), so the route
hypothesis `HeadLayersRightOrthogonal` of `mateTheta_bijective` is discharged here.

## Route hypotheses

Those of `kCutPhiEquiv` (`hL`, `hR`, `hP`, `hPL`, `hκ`).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA MulOpposite InductionAlong TensorRepresented DG
open scoped TensorProduct DG.TensorProductOver.RightAction

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower

variable {I k : Type} [DecidableEq I] [Field k] {ℓ j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ

variable (hQ : KLRSymm Q) (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

set_option hygiene false in
local notation "Lc" => CapCoef Q Λc ν₀ L'

variable {hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : Lc), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0}
  (hR : MidKLRRel j hj Q Λ Λc (θ + γ) ν₀ Lc hL)
  (hP : PullOff k Q Λc ν₀ Lc) (hPL : PullOffLeft k Q Λc ν₀ Lc)
  (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
/-- The support hypothesis `hL` on the cap coefficients, read on `L'`. -/
theorem windowCoef_support_of_capCoef
    (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : Lc), ¬ IsCapGood ν₀ w →
      op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
    (w : Seq (stendhalWeight 2 ν₀)) (v : L') (hw : ¬ IsCapGood ν₀ w) :
    TensorProductAlgebra.mk Q Λc ν₀ (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0 := by
  have h := op_smul_capCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) (KLRAlgebra.e w) v
  rw [hflip_e] at h
  exact h.symm.trans (hL w _ hw)

/-- **The exchange map at the cut is bijective** (Webster v3, §7.3, proof of Lemma 7.19, trace
half), under the route hypotheses of the reflected cap adjunction. -/
theorem exchangeCut_bijective :
    Function.Bijective (exchangeCut j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ) :=
  exchangeCut_bijective_of_forall_mateTheta j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ
    fun X _ _ => mateTheta_bijective hQ L' hR hP hPL hκ X fun s _ =>
      headLayersRightOrthogonal_windowCoef _ hQ s (windowCoef_support_of_capCoef L' hL)

end Categorification.Stendhal.CupCap
