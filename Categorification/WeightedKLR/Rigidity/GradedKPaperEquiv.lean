/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedKPaperRight
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KDerived

/-!
# Lemma 7.19 (K) as a graded isomorphism

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Lemma 7.19
(K), `K S(Z) ≅ S_+(Z ⊠ L)`, with the gradings of §5 and §7.3, and the graded dimension identity
it gives (the input of Proposition 7.20 for `K`).

The isomorphism `kPaperEquiv` is the composite of the left identification
`K^σ(S(Z)) ≅ K^σ(S_cut Y)` (`kPaperLeftGradedEquiv`), the inverse of the isomorphism at the cut
(`kCutPhiGradedEquivOfCoef`, which shifts degrees by `s`), and the right identification
`PlusStandard(Y ⊠ L) ≅ S_+(Z ⊠ L)` (`kPaperRightGradedEquiv`). Each is a graded isomorphism, so
`kPaperEquiv` is a graded isomorphism from `K^σ(S(Z))` translated by `s` onto `S_+(Z ⊠ L)`
(`kPaperGradedEquiv`), and `gdim S_+(Z ⊠ L) = q^s gdim K^σ(S(Z))` (`gdimPoly_kPaperPlus`).

The cap coefficients are graded by the grading of `L` (`capCoefGrading`). Hypotheses besides
the route hypotheses `hL`, `hR`, `hP`, `hPL`, `hκ` of `kPaperEquiv`: the grading `ℳ` of `Z` is
closed under scalars (`hk`) with the generators of the two blocks acting by graded maps (`hZ`);
`T^μ(ν₀)` acts on the grading `ℒk` of `L` by graded maps; the cap is balanced (`hbal`); the
crossing degrees are symmetric (`hΨ`).

## Main results

* `Stendhal.CupCap.kPaperGradedEquiv`, `Stendhal.CupCap.kPaperGradedEquiv_apply`,
  `Stendhal.CupCap.kModuleIsoApp_hom_eq_kPaperGradedEquiv`.
* `Stendhal.CupCap.gdimPoly_kPaperPlus`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA Categorification.Graded DirectSum MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower
attribute [local instance high] CommRing.toCommSemiring

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  (θ : Fin (j + (ℓ - j)) → Multiset I) (hQ : KLRSymm Q)
  (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  (Λc : Fin 2 → I →₀ ℕ) (ν₀ : Multiset I) (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

set_option hygiene false in
local notation "w₁" => singWeight j (θ ∘ Fin.castAdd (ℓ - j))
set_option hygiene false in
local notation "w₂" => singWeight (ℓ - j) (θ ∘ Fin.natAdd j)
set_option hygiene false in
local notation "Lc" => CapCoef Q Λc ν₀ L'
set_option hygiene false in
local notation "ℒc" => capCoefGrading Q Λc ν₀ L' ℒk
set_option hygiene false in
local notation "hℒc" => isGradedCoeff_capCoefGrading Q Λc ν₀ L' G d hd ℒk hΨ

variable {Z : ModuleCat (kPaperAlg j hj Q Λ θ)} {ℳ : ℤ → AddSubgroup Z}
  (hk : ∀ (c : k) ⦃e : ℤ⦄ ⦃m : Z⦄, m ∈ ℳ e → c • m ∈ ℳ e)
  (hZ : IsGradedKPaper j hj Q Λ θ G d hd Z ℳ)
  (ℒk : ℤ → Submodule k L')
  [hℒkS : SetLike.GradedSMul (tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀) ℒk]
  (hbal : CapBalanced Λc ν₀ G d) (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)
  {hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : Lc), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0}
  (hR : MidKLRRel j hj Q Λ Λc (w₁ + w₂) ν₀ Lc hL)
  (hP : PullOff k Q Λc ν₀ Lc) (hPL : PullOffLeft k Q Λc ν₀ Lc)
  (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))

/-- **Webster, arXiv:1309.3796v3, Lemma 7.19 (K), graded**: `K S(Z) ≅ S_+(Z ⊠ L)`
(`kPaperEquiv`) is an isomorphism of graded `k`-modules from the left side `K^σ(S(Z))`,
translated by `s`, onto `S_+(Z ⊠ L)`, for the balanced tensor product grading of the left side
(the reflection translated by `s`, `kPaperLeftGrading`) and the grading of the partial
standardization of the graded outer standardizations of `Z ⊠ L` (`kPaperPlusGrading`); the
cap coefficients are graded by `L`. Hypotheses besides the route hypotheses of `kPaperEquiv`:
`ℳ` is closed under scalars (`hk`) with the generators of the two blocks acting by graded maps
(`hZ`), `T^μ(ν₀)` acts on `ℒk` by graded maps, `hbal`, and symmetric crossing degrees `hΨ`. -/
noncomputable def kPaperGradedEquiv [Decomposition ℳ] [Decomposition ℒk] :
    letI := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
    shift (kPaperLeftGrading j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' (ℒc) hbal (hℒc) s hΨ) s ≃ᵍ[k]
      kPaperPlusGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk :=
  letI := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
  letI := kPaperYDecomposition j hj Q Λ θ hQ G d hd hk hZ
  letI := kPaperY_gradedSMul j hj Q Λ θ hQ G d hd hk hZ
  ((kPaperLeftGradedEquiv j hj Q Λ θ hQ G d hd hk hZ Λc ν₀ L' (ℒc) hbal (hℒc) s hΨ).shift
    s).trans
    ((kCutPhiGradedEquivOfCoef j hj Q Λ Λc w₁ w₂ ν₀ (KPaperY j hj Q Λ θ hQ Z) hQ L' G d hd hbal
      (kPaperYGrading j hj Q Λ θ hQ G d hd Z ℳ) ℒk hR hP hPL hκ s hΨ).symm.trans
      (kPaperRightGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk))

theorem kPaperGradedEquiv_apply [Decomposition ℳ] [Decomposition ℒk]
    (x : KPaperLeft j hj Q Λ θ hQ Z Λc ν₀ L') :
    kPaperGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hbal s hΨ hR hP hPL hκ x =
      kPaperEquiv j hj Q Λ θ hQ Z Λc ν₀ L' hR hP hPL hκ x := rfl

/-- The component at `Z` of the natural isomorphism `kModuleIso` of Lemma 7.19 (K) is the
graded isomorphism `kPaperGradedEquiv`. -/
theorem kModuleIsoApp_hom_eq_kPaperGradedEquiv [Decomposition ℳ] [Decomposition ℒk]
    (x : KPaperLeft j hj Q Λ θ hQ Z Λc ν₀ L') :
    (kModuleIsoApp j hj Q Λ θ hQ Λc ν₀ L' hR hP hPL hκ Z).hom.hom x =
      kPaperGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hbal s hΨ hR hP hPL hκ x := rfl

include hR hP hPL hκ in
/-- **Graded dimensions in Lemma 7.19 (K)** (Webster, arXiv:1309.3796v3): for a
finite-dimensional left side, `gdim S_+(Z ⊠ L) = q^s gdim K^σ(S(Z))`, with the gradings and
the hypotheses of `kPaperGradedEquiv`. -/
theorem gdimPoly_kPaperPlus [Decomposition ℳ] [Decomposition ℒk]
    [FiniteDimensional k (KPaperLeft j hj Q Λ θ hQ Z Λc ν₀ L')] :
    letI := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
    letI := kPaperLeftDecomposition j hj Q Λ θ hQ G d hd hk hZ Λc ν₀ L' (ℒc) hbal (hℒc) s hΨ
    gdimPoly (kPaperPlusGrading j hj Q Λ θ hQ G d hd Λc ν₀ L' Z hk hZ ℒk) =
      LaurentPolynomial.T s *
        gdimPoly (kPaperLeftGrading j hj Q Λ θ hQ G d hd Z ℳ Λc ν₀ L' (ℒc) hbal (hℒc) s hΨ) := by
  let _ := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
  let _ := kPaperLeftDecomposition j hj Q Λ θ hQ G d hd hk hZ Λc ν₀ L' (ℒc) hbal (hℒc) s hΨ
  rw [← gdimPoly_congr (kPaperGradedEquiv j hj Q Λ θ hQ G d hd Λc ν₀ L' hk hZ ℒk hbal s hΨ
    hR hP hPL hκ), gdimPoly_shift]

end Categorification.Stendhal.CupCap
