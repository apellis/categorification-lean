/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMate
import Categorification.Algebra.TensorMateHom
import Categorification.Algebra.DerivedRightTensorMateAssembly

/-!
# The exchange at the cut: from the Hom form to derived categories

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, at the cut at the `j`-th red
strand. Let `Φ : S₊^∨ ⊗_{T⁺} K^σ → K_b ⊗_D S^∨` be the exchange map (`exchangeCut`), the mate of
the isomorphism `κ` of (K) at the cut, and `Θ_X` its Hom form (`TensorMate.mateTheta`).

* By the Yoneda argument, `Φ` is bijective once `Θ_X` is surjective at `X = S₊^∨ ⊗_{T⁺} K^σ` and
  injective at `X = K_b ⊗_D S^∨` (`exchangeCut_bijective_of_mateTheta`), in particular once `Θ_X`
  is bijective for every `E`-module `X` (`exchangeCut_bijective_of_forall_mateTheta`). Then `Φ`
  is an isomorphism of `E`–`T` bimodules (`exchangeCutEquiv`, `exchangeCutEquiv_op_smul`).
* With `Tor^{T⁺}_{>0}(S₊^∨, K^σ) = 0` (`hv`), the derived exchange
  `𝕋 ∘ 𝕊₊ ≅ 𝕊 ∘ 𝕋_b` holds for any right adjoints `𝕋` of `K^σ ⊗ᴸ_T -` and `𝕋_b` of
  `K_b ⊗ᴸ_D -` (`traceCutExchangeIso`, from `rightAdjointExchangeIso`). The block trace `𝕋_b` is
  the right adjoint of `- ⊠ L'`.

The bijectivity of `Θ_X` (under the coinduced-layer route hypothesis of
`plusWindowCorner_devissage`) and the Tor vanishing are the remaining inputs; they enter here as
hypotheses of these intermediate statements only.

## Main definitions

* `Stendhal.CupCap.exchangeCutEquiv`, `Stendhal.CupCap.traceCutExchangeIso`.

## Main results

* `Stendhal.CupCap.exchangeCut_bijective_of_mateTheta`,
  `Stendhal.CupCap.exchangeCut_bijective_of_forall_mateTheta`,
  `Stendhal.CupCap.exchangeCutEquiv_op_smul`.

## Route hypotheses

Those of `kCutPhiEquiv` (`hL`, `hR`, `hP`, `hPL`, `hκ`), and, on the intermediate statements
named above, the Hom-form bijectivity (`hsurj`, `hinj`, `hΘ`, `hbij`) and the Tor vanishing
`hv`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA MulOpposite TensorRepresented DG
open scoped TensorProduct DG.DegreeZero DG.TensorProductOver.RightAction

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ)
  (θ γ ν₀ : Multiset I) (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

set_option hygiene false in
local notation "Dc" => cutFactorAlgebra Q (cutLabels j hj Λ) θ γ
set_option hygiene false in
local notation "Tc" => TensorProductAlgebra k Q Λ (θ + γ)
set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "Kb" => KappaKb j hj Q Λ Λc θ γ ν₀ L'

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure. -/
private abbrev pfNonAssocSemiringX : NonAssocSemiring PF := Semiring.toNonAssocSemiring


set_option hygiene false in
local notation "Kσ" => ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L')
set_option hygiene false in
local notation "Sb" => KappaS j hj Q Λ θ γ hQ
set_option hygiene false in
local notation "Spb" => KappaSp j hj Q Λ Λc θ γ ν₀ hQ
set_option hygiene false in
local notation "Pd" => DG.TensorProductOver Tp (RightDualModule PF Spb) Kσ
set_option hygiene false in
local notation "Qd" => DG.TensorProductOver Dc Kb (RightDualModule Dc Sb)

variable {hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : CapCoef Q Λc ν₀ L'), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0}
  (hR : MidKLRRel j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L') hL)
  (hP : PullOff k Q Λc ν₀ (CapCoef Q Λc ν₀ L')) (hPL : PullOffLeft k Q Λc ν₀ (CapCoef Q Λc ν₀ L'))
  (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))

set_option hygiene false in
local notation "κc" => (kappaCut j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ).toAddMonoidHom
set_option hygiene false in
local notation "hκc" => kappaCut_smul j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ
set_option hygiene false in
local notation "hκcr" => kappaCut_op_smul j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ
set_option hygiene false in
local notation "Φc" => exchangeCut j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ

/-! ### The exchange map is bijective if its Hom form is -/

section Bijective

attribute [local instance high] pfNonAssocSemiringX

/-- **The exchange map at the cut is bijective if its Hom form is** (Webster v3, Lemma 7.19, trace
half; the Yoneda argument `TensorMate.mate_bijective_of_mateTheta`): it suffices that
`Θ_X` be surjective at `X = S₊^∨ ⊗_{T⁺} K^σ` and injective at `X = K_b ⊗_D S^∨`. -/
theorem exchangeCut_bijective_of_mateTheta
    (hsurj : Function.Surjective (TensorMate.mateTheta Dc κc hκc hκcr Pd))
    (hinj : Function.Injective (TensorMate.mateTheta Dc κc hκc hκcr Qd)) :
    Function.Bijective Φc :=
  TensorMate.mate_bijective_of_mateTheta Dc κc hκc hκcr hsurj hinj

/-- **The exchange map at the cut is bijective if `Θ_X` is bijective for every `E`-module
`X`** (Webster v3, Lemma 7.19, trace half). -/
theorem exchangeCut_bijective_of_forall_mateTheta
    (hΘ : ∀ (X : Type) [AddCommGroup X] [Module PF X],
      Function.Bijective (TensorMate.mateTheta Dc κc hκc hκcr X)) :
    Function.Bijective Φc :=
  exchangeCut_bijective_of_mateTheta j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ (hΘ Pd).2 (hΘ Qd).1

/-- **The exchange isomorphism at the cut** `S₊^∨ ⊗_{T⁺} K^σ ≅ K_b ⊗_D S^∨`, an `E`-linear
isomorphism, given the bijectivity of `Φ` (`hbij`, an intermediate hypothesis; see
`exchangeCut_bijective_of_mateTheta`). -/
def exchangeCutEquiv (hbij : Function.Bijective Φc) : Pd ≃ₗ[PF] Qd :=
  LinearEquiv.ofBijective Φc hbij

theorem exchangeCutEquiv_apply (hbij : Function.Bijective Φc) (y : Pd) :
    exchangeCutEquiv j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ hbij y = Φc y :=
  rfl

/-- **The exchange isomorphism is right `T`-linear.** -/
theorem exchangeCutEquiv_op_smul (hbij : Function.Bijective Φc) (b : Tc) (y : Pd) :
    exchangeCutEquiv j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ hbij (op b • y) =
      op b • exchangeCutEquiv j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ hbij y :=
  exchangeCut_op_smul j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ b y

end Bijective

/-! ### The derived exchange at the cut -/

/-- The ring structure of the algebra of the three blocks of `λ⁺`, as a named instance (nested
instance search for the one-object category of `E` does not find it otherwise). -/
private abbrev pfRingX : Ring PF := inferInstance

attribute [local instance high] pfRingX

variable [DG.HasDerivedCategory.{0, 0} Dc] [DG.HasDerivedCategory.{0, 0} Tc]
  [DG.HasDerivedCategory.{0, 0} Tp] [DG.HasDerivedCategory.{0, 0} PF]
  [CatModule.HasDerivedCategory.{0, 0} (SingleObj Tc)]
  [CatModule.HasDerivedCategory.{0, 0} (SingleObj Dc)]
  [CatModule.HasDerivedCategory.{0, 0} (SingleObj Tp)]
  [CatModule.HasDerivedCategory.{0, 0} (SingleObj PF)]

/-- **The derived exchange at the cut** (Webster v3, Lemma 7.19, trace half, at the cut):
`𝕋 ∘ 𝕊₊ ≅ 𝕊 ∘ 𝕋_b` for any right adjoint `𝕋` of `K^σ ⊗ᴸ_T -` and any right adjoint `𝕋_b` of
`K_b ⊗ᴸ_D - = - ⊠ L'` (the block trace), where `𝕊 = S ⊗ᴸ_D -` and `𝕊₊ = S₊ ⊗ᴸ_E -` are the
standardizations at the cut. Intermediate statement: its inputs are the bijectivity of the
exchange map `Φ` (`hbij`) and `Tor^{T⁺}_{>0}(S₊^∨, K^σ) = 0` (`hv`), besides the route
hypotheses of `kCutPhiEquiv`. -/
def traceCutExchangeIso
    {𝕋 : DG.DerivedCategory.{0, 0} Tp ⥤ DG.DerivedCategory.{0, 0} Tc}
    (adj : derivedTensor.{0} Tp Tc Kσ ⊣ 𝕋)
    {𝕋b : DG.DerivedCategory.{0, 0} PF ⥤ DG.DerivedCategory.{0, 0} Dc}
    (adjb : derivedTensor.{0} PF Dc Kb ⊣ 𝕋b)
    (hv : TorVanishesOffZero PF Tp (RightDualModule PF Spb) Kσ)
    (hbij : Function.Bijective Φc) :
    derivedTensor.{0} Tp PF Spb ⋙ 𝕋 ≅ 𝕋b ⋙ derivedTensor.{0} Tc Dc Sb :=
  rightAdjointExchangeIso Dc Tc Tp PF Kσ Kb Sb Spb adj adjb hv
    (exchangeCutEquiv j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ hbij)
    (exchangeCutEquiv_op_smul j hj Q Λ Λc θ γ ν₀ hQ L' hR hP hPL hκ hbij)

end Categorification.Stendhal.CupCap
