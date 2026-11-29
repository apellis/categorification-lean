/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CyclotomicK0Bijective
import Categorification.TensorProductCategorification.PowerHighestWeightTensor
import Categorification.TensorProductCategorification.WebsterTPCData

/-!
# The Grothendieck group of Webster's associated graded category

Losev–Webster, arXiv:1303.1336v3, §3.2, (TPC2), asks for an isomorphism
`ℚ ⊗ K⁰(gr C) ≅ V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of `g^{⊕ℓ}`-modules. For Webster's tensor product
categorification (`websterTPCData`; Webster, arXiv:1309.3796v3, Corollary 5.27), the associated
graded category is the cyclotomic categorification of `g^{⊕ℓ}` of highest weight
`Λw = (λ₁, …, λ_ℓ)`, and the isomorphism is the composite

  `ℚ ⊗ ⨁_μ G₀(A_μ) ≅ ℚ ⊗_{q = 1} K₀(R^{Λw}) ≅ V₁(Λw) ≅ V₁(λ₁) ⊗ ⋯ ⊗ V₁(λ_ℓ)`

of `cycToActionQEquiv` (the Cartan map is an isomorphism at `q = 1`), Kang–Kashiwara at `q = 1`
(`projectiveClassicalEquiv`; arXiv:1102.4677v4, Theorem 6.2) and the tensor product
decomposition `powerDominantClassicalEquiv`.

In the library's weight convention (the negative of Losev–Webster's, see
`TensorProductCategorification.Definition`) the functor `E_{(j,i)}` raises the library weight by
`α_i` in the `j`-th factor, so it acts on `V₁(λ₁) ⊗ ⋯ ⊗ V₁(λ_ℓ)` by the lowering operator `Fᵢ`
on the `j`-th factor (`factorF`), and `F_{(j,i)}` by `Eᵢ` (`factorE`).

## Main results

* `TPCData.k0_of_grAction_eq`: the `K⁰` clause of TPC2 reduces to `actionK0` of `grAction`.
* `powerCyclotomicK0`: `ℚ ⊗ K⁰` of the cyclotomic `g^{⊕ℓ}`-action is `V₁(λ₁) ⊗ ⋯ ⊗ V₁(λ_ℓ)`.
* `websterTPCData_k0`: the `K⁰` clause of TPC2 for `websterTPCData`.

The hypothesis `hXR` (`X`-regularity of the root datum) is that of Kang–Kashiwara's integral
isomorphism (`projectiveIntegralEquiv`); `[Finite I]` is needed for the quantum group side.
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits Stendhal StendhalAlgebra KLR KLR.CycKLR QuantumGroup QuantumGroup.UDot
  KLR.CyclotomicAction ZeroObject DoubleDiagram KL3.Diagram StringDiagrams TwoRep
  Stendhal.ClassicalTensor
open scoped Classical TensorProduct

universe w v u u' v' u₁

attribute [local instance] Stendhal.ClassicalTensor.evalOneAlgebra

section GrK0

variable {I : Type*} {Cd : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {k : Type w} [Field k] {RD : WeightDatum Cd X Y} {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}
  {ν : Fin n → X}

/-- `ⱼE_i` on `K⁰(gr C)` is `actionK0E` of the `g^{⊕n}`-action (up to the choice of decidable
equality on weights). -/
theorem TPCData.grK0E_eq_actionK0E (D : TPCData.{w, v, u, u', v'} k RD Q n ν) (a : Fin n × I) :
    D.grK0E a = actionK0E D.grAction a := by
  unfold TPCData.grK0E actionK0E
  congr!

/-- `ⱼF_i` on `K⁰(gr C)` is `actionK0F` of the `g^{⊕n}`-action. -/
theorem TPCData.grK0F_eq_actionK0F (D : TPCData.{w, v, u, u', v'} k RD Q n ν) (a : Fin n × I) :
    D.grK0F a = actionK0F D.grAction a := by
  unfold TPCData.grK0F actionK0F
  congr!

/-- The `K⁰` clause of TPC2 for a `TPCData` follows from the same statement for the Grothendieck
group `actionK0` of a categorical `g^{⊕n}`-action equal to its `grAction`. -/
theorem TPCData.k0_of_grAction_eq (D : TPCData.{w, v, u, u', v'} k RD Q n ν)
    {V : Type*} [AddCommGroup V] [Module ℚ V] {EV FV : Fin n × I → Module.End ℚ V}
    {A : CategoricalAction.{w, v, u} k (RD.power n) (powerQ Q n)} (hA : D.grAction = A)
    (h : ∃ e : ℚ ⊗[ℤ] actionK0 A ≃ₗ[ℚ] V, ∀ a,
      e.toLinearMap ∘ₗ LinearMap.baseChange ℚ (actionK0E A a).toIntLinearMap =
          EV a ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ LinearMap.baseChange ℚ (actionK0F A a).toIntLinearMap =
          FV a ∘ₗ e.toLinearMap) :
    ∃ e : TensorProduct ℤ ℚ D.GrK0 ≃ₗ[ℚ] V, ∀ a,
      e.toLinearMap ∘ₗ LinearMap.baseChange ℚ (D.grK0E a).toIntLinearMap =
          EV a ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ LinearMap.baseChange ℚ (D.grK0F a).toIntLinearMap =
          FV a ∘ₗ e.toLinearMap := by
  subst hA
  simp only [TPCData.grK0E_eq_actionK0E, TPCData.grK0F_eq_actionK0F]
  exact h

end GrK0

section Webster

attribute [local instance] CategoricalAction.abelianObj

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [Finite I] {k : Type} [Field k] {ℓ : ℕ} {Q : I → I → MvPolynomial (Fin 2) k}
  (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I} (hR : IsRouquierQ C Q) (hQ : KLRSymm Q)
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
    RD.pair (RD.iY i) (Λw j))

omit [Finite I] [Fact (LinearIndependent ℤ RD.iX)] in
include hΛ in
/-- The cyclotomic weights `λ_j(i)` are the pairings of the highest weight `Λw` of `g^{⊕ℓ}`. -/
theorem websterPowerPair (a : Fin ℓ × I) :
    (Λ a.1 a.2 : ℤ) = (RD.power ℓ).pair ((RD.power ℓ).iY a) Λw := by
  rw [power_pair_iY, ← hΛ a.1 a.2, Polynomial.natDegree_X_pow]

omit [Fact (LinearIndependent ℤ RD.iX)] in
include hR in
/-- **The `K⁰` of the cyclotomic categorification of `g^{⊕ℓ}`** (Losev–Webster,
arXiv:1303.1336v3, §3.2, (TPC2); Webster, arXiv:1309.3796v3, Corollary 5.27): for the cyclotomic
action `powerCyclotomicFiniteAction` of highest weight `Λw = (λ₁, …, λ_ℓ)`,
`ℚ ⊗ ⨁_μ G₀(A_μ) ≅ V₁(λ₁) ⊗ ⋯ ⊗ V₁(λ_ℓ)`, with `E_{(j,i)}` acting by `Fᵢ` on the `j`-th factor
and `F_{(j,i)}` by `Eᵢ` (library weight convention). -/
theorem powerCyclotomicK0 (hXR : (projectiveRootDatum RD).IsXRegular) :
    ∃ e : ℚ ⊗[ℤ] actionK0 (powerCyclotomicFiniteAction.{0} hQ hlead hdeg
        (fun _ _ => Polynomial.monic_X_pow _) Λw hΛ) ≃ₗ[ℚ]
        classicalTensor (powerFactorWeight RD (fun a => Λ a.1 a.2) Λw (websterPowerPair Λ Λw hΛ)),
      ∀ a, e.toLinearMap ∘ₗ LinearMap.baseChange ℚ
          (actionK0E (powerCyclotomicFiniteAction.{0} hQ hlead hdeg
            (fun _ _ => Polynomial.monic_X_pow _) Λw hΛ) a).toIntLinearMap =
          factorF _ a.1 a.2 ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ LinearMap.baseChange ℚ
          (actionK0F (powerCyclotomicFiniteAction.{0} hQ hlead hdeg
            (fun _ _ => Polynomial.monic_X_pow _) Λw hΛ) a).toIntLinearMap =
          factorE _ hXR a.1 a.2 ∘ₗ e.toLinearMap := by
  have hRp := isXRegular_projectiveRootDatum_power RD hXR ℓ
  have : Fact (LinearIndependent ℤ (RD.power ℓ).iX) :=
    ⟨linearIndependent_iX_of_isXRegular (RD.power ℓ) hRp⟩
  have : ∀ ν : Multiset (Fin ℓ × I), Module.Finite k
      (CycKLR k (powerQ Q ℓ) (fun a => (Polynomial.X : Polynomial k) ^ Λ a.1 a.2) ν) :=
    fun ν => cycKLR_finite (powerQ_lead hlead) (fun _ => Polynomial.monic_X_pow _) ν
  have hP := isRouquierQ_powerQ (n := ℓ) hR
  have hΛ' : ∀ c : Fin ℓ × I, (((Polynomial.X : Polynomial k) ^ Λ c.1 c.2).natDegree : ℤ) =
      (RD.power ℓ).pair ((RD.power ℓ).iY c) Λw := powerCyc_natDegree hΛ
  have hA : powerCyclotomicFiniteAction.{0} hQ hlead hdeg
      (fun _ _ => Polynomial.monic_X_pow _) Λw hΛ =
      cyclotomicFiniteAction (RD.power ℓ) Λw (klrSymm_powerQ hQ) (powerQ_lead hlead)
        (fun _ => Polynomial.monic_X_pow _) hΛ' (powerQ_deg hdeg) := rfl
  rw [hA]
  let φ := cycToActionQEquiv (RD.power ℓ) Λw (fun a => Λ a.1 a.2) (klrSymm_powerQ hQ)
    (powerQ_lead hlead) hΛ' (powerQ_deg hdeg) hP
    (websterPowerPair Λ Λw hΛ) hRp
  let ψ := projectiveClassicalEquiv hP (fun a => Λ a.1 a.2) (RD.power ℓ) Λw
    (websterPowerPair Λ Λw hΛ) hRp
  let T := powerDominantClassicalEquiv RD (fun a => Λ a.1 a.2) Λw (websterPowerPair Λ Λw hΛ) hXR
  have hφ : ∀ y', φ.symm (cycToActionQ (RD.power ℓ) Λw (fun a => Λ a.1 a.2) (klrSymm_powerQ hQ)
      (powerQ_lead hlead) hΛ' (powerQ_deg hdeg) hP.gradingDatum y') = y' :=
    fun y' => φ.symm_apply_apply y'
  refine ⟨φ.symm.trans (ψ.trans T), fun a => ⟨LinearMap.ext fun z => ?_,
    LinearMap.ext fun z => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := φ.surjective z
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, cycToActionQEquiv_apply,
      ← cycToActionQ_lower, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      hφ, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hφ, LinearEquiv.trans_apply,
      projectiveClassicalEquiv_lower]
    exact powerClassicalEquiv_F RD _ _ (fun _ => rfl) hXR a _
  · obtain ⟨y, rfl⟩ := φ.surjective z
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, cycToActionQEquiv_apply,
      ← cycToActionQ_raise, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      hφ, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hφ, LinearEquiv.trans_apply]
    rw [projectiveClassicalEquiv_raise hP (fun a => Λ a.1 a.2) (RD.power ℓ) Λw
      (websterPowerPair Λ Λw hΛ) hRp a]
    exact powerClassicalEquiv_E RD _ _ (fun _ => rfl) hXR hRp a _

variable {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hN : CoverRelsNegligible.{0, 0, w} Λ C hR (coverDotCentral Λ C hR)
    (blockWeight (cyclotomicCoverWeightDatum Λ C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 : I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)

/-- **The `K⁰` clause of TPC2 for Webster's tensor product categorification** (Losev–Webster,
arXiv:1303.1336v3, §3.2, (TPC2); Webster, arXiv:1309.3796v3, Corollary 5.27): the rational
Grothendieck group of the associated graded category of `websterTPCData` is
`V₁(λ₁) ⊗ ⋯ ⊗ V₁(λ_ℓ)` (`classicalTensor`, with `λ_j` the cyclotomic dominant weight
`powerFactorWeight` of `Λw j`), with `ⱼE_i` acting by `Fᵢ` on the `j`-th factor and `ⱼF_i` by `Eᵢ`
(library weight convention). The extra hypothesis `hXR` is that of Kang–Kashiwara's integral
isomorphism (`projectiveIntegralEquiv`). -/
theorem websterTPCData_k0 (hXR : (projectiveRootDatum RD).IsXRegular) {Λ₀ : X}
    (hsum : ∑ j, Λw j = Λ₀) :
    ∃ e : TensorProduct ℤ ℚ (websterTPCData Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum).GrK0 ≃ₗ[ℚ]
        classicalTensor (powerFactorWeight RD (fun a => Λ a.1 a.2) Λw (websterPowerPair Λ Λw hΛ)),
      ∀ a, e.toLinearMap ∘ₗ LinearMap.baseChange ℚ
          (TPCData.grK0E (websterTPCData Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum) a).toIntLinearMap =
          factorF _ a.1 a.2 ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ LinearMap.baseChange ℚ
          (TPCData.grK0F (websterTPCData Λ hR hQ Λw hlead hdeg hΛ hN hwf hsum) a).toIntLinearMap =
          factorE _ hXR a.1 a.2 ∘ₗ e.toLinearMap :=
  TPCData.k0_of_grAction_eq _ rfl (powerCyclotomicK0 Λ hR hQ Λw hlead hdeg hΛ hXR)

end Webster

end Categorification.TensorProductCategorification
