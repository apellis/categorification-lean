/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapCoevaluationTransData
import Categorification.TwoRep.RouqTransDataRightAdjoint

/-!
# The quantum trace as generator data of a strong transformation

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, using Definition 7.18 and Proposition 7.21. The right adjoints
`RHom(K_β, -) : D(T^{λ⁺}_{β+ν₀}) ⥤ D(T^λ_β)` of the coevaluation functors (the quantum trace `𝕋`
of Definition 7.18 before its homological shift) assemble blockwise, by restriction along
`β ↦ β + ν₀`, into `k`-linear functors `traceApp x` between the weight spaces of Webster's
derived actions for `λ⁺` (weight `Λ₀⁺ = Λ₀ + α_{ν₀}`) and `λ` (weight `Λ₀`); the blocks of
`λ⁺` not of the form `β + ν₀` are discarded. Blockwise, `𝕂_β ⊣ RHom(K_β, -)` assemble to
adjunctions `coevApp x ⊣ traceApp x` (`CupCap.coevTraceAdjunction`), and the generator data of
`𝕋` is the right adjoint of that of `𝕂` (`CupCap.traceTransData`,
`RouqFamily.RouqTransData.rightAdjoint`): its isomorphisms `𝔉⁺_i 𝕋 ≅ 𝕋 𝔉_i` and
`𝔈⁺_i 𝕋 ≅ 𝕋 𝔈_i` are the conjugates of `𝕂 𝔈_i ≅ 𝔈⁺_i 𝕂` and `𝕂 𝔉_i ≅ 𝔉⁺_i 𝕂` along the two
adjunctions of Theorem 4.31, as in the proof of Proposition 7.21. Its compatibility with the
generating 2-morphisms (`CupCap.traceTransData_compat`) follows from that of `𝕂`
(`CupCap.coevTransData_compat`, `RouqFamily.RouqTransData.Compat.rightAdjoint`).

Webster's homological shift `-⟨2ρ^∨, μ⟩` of `𝕋` is not part of `traceApp`: it is an
autoequivalence of each weight space and is applied separately.

## Main definitions

* `CupCap.moduleCoevaluationRightAdjointOfEq`, `CupCap.moduleCoevaluationAdjunctionOfEq`.
* `CupCap.traceApp`, `CupCap.coevTraceAdjunction`, `CupCap.traceTransData`.

## Main results

* `Categorification.rightAdjoint_linear`: the right adjoint of a `k`-linear functor is
  `k`-linear.
* `CupCap.traceTransData_compat`: `RouqFamily.RouqTransData.Compat` for `traceTransData`.

Route hypotheses (tracked): those of `CupCap.coevTransData` (`hL`, `hQ`, `hκ`, `hP`, `hPL`,
`hfin`, `hproj`, `hPr`, `hwf`, `hPr'`, `hwf'`, `hΛ₀`, `hν₀`).
-/

noncomputable section

namespace Categorification

open CategoryTheory

section Linear

variable {R : Type*} [Semiring R] {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒞]
  [Preadditive 𝒟] [Linear R 𝒞] [Linear R 𝒟] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞}

/-- **The right adjoint of a `k`-linear functor is `k`-linear.** -/
theorem rightAdjoint_linear (adj : F ⊣ G) [F.Linear R] : G.Linear R where
  map_smul {X Y} f r := by
    apply (adj.homEquiv (G.obj X) Y).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, adj.counit_naturality,
      F.map_smul, Linear.smul_comp, adj.counit_naturality, Linear.comp_smul]

end Linear

namespace Stendhal.CupCap

open CategoryTheory.Limits KLR KLRAlgebra MulOpposite DG.DegreeZero TwoRep QuantumGroup
  CyclotomicAction
open CategoryTheory.Bicategory

universe u₁

section Blocks

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

open scoped Classical

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]

set_option hygiene false in
local notation "DA" β:max => DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)
set_option hygiene false in
local notation "DP" β:max =>
  DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)

variable (k Q Λ Λc j hj ν₀ L) in
/-- **The right adjoint `RHom(K_β, -) : D(T^{λ⁺}_γ) ⥤ D(T^λ_β)`** of the coevaluation functor
along a content equality `β + ν₀ = γ` (`CupCap.moduleCoevaluationRightAdjoint`). -/
def moduleCoevaluationRightAdjointOfEq {β γ : Multiset I} (h : β + ν₀ = γ) : (DP γ) ⥤ (DA β) := by
  subst h
  exact moduleCoevaluationRightAdjoint k Q Λ Λc j hj ν₀ L β

variable (k Q Λ Λc j hj ν₀ L) in
/-- **`𝕂_β ⊣ RHom(K_β, -)` along a content equality** (`CupCap.moduleCoevaluationAdjunction`). -/
def moduleCoevaluationAdjunctionOfEq {β γ : Multiset I} (h : β + ν₀ = γ) :
    moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L h ⊣
      moduleCoevaluationRightAdjointOfEq k Q Λ Λc j hj ν₀ L h := by
  subst h
  exact moduleCoevaluationAdjunction k Q Λ Λc j hj ν₀ L β

variable [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hP : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  {C : QuantumGroup.CartanDatum I} (hRq : IsRouquierQ C Q)

include hL hQ hκ hP hPL hfin hproj in
/-- `CupCap.moduleCoevaluationRightAdjointOfEq` is additive. -/
theorem moduleCoevaluationRightAdjointOfEq_additive {β γ : Multiset I} (h : β + ν₀ = γ) :
    (moduleCoevaluationRightAdjointOfEq k Q Λ Λc j hj ν₀ L h).Additive :=
  haveI := moduleCoevaluationOfEq_additive (Λ := Λ) (j := j) (hj := hj) hL hQ hκ hP hPL hfin
    hproj h
  (moduleCoevaluationAdjunctionOfEq k Q Λ Λc j hj ν₀ L h).right_adjoint_additive

include hL hQ hκ hP hPL hfin hproj in
/-- `CupCap.moduleCoevaluationRightAdjointOfEq` is `k`-linear. -/
theorem moduleCoevaluationRightAdjointOfEq_linear {β γ : Multiset I} (h : β + ν₀ = γ) :
    (moduleCoevaluationRightAdjointOfEq k Q Λ Λc j hj ν₀ L h).Linear k :=
  haveI := moduleCoevaluationOfEq_additive (Λ := Λ) (j := j) (hj := hj) hL hQ hκ hP hPL hfin
    hproj h
  haveI := moduleCoevaluationOfEq_linear (Λ := Λ) (j := j) (hj := hj) hL hQ hκ hP hPL hfin
    hproj h
  rightAdjoint_linear (moduleCoevaluationAdjunctionOfEq k Q Λ Λc j hj ν₀ L h)

/-! ### The quantum trace on weight spaces -/

variable {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y}
  {Λ₀ : X}

set_option hygiene false in
local notation "Λ₀⁺" => plusWeight RD Λ₀ ν₀
set_option hygiene false in
local notation "pb" => plusBlock (RD := RD) (Λ₀ := Λ₀) (ν₀ := ν₀)

variable (k Q Λ Λc j hj ν₀ L RD Λ₀) in
/-- The blocks of the quantum trace on weight spaces: `RHom(K_β, -)` from the block `β + ν₀`
of `λ⁺` to the block `β` of `λ`. -/
abbrev traceBlock (x : X) (β : WeightBlocks RD Λ₀ x) (γ : WeightBlocks RD Λ₀⁺ x)
    (h : pb β = γ) : (DP γ.1) ⥤ (DA β.1) :=
  moduleCoevaluationRightAdjointOfEq k Q Λ Λc j hj ν₀ L (congrArg Subtype.val h)

/-- **The quantum trace on weight spaces, before its shift** (Webster, arXiv:1309.3796v3,
Definition 7.18, proof of Proposition 7.22): `RHom(K_β, -)` from the block `β + ν₀` to the
block `β` for each block `β` of `λ`, from the weight space at `x` of `λ⁺` (weight
`Λ₀⁺ = Λ₀ + α_{ν₀}`) to that of `λ` (weight `Λ₀`). Route hypotheses (tracked): those of
`CupCap.moduleCapEIso`. -/
def traceApp (x : X) :
    blackWeightSpace Q (plusLabels Λ Λc j hj) RD Λ₀⁺ x ⟶ blackWeightSpace Q Λ RD Λ₀ x :=
  haveI : ∀ β γ h, (traceBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x β γ h).Additive := fun _ _ h =>
    moduleCoevaluationRightAdjointOfEq_additive hL hQ hκ hP hPL hfin hproj
      (congrArg Subtype.val h)
  haveI : ∀ β γ h, (traceBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x β γ h).Linear k := fun _ _ h =>
    moduleCoevaluationRightAdjointOfEq_linear hL hQ hκ hP hPL hfin hproj
      (congrArg Subtype.val h)
  LinearCat.LinFun.of (TwoRep.blockRes pb (traceBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x))

theorem traceApp_obj (x : X) :
    (traceApp hL hQ hκ hP hPL hfin hproj x).obj =
      TwoRep.blockRes pb (traceBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x) := rfl

/-- **`𝕂 ⊣ RHom(K, -)` on weight spaces**: the blockwise adjunctions
`CupCap.moduleCoevaluationAdjunctionOfEq` assembled along `β ↦ β + ν₀`
(`TwoRep.blockAdjunction`). -/
def coevTraceAdjunction (x : X) :
    Bicategory.Adjunction (coevApp (Λ := Λ) (j := j) (hj := hj) hL hQ hκ hP hPL hfin hproj x)
      (traceApp (RD := RD) (Λ₀ := Λ₀) hL hQ hκ hP hPL hfin hproj x) :=
  LinearCat.ofAdjunction k (TwoRep.blockAdjunction pb
    fun _ _ h => moduleCoevaluationAdjunctionOfEq k Q Λ Λc j hj ν₀ L (congrArg Subtype.val h))

/-! ### The quantum trace as generator data between the two Rouquier families -/

section Family

open KL3.Diagram StringDiagrams DoubleDiagram

variable {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hPr : CoverRelsNegligible.{0, 0, 0} Λ C hRq (coverDotCentral Λ C hRq)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)
  {P' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc j hj) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C))) k}
  (hPr' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc j hj) C hRq
    (coverDotCentral (plusLabels Λ Λc j hj) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ + 2)) 0 : I ⊕ Fin (ℓ + 2) → ℤ) P')
  (hwf' : P'.WFDom)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))
  (hν₀ : ∀ i, RD.pair (RD.iY i) (ν₀.map RD.iX).sum = ∑ r : Fin 2, (Λc r i : ℤ))

/-- **The quantum trace `𝕋` as generator data of a strong transformation** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22, using Proposition 7.21): from Webster's derived
action for `λ⁺ = plusLabels Λ Λc j hj` (weight `Λ₀⁺ = Λ₀ + α_{ν₀}`) to that for `λ` (weight
`Λ₀`), with components `traceApp` (`RHom(K, -)` blockwise) and isomorphisms the conjugates of
those of `CupCap.coevTransData` along `coevTraceAdjunction` and the adjunctions of the two
families (`RouqFamily.RouqTransData.rightAdjoint`). Webster's homological shift of `𝕋` is not
included. Route hypotheses (tracked): those of `CupCap.coevTransData`. -/
def traceTransData :
    RouqFamily.RouqTransData
      (blackRouqFamily hPr' hwf' hQ (pair_plusWeight (hj := hj) hΛ₀ hν₀))
      (blackRouqFamily hPr hwf hQ hΛ₀) :=
  (coevTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).rightAdjoint
    (coevTraceAdjunction hL hQ hκ hP hPL hfin hproj)

theorem traceTransData_app (x : X) :
    (traceTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).app x =
      traceApp hL hQ hκ hP hPL hfin hproj x := rfl

/-- **`traceTransData` is compatible with the generating 2-morphisms** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22, from Proposition 7.21):
`RouqFamily.RouqTransData.Compat` for `traceTransData`, from `CupCap.coevTransData_compat` by
`RouqFamily.RouqTransData.Compat.rightAdjoint`. Route hypotheses (tracked): those of
`CupCap.coevTransData`. -/
theorem traceTransData_compat (Sc : KL3.Diagram.CL.CLScalars C k) :
    (traceTransData hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).Compat Sc :=
  (coevTransData_compat hL hQ hκ hP hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀ Sc).rightAdjoint
    _

end Family

end Blocks

end Stendhal.CupCap

end Categorification
