/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceTransData
import Categorification.WeightedKLR.RedStrands.BlackRouqFamilyRelabel
import Categorification.WeightedKLR.RedStrands.SingleRedBlackVacuumSMoveCompat
import Categorification.WeightedKLR.RedStrands.SingleRedBlackVacuumCross

/-!
# Proposition 7.22 (b): the S-move as generator data

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b). The S-move is the composite `σ = 𝕋₂ ∘ 𝕂₁` of the coevaluation
functor `𝕂₁` of a cup with labels `Λc` at the slot `j` (from `λ` to `λ⁺ = plusLabels Λ Λc j`)
and the quantum trace `𝕋₂ = RHom(K₂, -)` of a cap with labels `Λc₂` at an adjacent slot `j₂`
(from `plusLabels Λ Λc₂ j₂` back to `λ`). The two intermediate label functions agree
(`hΛ`, for the zigzag `(μ) → (μ, μ*, μ) → (μ)`), as do the intermediate weights `Λ₀ + α_{ν₀}`
(`hw`), but only propositionally; `Stendhal.blackRouqFamilyRelabel` passes between them.

* `Stendhal.sMoveTransData`: `σ` as generator data of a strong transformation of Webster's
  derived action for `λ`, the composite of `CupCap.coevTransData`, the relabelling and
  `CupCap.traceTransData`; `Stendhal.sMoveTransData_compat`: its compatibility with the generating
  2-morphisms, from those of the three factors (`RouqFamily.RouqTransData.Compat.comp`).
* `SingleRed.blackRegularVacuumSMoveIsoIdOfCoevTrace`: for one red strand, Proposition 7.22 (b)
  (`S' ≅ 𝟭` on the block `ν`) for `σ` followed by generator data `Dsh` (see below), with the
  action of the generators on the vacuum discharged by `SingleRed.vacuumSeqHom_generators`.

## The homological shift of `𝕋`

Here `𝕂` carries no shift and `𝕋 = RHom(K, -)` is its right adjoint, also unshifted; Webster's
Definition 7.18 composes `RHom(K, -)` with a homological shift of size `⟨2ρ^∨, μ⟩` (on the dg
side this is the parameter `shift` of `CupCap.quantumTraceFunctor`; the internal grading shift is
invisible in the ungraded derived categories used here; for the printed shift see `ERRATA.md`,
item 15). For the S-move the homological shift matters. Proposition 7.22 (c)
(`SMove.derivedTensorHomology_reflect_coevaluationHead_one_dimensional`) computes the S-move on
the vacuum `T^λ_∅` in its tensor form: `k`, concentrated in the single degree `-|ν|`, where
`|ν| = ⟨2ρ^∨, μ⟩` is the number of black strands of the cap, nonzero unless `μ = 0`. So the
unshifted `σ` sends `T^λ_∅` to a complex concentrated in one degree, which is nonzero when
`μ ≠ 0` (its exact value for the `RHom` form needs the identification of `RHom(K₂, -)` with the
tensor form, not in the library); `σ` is then isomorphic to a nonzero shift, not to the identity,
and the input `eσ` (`σ(T^λ_∅) ≅ T^λ_∅`) of the uniqueness argument fails for the unshifted `σ`.
The shift must be composed with `σ` before Proposition 7.22 (b) applies. The statement below
therefore takes the shift as generator data `Dsh` of a strong transformation of the derived
action for `λ`, with its compatibility `hDsh`, composed after `𝕋₂` as in Definition 7.18. The
intended `Dsh` is the shift functor on each weight space with the canonical isomorphisms
`E_i ⋙ [n] ≅ [n] ⋙ E_i`, `F_i ⋙ [n] ≅ [n] ⋙ F_i`; it is not yet built as generator
data. Its degree is the one forced by `eσ`, so neither Webster's printed sign nor the corrected
shift of `ERRATA.md`, item 15, enters this statement.

## Inputs of `SingleRed.blackRegularVacuumSMoveIsoIdOfCoevTrace`

The route hypotheses of `CupCap.coevTransData` and `CupCap.traceTransData` for both caps,
the route hypothesis `hS` (`SMove.PreservesCoproductsSMove`), the configuration `hΛ`, `hw`,
`hinst` of the S-move, the shift data `Dsh`, `hDsh`, the vacuum value `eσ` (Proposition 7.22 (c)
after the shift), the block identification `hσ`, and the transport `cS` of the derived tensor
products of `SingleRed.blackRegularVacuumSMoveIsoIdOfField` to `S'`.
-/

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Limits KLR KLRAlgebra MulOpposite DG.DegreeZero TwoRep
  QuantumGroup CyclotomicAction KL3.Diagram StringDiagrams DoubleDiagram CupCap
open CategoryTheory.Bicategory

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

open scoped Classical

universe u₁

/-! ### The S-move as generator data -/

section TransData

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc Λc₂ : Fin 2 → I →₀ ℕ}
  {j j₂ : ℕ} {hj : j ≤ ℓ} {hj₂ : j₂ ≤ ℓ} {ν₀ ν₀₂ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  {L₂ : Type} [AddCommGroup L₂] [Module (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [instP : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  [instP₂ : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ)]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L₂] [IsScalarTower k (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hPo : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hL₂ : ∀ (w : Seq (stendhalWeight 2 ν₀₂)) (v : L₂), ¬ IsCapGood ν₀₂ w →
    op (cupMap k Q Λc₂ ν₀₂ (KLRAlgebra.e w)) • v = 0)
  (hκ₂ : ∀ i', IsUnit (cupScalar Q ν₀₂ i')) (hPo₂ : PullOff k Q Λc₂ ν₀₂ L₂)
  (hPL₂ : PullOffLeft k Q Λc₂ ν₀₂ L₂)
  (hfin₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  (hproj₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  {C : CartanDatum I} (hRq : IsRouquierQ C Q)
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {P : Presentation.{0, 0}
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
  {P₂' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C))) k}
  (hPr₂' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc₂ j₂ hj₂) C hRq
    (coverDotCentral (plusLabels Λ Λc₂ j₂ hj₂) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ + 2)) 0 : I ⊕ Fin (ℓ + 2) → ℤ) P₂')
  (hwf₂' : P₂'.WFDom)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))
  (hν₀ : ∀ i, RD.pair (RD.iY i) (ν₀.map RD.iX).sum = ∑ r : Fin 2, (Λc r i : ℤ))
  (hν₀₂ : ∀ i, RD.pair (RD.iY i) (ν₀₂.map RD.iX).sum = ∑ r : Fin 2, (Λc₂ r i : ℤ))
  (hΛ : plusLabels Λ Λc j hj = plusLabels Λ Λc₂ j₂ hj₂)
  (hw : plusWeight RD Λ₀ ν₀ = plusWeight RD Λ₀ ν₀₂) (hinst : HEq instP instP₂)

/-- **The S-move `𝕋₂ ∘ 𝕂₁` as generator data** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b)): the coevaluation functor of the cup `(Λc, j)`
(`CupCap.coevTransData`, from `λ` to `λ⁺`), the identity between the two descriptions of the
intermediate derived action (`Stendhal.blackRouqFamilyRelabel` along `hΛ`, `hw`, `hinst`), and
the unshifted quantum trace of the cap `(Λc₂, j₂)` (`CupCap.traceTransData`, from `λ⁺` back to
`λ`). Webster's homological shift of `𝕋₂` is not included (see the module docstring).
Route hypotheses (tracked): those of `CupCap.coevTransData` for both caps. -/
def sMoveTransData :
    RouqFamily.RouqTransData (blackRouqFamily hPr hwf hQ hΛ₀)
      (blackRouqFamily hPr hwf hQ hΛ₀) :=
  (coevTransData hL hQ hκ hPo hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀).comp
    ((blackRouqFamilyRelabel hQ hPr' hwf' (pair_plusWeight (hj := hj) hΛ₀ hν₀) hPr₂' hwf₂'
        (pair_plusWeight (hj := hj₂) hΛ₀ hν₀₂) hΛ hw hinst).comp
      (traceTransData hL₂ hQ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr hwf hPr₂' hwf₂' hΛ₀ hν₀₂))

/-- **The S-move is compatible with the generating 2-morphisms** (Webster, arXiv:1309.3796v3,
proof of Proposition 7.22, step (b), from Proposition 7.21): `RouqFamily.RouqTransData.Compat`
for `Stendhal.sMoveTransData`, from `CupCap.coevTransData_compat`,
`Stendhal.blackRouqFamilyRelabel_compat` and `CupCap.traceTransData_compat`. Route hypotheses
(tracked): those of `CupCap.coevTransData` for both caps. -/
theorem sMoveTransData_compat (Sc : CL.CLScalars C k) :
    (sMoveTransData hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr hwf hPr'
      hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst).Compat Sc :=
  (coevTransData_compat hL hQ hκ hPo hPL hfin hproj hRq hPr hwf hPr' hwf' hΛ₀ hν₀ Sc).comp
    ((blackRouqFamilyRelabel_compat hQ hPr' hwf' _ hPr₂' hwf₂' _ hΛ hw hinst Sc).comp
      (traceTransData_compat hL₂ hQ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr hwf hPr₂' hwf₂' hΛ₀ hν₀₂
        Sc))

end TransData

/-! ### Proposition 7.22 (b), one red strand -/

namespace SingleRed

open Pseudofunctor.StrongTrans
open scoped DG.DegreeZero

attribute [local instance] dgDerivedTensorSignCommShift

variable {I : Type} {k : Type} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 1 → I →₀ ℕ} {Λc Λc₂ : Fin 2 → I →₀ ℕ}
  {j j₂ : ℕ} {hj : j ≤ 1} {hj₂ : j₂ ≤ 1} {ν₀ ν₀₂ ν : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  {L₂ : Type} [AddCommGroup L₂] [Module (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [instP : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  [instP₂ : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ)]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L₂] [IsScalarTower k (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hPo : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hL₂ : ∀ (w : Seq (stendhalWeight 2 ν₀₂)) (v : L₂), ¬ IsCapGood ν₀₂ w →
    op (cupMap k Q Λc₂ ν₀₂ (KLRAlgebra.e w)) • v = 0)
  (hκ₂ : ∀ i', IsUnit (cupScalar Q ν₀₂ i')) (hPo₂ : PullOff k Q Λc₂ ν₀₂ L₂)
  (hPL₂ : PullOffLeft k Q Λc₂ ν₀₂ L₂)
  (hfin₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  (hproj₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  {C : CartanDatum I} (hRq : IsRouquierQ C Q)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hPr : CoverRelsNegligible.{0, 0, 0} Λ C hRq (coverDotCentral Λ C hRq)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := 1)) 0 :
      I ⊕ Fin 1 → ℤ) P)
  (hwf : P.WFDom)
  {P' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc j hj) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C))) k}
  (hPr' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc j hj) C hRq
    (coverDotCentral (plusLabels Λ Λc j hj) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C)
      (cyclotomicCoverHighest (I := I) (ℓ := 1 + 2)) 0 : I ⊕ Fin (1 + 2) → ℤ) P')
  (hwf' : P'.WFDom)
  {P₂' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C))) k}
  (hPr₂' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc₂ j₂ hj₂) C hRq
    (coverDotCentral (plusLabels Λ Λc₂ j₂ hj₂) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
      (cyclotomicCoverHighest (I := I) (ℓ := 1 + 2)) 0 : I ⊕ Fin (1 + 2) → ℤ) P₂')
  (hwf₂' : P₂'.WFDom)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin 1, (Λ r i : ℤ))
  (hν₀ : ∀ i, RD.pair (RD.iY i) (ν₀.map RD.iX).sum = ∑ r : Fin 2, (Λc r i : ℤ))
  (hν₀₂ : ∀ i, RD.pair (RD.iY i) (ν₀₂.map RD.iX).sum = ∑ r : Fin 2, (Λc₂ r i : ℤ))
  (hΛ : plusLabels Λ Λc j hj = plusLabels Λ Λc₂ j₂ hj₂)
  (hw : plusWeight RD Λ₀ ν₀ = plusWeight RD Λ₀ ν₀₂) (hinst : HEq instP instP₂)

set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ ν

set_option hygiene false in
local notation "𝒟" => DerivedCategory (ModuleCat.{0} Tᵐᵒᵖ)

set_option hygiene false in
local notation "𝒸" => (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ :
  RevBicat (CL.presCL RD k (univScalars hRq RD)).Bicat)

set_option hygiene false in
local notation "𝔖" => sMoveTransData hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂
  hRq hPr hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst

variable (S' : 𝒟 ⥤ 𝒟) [S'.Additive]
  {U : Type} [Ring U] [DG.HasDerivedCategory.{0, 0} U]
  {N₁ N₂ : Type} [AddCommGroup N₁] [DG.DGAddCommGroup N₁] [Module U N₁]
  [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₁] [DG.DGBimodule U Tᵐᵒᵖ N₁] [AddCommGroup N₂] [DG.DGAddCommGroup N₂]
  [Module U N₂] [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₂] [DG.DGBimodule U Tᵐᵒᵖ N₂]
  {T₂ : DG.DerivedCategory.{0} U ⥤ DG.DerivedCategory.{0} Tᵐᵒᵖ}
  (adj : dgDerivedTensor.{0} U Tᵐᵒᵖ N₂ ⊣ T₂)
  (cS : (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁ ⋙ T₂) ⋙ derivedComparison Tᵐᵒᵖ ≅
    derivedComparison Tᵐᵒᵖ ⋙ S')

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, with the S-move built
from the coevaluation and the quantum trace** (intermediate statement): `S' ≅ 𝟭` for the
S-move `σ = 𝕋₂ ∘ 𝕂₁` of `Stendhal.sMoveTransData` (cup `(Λc, j)`, cap `(Λc₂, j₂)`, meeting in
the same labels `λ⁺` and weight by `hΛ`, `hw`, `hinst`), followed by generator data `Dsh` of a
strong transformation of the derived action for `λ` (Webster's homological shift of `𝕋₂`;
see the module docstring: without it `eσ` fails whenever the cap has black strands).
`SingleRed.blackRegularVacuumSMoveIsoIdOfFieldOfCompat` with `D = sMoveTransData ⊚ Dsh`, its
compatibility from `Stendhal.sMoveTransData_compat` and `hDsh`, and `hgen` discharged by
`SingleRed.vacuumSeqHom_generators`.

Remaining inputs: `Dsh`, `hDsh`; `eσ` (`D` fixes the vacuum `T^λ_∅`, the content of
Proposition 7.22 (c) after the shift); `hσ` (`D` acts on the block `ν` by `S'`); `adj`, `cS`
(`S'` is the transport of `N₁ ⊗ᴸ - ⋙ T₂` with `T₂` right adjoint to `N₂ ⊗ᴸ -`), `hN₂`.
Route hypotheses (tracked): `hS` (`SMove.PreservesCoproductsSMove`), those of
`CupCap.coevTransData` for both caps, and `hΛ₀`. -/
def blackRegularVacuumSMoveIsoIdOfCoevTrace [Algebra k U]
    (hN₂ : ∀ m : N₂, m ∈ DG.grading 0)
    (hS : SMove.PreservesCoproductsSMove (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁) T₂)
    (Dsh : RouqFamily.RouqTransData (blackRouqFamily hPr hwf hQ hΛ₀)
      (blackRouqFamily hPr hwf hQ hΛ₀))
    (hDsh : Dsh.Compat (rouquierScalars hRq hQ))
    (eσ : (((𝔖).comp Dsh).app (vacRegion hRq RD Λ₀).as.region).obj.obj
        (blackRegularVacuum Q Λ RD Λ₀) ≅ blackRegularVacuum Q Λ RD Λ₀)
    (hσ : (((𝔖).comp Dsh).app (𝒸).as.region).obj ⋙
        blackBlockEval hPr hwf hΛ₀ hQ 𝒸 ⟨ν, rfl⟩ ≅
      blackBlockEval hPr hwf hΛ₀ hQ 𝒸 ⟨ν, rfl⟩ ⋙ S') :
    S' ≅ 𝟭 _ :=
  blackRegularVacuumSMoveIsoIdOfFieldOfCompat hPr hwf hΛ₀ hQ S' adj cS hN₂ hS ((𝔖).comp Dsh)
    ((sMoveTransData_compat hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr
      hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst _).comp hDsh) eσ hσ
    (vacuumSeqHom_generators hPr hwf hΛ₀ hQ)

end SingleRed

end Categorification.Stendhal
