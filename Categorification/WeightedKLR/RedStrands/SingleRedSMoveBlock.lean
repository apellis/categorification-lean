/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedSMoveTransData
import Categorification.WeightedKLR.RedStrands.BlackRouqShiftTransData

/-!
# Proposition 7.22 (b): the S-move on one block

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b). The S-move `σ = [n] ∘ 𝕋₂ ∘ 𝕂₁` (`Stendhal.sMoveTransData` followed by
the shift `Stendhal.blackShiftTransData n`) is block diagonal when the cup and the cap have the
same black content `ν₀`: on the block `ν` of the weight space of `λ`, it is the composite
`Stendhal.sMoveBlockFunctor` of `𝕂_ν : D(T^λ_ν) ⥤ D(T^{λ⁺}_{ν+ν₀})`, the identification of the
two descriptions of the labels `λ⁺` (`Stendhal.relabelBlockFunctor`), `RHom(K_ν, -)` for the
cap, and `[n]`. This is the input `hσ` of the uniqueness argument
(`Stendhal.sMoveShift_blockIso`).

* `TwoRep.blockSumEvalIso`: a block sum on a block whose fibre is a single block.
* `Stendhal.relabelBlockFunctor`, `Stendhal.blackRouqFamilyRelabel_evalIso`.
* `Stendhal.sMoveBlockFunctor`, `Stendhal.sMoveShift_blockIso`.
* `SingleRed.blackRegularVacuumSMoveIsoIdOfCoevTraceShift`: Proposition 7.22 (b) for one red
  strand with the shift built (`Stendhal.blackShiftTransData`) and `S'` the block functor.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w₁ w₂

section EvalIso

variable {A : Type w₁} {Dd : Type w₂} (s : A → Dd)
  {C : A → Type u₁} [∀ a, Category.{v₁} (C a)] {D : Dd → Type u₂} [∀ d, Category.{v₂} (D d)]
  [∀ d, Finite {a // s a = d}] [∀ d, Preadditive (D d)] [∀ d, HasFiniteBiproducts (D d)]
  (L : ∀ (a : A) (d : Dd), s a = d → C a ⥤ D d)

/-- **A block sum on a block with a single summand**: if `a` is the only block over `s a`, the
component of `blockSum s L` at `s a` is `L` applied to the component at `a`. -/
def blockSumEvalIso (a : A) [Subsingleton {a' // s a' = s a}] :
    blockSum s L ⋙ Pi.eval D (s a) ≅ Pi.eval C a ⋙ L a (s a) rfl :=
  NatIso.ofComponents
    (fun M =>
      { hom := biproduct.π (fun p : {a' // s a' = s a} => (L p.1 (s a) p.2).obj (M p.1))
          ⟨a, rfl⟩
        inv := biproduct.ι (fun p : {a' // s a' = s a} => (L p.1 (s a) p.2).obj (M p.1))
          ⟨a, rfl⟩
        hom_inv_id := biproduct.hom_ext' _ _ fun p => by
          obtain rfl := Subsingleton.elim p ⟨a, rfl⟩
          simp only [biproduct.ι_π_self_assoc]
          erw [Category.comp_id]
        inv_hom_id := biproduct.ι_π_self _ _ })
    (fun {M M'} f =>
      biproduct.map_π (fun p : {a' // s a' = s a} => (L p.1 (s a) p.2).map (f p.1)) ⟨a, rfl⟩)

end EvalIso

end Categorification.TwoRep

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory QuantumGroup KLR TwoRep
  CyclotomicAction KL3.Diagram StringDiagrams DoubleDiagram KLRAlgebra MulOpposite DG.DegreeZero

universe w u₁

/-! ### The relabelling on blocks -/

section Relabel

open scoped Classical

variable {I : Type} {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {C : CartanDatum I} {hQ : IsRouquierQ C Q}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y}
  {m : ℕ} (hsym : KLRSymm Q) {Λ₁ Λ₂ : Fin m → I →₀ ℕ}
  [inst₁ : ∀ β : Multiset I,
    HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ₁ β)ᵐᵒᵖ)]
  [inst₂ : ∀ β : Multiset I,
    HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ₂ β)ᵐᵒᵖ)]

/-- **The identification of the blocks of two equal label functions**: for `Λ₁ = Λ₂`, matching
derived categories (`hinst`) and contents `β₁ = β₂`, the identity of
`D(T^{Λ₁}_{β₁}) = D(T^{Λ₂}_{β₂})`. -/
def relabelBlockFunctor (hΛ : Λ₁ = Λ₂) (hinst : HEq inst₁ inst₂) {β₁ β₂ : Multiset I}
    (hb : β₁ = β₂) :
    DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ) ⥤
      DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ₂ β₂)ᵐᵒᵖ) := by
  subst hΛ hb
  cases hinst
  exact 𝟭 _

instance relabelBlockFunctor_additive (hΛ : Λ₁ = Λ₂) (hinst : HEq inst₁ inst₂)
    {β₁ β₂ : Multiset I} (hb : β₁ = β₂) :
    (relabelBlockFunctor (k := k) (Q := Q) hΛ hinst hb).Additive := by
  subst hΛ hb
  cases hinst
  exact (inferInstance :
    (𝟭 (DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ))).Additive)

variable {Λ₀₁ Λ₀₂ : X}
  {P₁ : Presentation.{0, 0}
    (signature (coordinateDatum Λ₁ C) (redWeight (cyclotomicCoverWeightDatum Λ₁ C))) k}
  (hP₁ : CoverRelsNegligible.{0, 0, w} Λ₁ C hQ (coverDotCentral Λ₁ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ₁ C) (cyclotomicCoverHighest (I := I) (ℓ := m)) 0 :
      I ⊕ Fin m → ℤ) P₁)
  (hwf₁ : P₁.WFDom)
  (hΛ₀₁ : ∀ i, RD.pair (RD.iY i) Λ₀₁ = ∑ r : Fin m, (Λ₁ r i : ℤ))
  {P₂ : Presentation.{0, 0}
    (signature (coordinateDatum Λ₂ C) (redWeight (cyclotomicCoverWeightDatum Λ₂ C))) k}
  (hP₂ : CoverRelsNegligible.{0, 0, w} Λ₂ C hQ (coverDotCentral Λ₂ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ₂ C) (cyclotomicCoverHighest (I := I) (ℓ := m)) 0 :
      I ⊕ Fin m → ℤ) P₂)
  (hwf₂ : P₂.WFDom)
  (hΛ₀₂ : ∀ i, RD.pair (RD.iY i) Λ₀₂ = ∑ r : Fin m, (Λ₂ r i : ℤ))

/-- **`blackRouqFamilyRelabel` on blocks**: the component at a block `b₂` of the relabelling
of a family of objects is `relabelBlockFunctor` applied to its component at the block `b₁` with
the same content. -/
def blackRouqFamilyRelabel_evalIso (hΛ : Λ₁ = Λ₂) (hw : Λ₀₁ = Λ₀₂)
    (hinst : HEq inst₁ inst₂) (x : X) (b₁ : WeightBlocks RD Λ₀₁ x)
    (b₂ : WeightBlocks RD Λ₀₂ x) (hb : b₁.1 = b₂.1) :
    ((blackRouqFamilyRelabel hsym hP₁ hwf₁ hΛ₀₁ hP₂ hwf₂ hΛ₀₂ hΛ hw hinst).app x).obj ⋙
        Pi.eval (fun γ : WeightBlocks RD Λ₀₂ x =>
          DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ₂ γ.1)ᵐᵒᵖ)) b₂ ≅
      Pi.eval (fun γ : WeightBlocks RD Λ₀₁ x =>
          DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ₁ γ.1)ᵐᵒᵖ)) b₁ ⋙
        relabelBlockFunctor hΛ hinst hb := by
  subst hΛ hw
  cases hinst
  obtain rfl : b₁ = b₂ := Subtype.ext hb
  exact Iso.refl _

end Relabel

/-! ### The S-move with its shift on one block -/

section Block

open CupCap

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

open scoped Classical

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
  (hνν : ν₀ = ν₀₂) (n : ℤ)

set_option hygiene false in
local notation "DA" β:max => DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)

set_option hygiene false in
local notation "pb" => plusBlock (RD := RD) (Λ₀ := Λ₀) (ν₀ := ν₀)

set_option hygiene false in
local notation "pb₂" => plusBlock (RD := RD) (Λ₀ := Λ₀) (ν₀ := ν₀₂)

include hνν in
/-- **The S-move with its shift on the block `β`** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b)): `𝕂_β` of the cup, the identification of the two descriptions of
`λ⁺` (`relabelBlockFunctor`, along `hΛ`, `hinst` and `β + ν₀ = β + ν₀₂`), `RHom(K_β, -)` of the
cap and the shift `[n]`. The contents `ν₀` of the cup and `ν₀₂` of the cap agree (`hνν`). -/
def sMoveBlockFunctor (β : Multiset I) : (DA β) ⥤ (DA β) :=
  moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L (rfl : β + ν₀ = β + ν₀) ⋙
    relabelBlockFunctor hΛ hinst (congrArg (β + ·) hνν) ⋙
    moduleCoevaluationRightAdjointOfEq k Q Λ Λc₂ j₂ hj₂ ν₀₂ L₂ (rfl : β + ν₀₂ = β + ν₀₂) ⋙
    derivedShiftOfEq Q Λ n (rfl : β = β)

/-- **The S-move with its shift is block diagonal** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b)): the component at a block `β` of the weight space of `λ` of
`sMoveTransData ⊚ blackShiftTransData n` is `sMoveBlockFunctor` applied to the component at
`β` (`TwoRep.blockSumEvalIso` for `𝕂` and the shift, `blackRouqFamilyRelabel_evalIso`, and the
definition of the quantum trace as a block restriction). Route hypotheses (tracked): those of
`CupCap.coevTransData` for both caps. -/
def sMoveShift_evalIso (x : X) (β : WeightBlocks RD Λ₀ x) :
    (((sMoveTransData hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr hwf hPr'
        hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst).comp
          (blackShiftTransData hPr hwf hQ hΛ₀ n)).app x).obj ⋙
        Pi.eval (fun γ : WeightBlocks RD Λ₀ x => DA γ.1) β ≅
      Pi.eval (fun γ : WeightBlocks RD Λ₀ x => DA γ.1) β ⋙
        sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n β.1 :=
  haveI : ∀ β γ h, (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x β γ h).Additive := fun _ _ h =>
    moduleCoevaluationOfEq_additive hL hQ hκ hPo hPL hfin hproj (congrArg Subtype.val h)
  let Fc := (coevApp (Λ := Λ) (j := j) (hj := hj) (RD := RD) (Λ₀ := Λ₀) hL hQ hκ hPo hPL hfin
    hproj x).obj
  let Fr := ((blackRouqFamilyRelabel hQ hPr' hwf' (pair_plusWeight (hj := hj) hΛ₀ hν₀) hPr₂'
    hwf₂' (pair_plusWeight (hj := hj₂) hΛ₀ hν₀₂) hΛ hw hinst).app x).obj
  let Ft := (traceApp (Λ := Λ) (j := j₂) (hj := hj₂) (RD := RD) (Λ₀ := Λ₀) hL₂ hQ hκ₂ hPo₂
    hPL₂ hfin₂ hproj₂ x).obj
  let Tb := traceBlock k Q Λ Λc₂ j₂ hj₂ ν₀₂ L₂ RD Λ₀ x β (pb₂ β) rfl
  let τ := relabelBlockFunctor (k := k) (Q := Q) hΛ hinst (congrArg (β.1 + ·) hνν)
  let e₁ : Fc ⋙ Fr ⋙ Ft ⋙ Pi.eval (fun γ : WeightBlocks RD Λ₀ x => DA γ.1) β ≅
      Fc ⋙ (Pi.eval _ (pb β) ⋙ τ) ⋙ Tb :=
    Functor.isoWhiskerLeft Fc (Functor.isoWhiskerRight (blackRouqFamilyRelabel_evalIso hQ hPr'
      hwf' (pair_plusWeight (hj := hj) hΛ₀ hν₀) hPr₂' hwf₂' (pair_plusWeight (hj := hj₂) hΛ₀ hν₀₂)
      hΛ hw hinst x (pb β) (pb₂ β) (congrArg (β.1 + ·) hνν)) Tb)
  let e₂ : (Fc ⋙ Pi.eval _ (pb β)) ⋙ τ ⋙ Tb ≅
      (Pi.eval (fun γ : WeightBlocks RD Λ₀ x => DA γ.1) β ⋙
        coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x β (pb β) rfl) ⋙ τ ⋙ Tb :=
    Functor.isoWhiskerRight (blockSumEvalIso pb (coevBlock k Q Λ Λc j hj ν₀ L RD Λ₀ x) β)
      (τ ⋙ Tb)
  (Functor.isoWhiskerLeft (Fc ⋙ Fr ⋙ Ft)
      (blockSumEvalIso (fun a => a) (blackShiftBlock Q Λ RD Λ₀ n x) β) :) ≪≫
    Functor.isoWhiskerRight (e₁ ≪≫ e₂) (blackShiftBlock Q Λ RD Λ₀ n x β β rfl)

include hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ in
/-- `sMoveBlockFunctor` is additive. Route hypotheses (tracked): those of
`CupCap.coevTransData` for both caps. -/
theorem sMoveBlockFunctor_additive (β : Multiset I) :
    (sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n β).Additive :=
  haveI := moduleCoevaluationOfEq_additive (Λ := Λ) (j := j) (hj := hj) hL hQ hκ hPo hPL hfin
    hproj (rfl : β + ν₀ = β + ν₀)
  haveI := moduleCoevaluationRightAdjointOfEq_additive (Λ := Λ) (j := j₂) (hj := hj₂) hL₂ hQ hκ₂
    hPo₂ hPL₂ hfin₂ hproj₂ (rfl : β + ν₀₂ = β + ν₀₂)
  inferInstanceAs (moduleCoevaluationOfEq k Q Λ Λc j hj ν₀ L (rfl : β + ν₀ = β + ν₀) ⋙
    relabelBlockFunctor hΛ hinst (congrArg (β + ·) hνν) ⋙
    moduleCoevaluationRightAdjointOfEq k Q Λ Λc₂ j₂ hj₂ ν₀₂ L₂ (rfl : β + ν₀₂ = β + ν₀₂) ⋙
    derivedShiftOfEq Q Λ n (rfl : β = β)).Additive

end Block

/-! ### Proposition 7.22 (b), one red strand, with the shift built -/

namespace SingleRed

open Pseudofunctor.StrongTrans CupCap
open scoped DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] dgDerivedTensorSignCommShift

open scoped Classical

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
  (hνν : ν₀ = ν₀₂) (n : ℤ)

set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ ν

set_option hygiene false in
local notation "𝒸" => (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ :
  RevBicat (CL.presCL RD k (univScalars hRq RD)).Bicat)

set_option hygiene false in
local notation "𝔖" => sMoveTransData hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂
  hRq hPr hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst

set_option hygiene false in
local notation "𝕊'" => sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n ν

variable {U : Type} [Ring U] [DG.HasDerivedCategory.{0, 0} U]
  {N₁ N₂ : Type} [AddCommGroup N₁] [DG.DGAddCommGroup N₁] [Module U N₁]
  [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₁] [DG.DGBimodule U Tᵐᵒᵖ N₁] [AddCommGroup N₂] [DG.DGAddCommGroup N₂]
  [Module U N₂] [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₂] [DG.DGBimodule U Tᵐᵒᵖ N₂]
  {T₂ : DG.DerivedCategory.{0} U ⥤ DG.DerivedCategory.{0} Tᵐᵒᵖ}
  (adj : dgDerivedTensor.{0} U Tᵐᵒᵖ N₂ ⊣ T₂)
  (cS : (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁ ⋙ T₂) ⋙ derivedComparison Tᵐᵒᵖ ≅
    derivedComparison Tᵐᵒᵖ ⋙ 𝕊')

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, for the S-move
`[n] ∘ 𝕋₂ ∘ 𝕂₁`** (intermediate statement): the block functor `sMoveBlockFunctor` of the
S-move (`𝕂_ν` of the cup `(Λc, j)`, the identification of the two descriptions of `λ⁺`,
`RHom(K_ν, -)` of the cap `(Λc₂, j₂)` and the shift `[n]`) is isomorphic to the identity.
This is `SingleRed.blackRegularVacuumSMoveIsoIdOfCoevTrace` with the shift generator data
`Dsh = Stendhal.blackShiftTransData n` and its compatibility
(`Stendhal.blackShiftTransData_compat`), and with the block identification `hσ` discharged by
`Stendhal.sMoveShift_evalIso`; the cup and the cap have the same black content (`hνν`).

Remaining inputs: `eσ` (the S-move with its shift fixes the vacuum `T^λ_∅`, the content of
Proposition 7.22 (c); it determines `n`), `adj`, `cS` (the block functor is the transport of
`N₁ ⊗ᴸ - ⋙ T₂` with `T₂` right adjoint to `N₂ ⊗ᴸ -`), `hN₂`. Route hypotheses (tracked): `hS`
(`SMove.PreservesCoproductsSMove`), those of `CupCap.coevTransData` for both caps, and `hΛ₀`. -/
def blackRegularVacuumSMoveIsoIdOfCoevTraceShift [Algebra k U]
    (hN₂ : ∀ m : N₂, m ∈ DG.grading 0)
    (hS : SMove.PreservesCoproductsSMove (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁) T₂)
    (eσ : (((𝔖).comp (blackShiftTransData hPr hwf hQ hΛ₀ n)).app
        (vacRegion hRq RD Λ₀).as.region).obj.obj (blackRegularVacuum Q Λ RD Λ₀) ≅
      blackRegularVacuum Q Λ RD Λ₀) :
    𝕊' ≅ 𝟭 _ :=
  haveI := sMoveBlockFunctor_additive hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂
    hΛ hinst hνν n ν
  blackRegularVacuumSMoveIsoIdOfCoevTrace hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂
    hproj₂ hRq hPr hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst 𝕊' adj cS hN₂ hS
    (blackShiftTransData hPr hwf hQ hΛ₀ n)
    (blackShiftTransData_compat hPr hwf hQ hΛ₀ n _) eσ
    (sMoveShift_evalIso hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂ hfin₂ hproj₂ hRq hPr hwf hPr'
      hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst hνν n (𝒸).as.region ⟨ν, rfl⟩)

end SingleRed

end Categorification.Stendhal
