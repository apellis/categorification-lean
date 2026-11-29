/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedSMoveBlock
import Categorification.Algebra.DGDerivedTensorRegrade
import Categorification.Algebra.DerivedTensorTwist

/-!
# Proposition 7.22 (b): the S-move as a derived tensor product followed by `RHom`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b). The block functor of the S-move with its shift
(`Stendhal.sMoveBlockFunctor`: `𝕂_ν` of the cup, the identification of the two descriptions of
the labels `λ⁺`, `RHom(K_ν, -)` of the cap and `[n]`) is the transport to Mathlib's derived
category of `N₁ ⊗ᴸ - ⋙ T₂` on the derived categories of dg modules, where

* `N₁ = K₁[n]` is the cup bimodule `K^{λ⁺}_λ` (Webster, §7.3, after Lemma 7.17), relabelled
  to the labels of the cap and regraded by `n` (`Stendhal.sMoveCupBimodule`);
* `N₂ = K₂` is the cap bimodule, concentrated in degree `0` (`Stendhal.sMoveCapBimodule`);
* `T₂ = RHom(K₂, -)` is the right adjoint of `N₂ ⊗ᴸ -` (`CupCap.coevaluationRightAdjoint`).

This discharges the inputs `adj`, `cS` and `hN₂` of
`SingleRed.blackRegularVacuumSMoveIsoIdOfCoevTraceShift`.

## Main definitions

* `Categorification.derivedRightTensorComparisonInstIso`:
  the derived tensor product followed by the comparison with Mathlib's derived category does not
  depend on the choice of the derived category of dg modules of the target.
* `Stendhal.tensorProductAlgebraRelabelHom`, `Stendhal.RelabelBimodule`,
  `Stendhal.derivedRightTensorRelabelIso`: relabelling
  a bimodule along an equality of labels and contents is `Stendhal.relabelBlockFunctor`.
* `Stendhal.sMoveCupBimodule`, `Stendhal.sMoveCapBimodule`, `Stendhal.sMoveTraceAdjunction`
  (= `adj`), `Stendhal.sMoveBimoduleIso` (= `cS`).
* `SingleRed.blackRegularVacuumSMoveIsoIdOfBimodule`: Proposition 7.22 (b) for one red strand
  with `adj`, `cS`, `hN₂` discharged.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification

open CategoryTheory DG MulOpposite
open scoped DG.DegreeZero

/-! ### Generic: left twists and the choice of derived category -/

section Instances

open DG.DegreeZero

variable (C D : Type) [Ring C] [Ring D] [DG.HasDerivedCategory.{0, 0} Cᵐᵒᵖ]
  [_root_.HasDerivedCategory.{0} (ModuleCat.{0} Dᵐᵒᵖ)]
  (N : Type) [AddCommGroup N] [Module C N] [Module Dᵐᵒᵖ N] [SMulCommClass C Dᵐᵒᵖ N]

/-- The derived tensor product `- ⊗ᴸ_C N` followed by the comparison with Mathlib's derived
category, for a given derived category `i` of dg modules over `Dᵐᵒᵖ`. -/
abbrev derivedRightTensorComparison (i : DG.HasDerivedCategory.{0, 0} Dᵐᵒᵖ) :
    DG.DerivedCategory.{0} Cᵐᵒᵖ ⥤ _root_.DerivedCategory (ModuleCat.{0} Dᵐᵒᵖ) :=
  letI := i
  derivedRightTensor.{0} C D N ⋙ derivedComparison.{0, 0} Dᵐᵒᵖ

/-- **The derived tensor product followed by the comparison does not depend on the derived
category of the target**: for two choices `i₁`, `i₂` of the derived category of dg modules over
`Dᵐᵒᵖ`, both composites are computed by K-projective resolutions and the homotopy category
(`DG.DegreeZero.QhCompDerivedComparisonIso`). -/
def derivedRightTensorComparisonInstIso (i₁ i₂ : DG.HasDerivedCategory.{0, 0} Dᵐᵒᵖ) :
    derivedRightTensorComparison C D N i₂ ≅ derivedRightTensorComparison C D N i₁ :=
  Functor.isoWhiskerLeft
    ((DG.DerivedCategory.kProjectiveEquivalence.{0} Cᵐᵒᵖ).inverse ⋙
      (DG.HomotopyCategory.subcategoryKProjective Cᵐᵒᵖ).ι ⋙
      DG.HomotopyCategory.tensorFunctor Dᵐᵒᵖ (InDegreeZero (OpBimodule C N)) (B := Cᵐᵒᵖ))
    ((letI := i₂; QhCompDerivedComparisonIso.{0, 0} Dᵐᵒᵖ) ≪≫
      (letI := i₁; QhCompDerivedComparisonIso.{0, 0} Dᵐᵒᵖ).symm)

end Instances

namespace Stendhal

open KLR QuantumGroup DG.DegreeZero

/-! ### Relabelling a bimodule -/

section Relabel

open scoped Classical

variable {I : Type} {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {m : ℕ}
  {Λ₁ Λ₂ : Fin m → I →₀ ℕ}

variable (k Q) in
/-- **The identification of the tensor product algebras of equal labels and contents**, as a
ring map of opposite rings `(T^{Λ₂}_{β₂})ᵒᵖ → (T^{Λ₁}_{β₁})ᵒᵖ`. -/
def tensorProductAlgebraRelabelHom (hΛ : Λ₁ = Λ₂) {β₁ β₂ : Multiset I} (hb : β₁ = β₂) :
    (TensorProductAlgebra k Q Λ₂ β₂)ᵐᵒᵖ →+* (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ := by
  subst hΛ hb
  exact RingHom.id _

variable [inst₁ : ∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ₁ β)ᵐᵒᵖ)]
  [inst₂ : ∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ₂ β)ᵐᵒᵖ)]
  [dinst₁ : ∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ₁ β)ᵐᵒᵖ]
  [dinst₂ : ∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ₂ β)ᵐᵒᵖ]
  {C : Type} [Ring C] [DG.HasDerivedCategory.{0, 0} Cᵐᵒᵖ]

/-- A right `T^{Λ₁}_{β₁}`-module, regarded as a right `T^{Λ₂}_{β₂}`-module along equalities of
labels and contents (`tensorProductAlgebraRelabelHom`); the other actions are unchanged. -/
def RelabelBimodule (k' : Type) [Field k'] (_Q : I → I → MvPolynomial (Fin 2) k')
    {Λ₁' Λ₂' : Fin m → I →₀ ℕ} (_hΛ : Λ₁' = Λ₂') {β₁ β₂ : Multiset I} (_hb : β₁ = β₂)
    (N : Type) : Type :=
  N

namespace RelabelBimodule

variable (hΛ : Λ₁ = Λ₂) {β₁ β₂ : Multiset I} (hb : β₁ = β₂) (N : Type) [AddCommGroup N]
  [Module (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ N]

instance : AddCommGroup (RelabelBimodule k Q hΛ hb N) := inferInstanceAs (AddCommGroup N)

instance : Module (TensorProductAlgebra k Q Λ₂ β₂)ᵐᵒᵖ (RelabelBimodule k Q hΛ hb N) :=
  Module.compHom N (tensorProductAlgebraRelabelHom k Q hΛ hb)

instance {C : Type} [Ring C] [Module C N] : Module C (RelabelBimodule k Q hΛ hb N) :=
  inferInstanceAs (Module C N)

instance {C : Type} [Ring C] [Module C N] [SMulCommClass C (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ N] :
    SMulCommClass C (TensorProductAlgebra k Q Λ₂ β₂)ᵐᵒᵖ (RelabelBimodule k Q hΛ hb N) where
  smul_comm c b x := smul_comm c (tensorProductAlgebraRelabelHom k Q hΛ hb b) (show N from x)

end RelabelBimodule

/-- **Relabelling a bimodule is the relabelling of blocks**: for an equality of labels
`Λ₁ = Λ₂` and of contents `β₁ = β₂` (with matching derived categories, `hinst`), the derived
tensor product with a `(C, T^{Λ₁}_{β₁})`-bimodule `N`, regarded as a `(C, T^{Λ₂}_{β₂})`-bimodule
through `tensorProductAlgebraRelabelHom`, is the derived tensor product with `N` followed by
`relabelBlockFunctor`, on Mathlib's derived categories. -/
def derivedRightTensorRelabelIso (hΛ : Λ₁ = Λ₂) (hinst : HEq inst₁ inst₂) {β₁ β₂ : Multiset I}
    (hb : β₁ = β₂) (N : Type) [AddCommGroup N] [Module C N]
    [Module (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ N]
    [SMulCommClass C (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ N] :
    derivedRightTensor.{0} C (TensorProductAlgebra k Q Λ₂ β₂)
        (RelabelBimodule k Q hΛ hb N) ⋙
        derivedComparison.{0, 0} (TensorProductAlgebra k Q Λ₂ β₂)ᵐᵒᵖ ≅
      derivedRightTensor.{0} C (TensorProductAlgebra k Q Λ₁ β₁) N ⋙
        derivedComparison.{0, 0} (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ ⋙
        relabelBlockFunctor (k := k) (Q := Q) hΛ hinst hb := by
  subst hΛ hb
  cases hinst
  let e : RelabelBimodule k Q (rfl : Λ₁ = Λ₁) (rfl : β₁ = β₁) N ≃ₗ[
      (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ] N :=
    { toFun := fun x => (show N from x)
      invFun := fun y => y
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Functor.isoWhiskerRight (derivedRightTensorIsoOfEquiv e fun _ _ => rfl)
      (derivedComparison.{0, 0} (TensorProductAlgebra k Q Λ₁ β₁)ᵐᵒᵖ) ≪≫
    derivedRightTensorComparisonInstIso C (TensorProductAlgebra k Q Λ₁ β₁) N (dinst₁ β₁)
      (dinst₂ β₁)

end Relabel


/-! ### The S-move bimodules -/

section Bimodule

open CupCap

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

open scoped Classical

variable {I : Type} {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc Λc₂ : Fin 2 → I →₀ ℕ}
  {j j₂ : ℕ} {hj : j ≤ ℓ} {hj₂ : j₂ ≤ ℓ} {ν ν₀ ν₀₂ : Multiset I}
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
  (hΛ : plusLabels Λ Λc j hj = plusLabels Λ Λc₂ j₂ hj₂) (hinst : HEq instP instP₂)
  (hνν : ν₀ = ν₀₂) (n : ℤ)

set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ ν

set_option hygiene false in
local notation "P₂" => TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) (ν + ν₀₂)

variable (L ν) in
/-- **The bimodule `N₁ = K₁[n]` of the S-move**: Webster's cup bimodule `K^{λ⁺}_λ` of the cup
`(Λc, j, ν₀, L)` (`CupCap.CapBimodule`, arXiv:1309.3796v3, §7.3), relabelled to the labels
`λ⁺` of the cap (`RelabelBimodule`, along `hΛ` and `ν + ν₀ = ν + ν₀₂`) and regraded by `n`, as
a dg `((T^{λ⁺})ᵒᵖ, (T^λ)ᵒᵖ)`-bimodule. -/
abbrev sMoveCupBimodule : Type :=
  RegradeBimodule P₂ᵐᵒᵖ Tᵐᵒᵖ n (InDegreeZero (OpBimodule T (RelabelBimodule k Q hΛ
    (congrArg (ν + ·) hνν : ν + ν₀ = ν + ν₀₂) (CapBimodule k Q Λ Λc j hj ν ν₀ L))))

variable (k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂) in
/-- **The bimodule `N₂ = K₂` of the S-move**: Webster's cap bimodule `K^{λ⁺}_λ` of the cap
`(Λc₂, j₂, ν₀₂, L₂)`, concentrated in degree `0`, as a dg `((T^{λ⁺})ᵒᵖ, (T^λ)ᵒᵖ)`-bimodule. -/
abbrev sMoveCapBimodule : Type :=
  InDegreeZero (OpBimodule T (CapBimodule k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂))

variable (k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂) in
/-- **`N₂ ⊗ᴸ - ⊣ RHom(K₂, -)`** (the input `adj`): the coevaluation adjunction of the cap
(`CupCap.coevaluationAdjunction`), with `𝕂 = - ⊗ᴸ K₂` written as the derived tensor product
with the dg bimodule `N₂`. -/
def sMoveTraceAdjunction :
    dgDerivedTensor.{0} P₂ᵐᵒᵖ Tᵐᵒᵖ (sMoveCapBimodule k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂) ⊣
      coevaluationRightAdjoint k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂ :=
  coevaluationAdjunction k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂

/-- **The S-move block functor is `N₁ ⊗ᴸ - ⋙ RHom(K₂, -)`** (the input `cS`; Webster,
arXiv:1309.3796v3, proof of Proposition 7.22 (b)): on dg-lean's derived category of right
`T^λ_ν`-modules, `sMoveCupBimodule ⊗ᴸ - ⋙ RHom(K₂, -)` followed by the comparison with
Mathlib's derived category is the comparison followed by `sMoveBlockFunctor` (`𝕂_ν` of the cup,
relabelling, `RHom(K_ν, -)` of the cap and `[n]`). Ingredients: the regrading of the bimodule is
the shift (`dgDerivedTensorRegradeIso`); `RHom(K₂, -)` commutes with shifts (it is the right
adjoint of a triangulated functor), as does the comparison; relabelling the bimodule is the
relabelling of blocks (`derivedRightTensorRelabelIso`). -/
def sMoveBimoduleIso :
    (dgDerivedTensor.{0} P₂ᵐᵒᵖ Tᵐᵒᵖ (sMoveCupBimodule (Q := Q) ν L hΛ hνν n) ⋙
        coevaluationRightAdjoint k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂) ⋙ derivedComparison Tᵐᵒᵖ ≅
      derivedComparison Tᵐᵒᵖ ⋙ sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν n ν :=
  letI := (coevaluationAdjunction k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂).rightAdjointCommShift ℤ
  let ET := derivedComparisonEquivalence.{0, 0} Tᵐᵒᵖ
  let EP₂ := derivedComparisonEquivalence.{0, 0} P₂ᵐᵒᵖ
  let R₂ := coevaluationRightAdjoint k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂
  let K₁ := coevaluationFunctor.{0, 0} k Q Λ Λc j hj ν ν₀ L
  let hb : ν + ν₀ = ν + ν₀₂ := congrArg (ν + ·) hνν
  let N₁ := RelabelBimodule k Q hΛ hb (CapBimodule k Q Λ Λc j hj ν ν₀ L)
  let K₁' := derivedRightTensor.{0} T P₂ N₁
  let ρ := relabelBlockFunctor (k := k) (Q := Q) hΛ hinst hb
  let cT := derivedComparison.{0, 0} Tᵐᵒᵖ
  let cP₂ := derivedComparison.{0, 0} P₂ᵐᵒᵖ
  let cP₁ := derivedComparison.{0, 0}
    (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀))ᵐᵒᵖ
  let shT := shiftFunctor (DerivedCategory (ModuleCat.{0} Tᵐᵒᵖ)) n
  let shU := shiftFunctor (DG.DerivedCategory.{0} P₂ᵐᵒᵖ) n
  let i₁ : dgDerivedTensor.{0} P₂ᵐᵒᵖ Tᵐᵒᵖ (sMoveCupBimodule (Q := Q) ν L hΛ hνν n) ≅ K₁' ⋙ shU :=
    dgDerivedTensorRegradeBimoduleIso P₂ᵐᵒᵖ Tᵐᵒᵖ n (InDegreeZero (OpBimodule T N₁))
  let i₂ : shU ⋙ R₂ ⋙ cT ≅ R₂ ⋙ cT ⋙ shT :=
    Functor.isoWhiskerRight (R₂.commShiftIso n) cT ≪≫
      Functor.isoWhiskerLeft R₂ (cT.commShiftIso n)
  let i₃ : K₁' ⋙ cP₂ ⋙ EP₂.inverse ≅ K₁ ⋙ cP₁ ⋙ ρ ⋙ EP₂.inverse :=
    Functor.isoWhiskerRight
      (derivedRightTensorRelabelIso (k := k) (Q := Q) hΛ hinst hb
        (CapBimodule k Q Λ Λc j hj ν ν₀ L)) EP₂.inverse
  let i₄ : K₁' ≅ K₁' ⋙ cP₂ ⋙ EP₂.inverse :=
    (Functor.rightUnitor K₁').symm ≪≫ Functor.isoWhiskerLeft K₁' EP₂.unitIso
  let i₅ : K₁ ⋙ cP₁ ⋙ ρ ⋙ EP₂.inverse ⋙ R₂ ⋙ cT ⋙ shT ≅
      cT ⋙ ET.inverse ⋙ K₁ ⋙ cP₁ ⋙ ρ ⋙ EP₂.inverse ⋙ R₂ ⋙ cT ⋙ shT :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight ET.unitIso _
  (Functor.isoWhiskerRight i₁ (R₂ ⋙ cT) ≪≫ Functor.isoWhiskerLeft K₁' i₂ ≪≫
      Functor.isoWhiskerRight (i₄ ≪≫ i₃) (R₂ ⋙ cT ⋙ shT) ≪≫ i₅ :)

end Bimodule

/-! ### Proposition 7.22 (b), one red strand, with the bimodules built -/

namespace SingleRed

open CategoryTheory.Limits CategoryTheory.Bicategory TwoRep CyclotomicAction KL3.Diagram
  StringDiagrams DoubleDiagram KLRAlgebra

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

set_option hygiene false in
local notation "P₂" => TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) (ν + ν₀₂)

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, for the S-move
`[n] ∘ 𝕋₂ ∘ 𝕂₁`** (intermediate statement): the block functor `sMoveBlockFunctor` of the S-move
(`𝕂_ν` of the cup `(Λc, j)`, the identification of the two descriptions of `λ⁺`, `RHom(K_ν, -)`
of the cap `(Λc₂, j₂)` and the shift `[n]`) is isomorphic to the identity.
This is `SingleRed.blackRegularVacuumSMoveIsoIdOfCoevTraceShift` with `U = (T^{λ⁺}_{ν+ν₀})ᵒᵖ`,
`N₁ = sMoveCupBimodule` (the cup bimodule, relabelled and regraded by `n`),
`N₂ = sMoveCapBimodule` (the cap bimodule, in degree `0`, so `hN₂` holds), `T₂ = RHom(K₂, -)`
(`CupCap.coevaluationRightAdjoint`), `adj = sMoveTraceAdjunction` and `cS = sMoveBimoduleIso`.

Remaining input: `eσ` (the S-move with its shift fixes the vacuum `T^λ_∅`, the content of
Proposition 7.22 (c); it determines `n`). Route hypotheses (tracked): `hS`
(`SMove.PreservesCoproductsSMove` for `N₁ ⊗ᴸ -` and `RHom(K₂, -)`), those of
`CupCap.coevTransData` for both caps, and `hΛ₀`. Configuration: `hΛ`, `hw`, `hinst` (the two
descriptions of `λ⁺`), `hνν` (the cup and the cap have the same black content). -/
def blackRegularVacuumSMoveIsoIdOfBimodule
    (hS : SMove.PreservesCoproductsSMove
      (dgDerivedTensor.{0} P₂ᵐᵒᵖ Tᵐᵒᵖ (sMoveCupBimodule (Q := Q) ν L hΛ hνν n))
      (coevaluationRightAdjoint k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂))
    (eσ : (((𝔖).comp (blackShiftTransData hPr hwf hQ hΛ₀ n)).app
        (vacRegion hRq RD Λ₀).as.region).obj.obj (blackRegularVacuum Q Λ RD Λ₀) ≅
      blackRegularVacuum Q Λ RD Λ₀) :
    𝕊' ≅ 𝟭 _ :=
  blackRegularVacuumSMoveIsoIdOfCoevTraceShift hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂
    hfin₂ hproj₂ hRq hPr hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst hνν n
    (sMoveTraceAdjunction k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂)
    (sMoveBimoduleIso (L := L) (L₂ := L₂) hΛ hinst hνν n)
    (fun _ => (InDegreeZero.mem_grading_iff _).mpr (Or.inl rfl)) hS eσ

end SingleRed

end Stendhal

end Categorification
