/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DGDerivedTensorQuasiIso
import Categorification.Algebra.ResolutionAdjunction

set_option backward.isDefEq.respectTransparency false

/-!
# Comparing a composite of dg derived tensor products with a single one

Let `A`, `B`, `C` be rings concentrated in degree `0`, `M` a dg `(A, B)`-bimodule and `N` a dg
`(B, C)`-bimodule, both in arbitrary degrees. The composite `M ⊗ᴸ_B (N ⊗ᴸ_C -)` maps to
`(M ⊗_B N) ⊗ᴸ_C -`: on a K-projective resolution `p X`, the K-projective resolution
`p(N ⊗_C p X) → N ⊗_C p X` tensored with `M`, followed by the associativity
`M ⊗_B (N ⊗_C p X) ≅ (M ⊗_B N) ⊗_C p X` (`Categorification.dgDerivedTensorCompComparison`). It is
compatible with the shifts, for the Koszul-sign shift structures of the dg derived tensor
products (`Categorification.dgDerivedTensorCompComparison_commShift`); the input is that the
associativity of the balanced tensor product commutes with the Koszul-sign shift isomorphisms
(`Categorification.tensorFunctorCompIso_signCommShift`).

No K-projectivity of `N` over `B` is assumed: the comparison is not invertible in general.
Compare `Categorification.dgDerivedTensorCompIso` (an isomorphism for `N` K-projective over `B`).

This is used for the dg Hom-bimodule presentation of the S-move in B. Webster, *Knot invariants
and higher representation theory*, arXiv:1309.3796v3, proof of Proposition 7.22 (b). The results
are generic dg algebra.
-/

open CategoryTheory DG DG.DerivedCategory MulOpposite
open scoped DG.DegreeZero

universe u

noncomputable section

namespace Categorification

attribute [local instance] tensorFunctorSignCommShift homotopyTensorFunctorSignCommShift

section DGLevel

open TensorProductOver TensorProductOver.RightAction

variable {B : Type u} [Ring B]
  {M N : Type u} [AddCommGroup M] [DGAddCommGroup M] [Module Bᵐᵒᵖ M] [DGRightModule B M]
  [AddCommGroup N] [DGAddCommGroup N] [Module B N] [DGModule B N]

/-- The Koszul sign twist of a tensor product is the tensor product of the twists. -/
theorem signTwist_tmul (j : ℤ) (m : M) (n : N) :
    signTwist (TensorProductOver B M N) j (tmul B m n) =
      tmul B (signTwist M j m) (signTwist N j n) := by
  induction m using DG.induction_on with
  | h_zero => simp
  | h_add m m' hm hm' => rw [add_tmul, map_add, hm, hm', map_add, add_tmul]
  | @h_homogeneous i m =>
    induction n using DG.induction_on with
    | h_zero => simp
    | h_add n n' hn hn' => rw [tmul_add, map_add, hn, hn', map_add, tmul_add]
    | @h_homogeneous k n =>
      rw [signTwist_of_mem j (TensorProductOver.tmul_mem_grading m.2 n.2),
        signTwist_of_mem j m.2, signTwist_of_mem j n.2, units_smul_tmul, tmul_units_smul,
        smul_smul, mul_add, koszulSign_add]

end DGLevel

section Comp

open TensorProductOver.RightAction

variable {A B C : Type u} [Ring A] [Ring B] [Ring C]
  (M : Type u) [AddCommGroup M] [DGAddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M]
  [DGBimodule A B M]
  (M' : Type u) [AddCommGroup M'] [DGAddCommGroup M'] [Module C M'] [Module Aᵐᵒᵖ M']
  [DGBimodule C A M']

/-- **Associativity of the dg tensor product commutes with the Koszul-sign shifts**, for dg
bimodules in arbitrary degrees over rings in degree `0`. -/
instance tensorFunctorCompIso_signCommShift :
    NatTrans.CommShift (DGModuleCat.tensorFunctorCompIso (A := A) (B := B) (C := C) M M').hom
      ℤ where
  shift_comm n := by
    ext X : 2
    refine DGModuleCat.tensor_hom_ext₂ M M' fun m' m x => ?_
    exact (congrArg (fun y => (Shift.mk n (TensorProductOver.tmul B y (Shift.unmk n
      (show Shift n X from x))) : Shift n (TensorProductOver B (TensorProductOver A M' M) X)))
      (signTwist_tmul n m' m)).symm

end Comp

section Homotopy

open TensorProductOver.RightAction

variable {A B C : Type u} [Ring A] [Ring B] [Ring C]
  (M : Type u) [AddCommGroup M] [DGAddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M]
  [DGBimodule A B M]
  (N : Type u) [AddCommGroup N] [DGAddCommGroup N] [Module B N] [Module Cᵐᵒᵖ N]
  [DGBimodule B C N]

theorem whiskerLeft_quotient_homotopyTensorFunctorCompIso_dg :
    Functor.whiskerLeft (DG.HomotopyCategory.quotient C)
        (homotopyTensorFunctorCompIso (A := A) (B := B) (C := C) M N).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (DG.HomotopyCategory.tensorFunctorQuotientIso B N).hom
          (DG.HomotopyCategory.tensorFunctor A M) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (DGModuleCat.tensorFunctor B N)
          (DG.HomotopyCategory.tensorFunctorQuotientIso A M).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (DGModuleCat.tensorFunctorCompIso (A := B) (B := C) (C := A)
          N M).hom (DG.HomotopyCategory.quotient A) ≫
        (DG.HomotopyCategory.tensorFunctorQuotientIso A (TensorProductOver B M N)).inv := by
  ext X
  simp [homotopyTensorFunctorCompIso, DG.HomotopyCategory.liftFunctorCompIso,
    DG.HomotopyCategory.liftNatIso, DG.HomotopyCategory.tensorFunctorQuotientIso,
    DG.HomotopyCategory.liftFunctorQuotientIso]
  erw [Quotient.natTransLift_app, Quotient.natTransLift_app]
  simp only [DG.HomotopyCategory.tensorFunctor]
  rfl

/-- **`M ⊗_B (N ⊗_C -) ≅ (M ⊗_B N) ⊗_C -` on homotopy categories commutes with the
Koszul-sign shifts**, for dg bimodules in arbitrary degrees. -/
instance homotopyTensorFunctorCompIso_signCommShift :
    NatTrans.CommShift (homotopyTensorFunctorCompIso (A := A) (B := B) (C := C) M N).hom ℤ := by
  have := homotopyTensorFunctorQuotientIso_signCommShift C N B
  have := homotopyTensorFunctorQuotientIso_signCommShift B M A
  have := homotopyTensorFunctorQuotientIso_signCommShift C (TensorProductOver B M N) A
  have : NatTrans.CommShift (Functor.whiskerLeft (DG.HomotopyCategory.quotient C)
      (homotopyTensorFunctorCompIso (A := A) (B := B) (C := C) M N).hom) ℤ := by
    rw [whiskerLeft_quotient_homotopyTensorFunctorCompIso_dg]
    infer_instance
  exact natTransCommShift_of_whiskerLeft_essSurj (DG.HomotopyCategory.quotient C) _

end Homotopy

section Derived

open TensorProductOver.RightAction

variable {A B C : Type u} [Ring A] [Ring B] [Ring C]
  (M : Type u) [AddCommGroup M] [DGAddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M]
  [DGBimodule A B M]
  (N : Type u) [AddCommGroup N] [DGAddCommGroup N] [Module B N] [Module Cᵐᵒᵖ N]
  [DGBimodule B C N]
  [HasDerivedCategory.{u, u} A] [HasDerivedCategory.{u, u} B] [HasDerivedCategory.{u, u} C]

attribute [local instance] dgDerivedTensorSignCommShift

/-- The step `p(Qh Y) ⟶ Y` of the comparison, inside `Qh ⋙ (M ⊗ᴸ_B -)`. -/
def dgDerivedTensorResolutionStep :
    DG.DerivedCategory.Qh ⋙ dgDerivedTensor.{u} A B M ⟶
      DG.HomotopyCategory.tensorFunctor (B := B) A M ⋙ DG.DerivedCategory.Qh :=
  Functor.whiskerLeft DG.DerivedCategory.Qh
      (Functor.associator (kProjectiveEquivalence.{u} B).inverse
        (DG.HomotopyCategory.subcategoryKProjective B).ι
        (DG.HomotopyCategory.tensorFunctor (B := B) A M ⋙ DG.DerivedCategory.Qh)).inv ≫
    (Functor.associator DG.DerivedCategory.Qh (resolutionFunctor.{u} B)
      (DG.HomotopyCategory.tensorFunctor (B := B) A M ⋙ DG.DerivedCategory.Qh)).inv ≫
    Functor.whiskerRight (resolutionAdjunction.{u} B).counit
      (DG.HomotopyCategory.tensorFunctor (B := B) A M ⋙ DG.DerivedCategory.Qh) ≫
    (Functor.leftUnitor _).hom

instance dgDerivedTensorResolutionStep_commShift :
    NatTrans.CommShift (dgDerivedTensorResolutionStep (A := A) (B := B) M) ℤ := by
  unfold dgDerivedTensorResolutionStep
  infer_instance

/-- The comparison on the homotopy category: `(N ⊗_C -) ⋙ Qh ⋙ (M ⊗ᴸ_B -) ⟶
((M ⊗_B N) ⊗_C -) ⋙ Qh`. -/
def homotopyDGDerivedTensorCompComparison :
    (DG.HomotopyCategory.tensorFunctor (B := C) B N ⋙ DG.DerivedCategory.Qh) ⋙
        dgDerivedTensor.{u} A B M ⟶
      DG.HomotopyCategory.tensorFunctor (B := C) A (TensorProductOver B M N) ⋙
        DG.DerivedCategory.Qh :=
  (Functor.associator (DG.HomotopyCategory.tensorFunctor (B := C) B N)
      DG.DerivedCategory.Qh (dgDerivedTensor.{u} A B M)).hom ≫
    Functor.whiskerLeft (DG.HomotopyCategory.tensorFunctor (B := C) B N)
      (dgDerivedTensorResolutionStep (A := A) (B := B) M) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (homotopyTensorFunctorCompIso (A := A) (B := B) (C := C) M N).hom
      DG.DerivedCategory.Qh

instance homotopyDGDerivedTensorCompComparison_commShift :
    NatTrans.CommShift (homotopyDGDerivedTensorCompComparison (A := A) (B := B) (C := C) M N)
      ℤ := by
  unfold homotopyDGDerivedTensorCompComparison
  infer_instance

/-- **The comparison** `M ⊗ᴸ_B (N ⊗ᴸ_C -) ⟶ (M ⊗_B N) ⊗ᴸ_C -`, by the K-projective resolution
of `N ⊗_C p(-)` and the associativity of the balanced tensor product. -/
def dgDerivedTensorCompComparison :
    dgDerivedTensor.{u} B C N ⋙ dgDerivedTensor.{u} A B M ⟶
      dgDerivedTensor.{u} A C (TensorProductOver B M N) :=
  (Functor.associator (kProjectiveEquivalence.{u} C).inverse
      ((DG.HomotopyCategory.subcategoryKProjective C).ι ⋙
        DG.HomotopyCategory.tensorFunctor (B := C) B N ⋙ DG.DerivedCategory.Qh)
      (dgDerivedTensor.{u} A B M)).hom ≫
    Functor.whiskerLeft (kProjectiveEquivalence.{u} C).inverse
      ((Functor.associator (DG.HomotopyCategory.subcategoryKProjective C).ι
        (DG.HomotopyCategory.tensorFunctor (B := C) B N ⋙ DG.DerivedCategory.Qh)
        (dgDerivedTensor.{u} A B M)).hom ≫
      Functor.whiskerLeft (DG.HomotopyCategory.subcategoryKProjective C).ι
        (homotopyDGDerivedTensorCompComparison (A := A) (B := B) (C := C) M N))

/-- The comparison commutes with the Koszul-sign shifts. -/
instance dgDerivedTensorCompComparison_commShift :
    NatTrans.CommShift (dgDerivedTensorCompComparison (A := A) (B := B) (C := C) M N) ℤ := by
  unfold dgDerivedTensorCompComparison
  infer_instance

end Derived

end Categorification
