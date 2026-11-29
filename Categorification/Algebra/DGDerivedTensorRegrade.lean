/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DGBimoduleTensorShift
import Categorification.Algebra.DerivedTensorComp

set_option backward.isDefEq.respectTransparency false

/-!
# Derived tensor products with a regraded dg bimodule

Let `A`, `B` be rings concentrated in degree `0` and `X` a dg `(A, B)`-bimodule, in arbitrary
degrees. Regrading `X` by `n` (`DG.Regrade n X`, `(Regrade n X)ᵏ = Xᵏ⁺ⁿ`) shifts the tensor
product: `Regrade n X ⊗_B N ≅ (X ⊗_B N)⟦n⟧`, `x ⊗ m ↦ (-1)^{n |x|} (x ⊗ m)`
(`Categorification.regradeTensorEquiv`, the Koszul sign rule). Hence the derived tensor product
with `Regrade n X` is the derived tensor product with `X` followed by the shift `[n]`
(`Categorification.dgDerivedTensorRegradeIso`).

This is standard homological algebra; it is used to place the homological shift of the quantum
trace of B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Definition 7.18, on the bimodule of the S-move in the proof of Proposition 7.22.

## Main definitions

* `Categorification.regradeTensorEquiv`: `Regrade n X ⊗_B N ≅ (X ⊗_B N)⟦n⟧` as dg `A`-modules.
* `Categorification.tensorFunctorRegradeIso`,
  `Categorification.homotopyTensorFunctorRegradeIso`: the same on dg modules and on homotopy
  categories, naturally in `N`.
* `Categorification.dgDerivedTensorRegradeIso`:
  `Regrade n X ⊗ᴸ_B - ≅ (X ⊗ᴸ_B -) ⋙ [n]`.
* `Categorification.RegradeBimodule`, `Categorification.dgDerivedTensorRegradeBimoduleIso`: the
  same with the actions fixed by the rings (for rings that are opposite rings).
-/

open CategoryTheory
open scoped DG.DegreeZero

noncomputable section

namespace Categorification

open DG DG.TensorProductOver

universe w u

section Module

variable {B : Type u} [Ring B] {M N : Type u} [AddCommGroup M] [DGAddCommGroup M]
  [Module Bᵐᵒᵖ M] [DGRightModule B M] [AddCommGroup N] [DGAddCommGroup N] [Module B N]
  [DGModule B N]

omit [DGRightModule B M] in
theorem regrade_op_smul_mk_of_degreeZero (j : ℤ) (b : B) (m : M) :
    MulOpposite.op b • Regrade.mk j m = Regrade.mk j (MulOpposite.op b • m) := by
  rw [Regrade.op_smul_mk_of_mem (DegreeZero.mem_grading_iff.mpr (Or.inl rfl)), mul_zero,
    koszulSign_zero, one_smul]

/-- The balanced bi-additive map `(x, n) ↦ (-1)^{j |x|} (x ⊗ n)` from `Regrade j M × N` into
the shift. -/
def regradeTensorBil (j : ℤ) : Regrade j M →+ N →+ Shift j (TensorProductOver B M N) :=
  (((TensorProductOver.tmulAddHom B M N).comp
    ((signTwist M j).comp (Regrade.mk j (M := M)).symm.toAddMonoidHom)).compr₂
    (Shift.mk j (M := TensorProductOver B M N)).toAddMonoidHom)

omit [DGAddCommGroup N] [DGModule B N] in
theorem regradeTensorBil_balanced (j : ℤ) (b : B) (x : Regrade j M) (n : N) :
    regradeTensorBil (B := B) j (MulOpposite.op b • x) n =
      regradeTensorBil (B := B) j x (b • n) := by
  obtain ⟨m, rfl⟩ := (Regrade.mk j).surjective x
  change Shift.mk j (tmul B (signTwist M j ((Regrade.mk j).symm
      (MulOpposite.op b • Regrade.mk j m))) n) =
    Shift.mk j (tmul B (signTwist M j m) (b • n))
  rw [regrade_op_smul_mk_of_degreeZero]
  change Shift.mk j (tmul B (signTwist M j (MulOpposite.op b • m)) n) = _
  rw [signTwist_op_smul_of_degreeZero, op_smul_tmul]

/-- The comparison `Regrade j X ⊗_B N → (X ⊗_B N)⟦j⟧`, `x ⊗ n ↦ (-1)^{j |x|} (x ⊗ n)`. -/
def regradeTensorTo (j : ℤ) :
    TensorProductOver B (Regrade j M) N →+ Shift j (TensorProductOver B M N) :=
  lift (regradeTensorBil (B := B) j) (regradeTensorBil_balanced j)

omit [DGAddCommGroup N] [DGModule B N] in
@[simp]
theorem regradeTensorTo_tmul (j : ℤ) (m : M) (n : N) :
    regradeTensorTo j (tmul B (Regrade.mk j m) n) =
      Shift.mk j (tmul B (signTwist M j m) n) := rfl

/-- The inverse comparison, `x ⊗ n ↦ (-1)^{j |x|} (x ⊗ n)`. -/
def regradeTensorFrom (j : ℤ) :
    Shift j (TensorProductOver B M N) →+ TensorProductOver B (Regrade j M) N :=
  (lift ((TensorProductOver.tmulAddHom B (Regrade j M) N).comp
      ((Regrade.mk j (M := M)).toAddMonoidHom.comp (signTwist M j))) (fun b m x => by
    change tmul B (Regrade.mk j (signTwist M j (MulOpposite.op b • m))) x =
      tmul B (Regrade.mk j (signTwist M j m)) (b • x)
    rw [signTwist_op_smul_of_degreeZero, ← regrade_op_smul_mk_of_degreeZero, op_smul_tmul])).comp
    (Shift.unmk j).toAddMonoidHom

omit [DGAddCommGroup N] [DGModule B N] in
theorem regradeTensorFrom_mk_tmul (j : ℤ) (m : M) (n : N) :
    regradeTensorFrom j (Shift.mk j (tmul B m n)) =
      tmul B (Regrade.mk j (signTwist M j m)) n := rfl

/-- `Regrade j X ⊗_B N ≅ (X ⊗_B N)⟦j⟧` on underlying groups. -/
def regradeTensorAddEquiv (j : ℤ) :
    TensorProductOver B (Regrade j M) N ≃+ Shift j (TensorProductOver B M N) := by
  refine { regradeTensorTo j with
    invFun := regradeTensorFrom j
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    change regradeTensorFrom j (regradeTensorTo j x) = x
    have h : (regradeTensorFrom j).comp (regradeTensorTo j) =
        AddMonoidHom.id (TensorProductOver B (Regrade j M) N) := by
      apply addHom_ext
      intro x n
      obtain ⟨m, rfl⟩ := (Regrade.mk j).surjective x
      change tmul B (Regrade.mk j (signTwist M j (signTwist M j m))) n =
        tmul B (Regrade.mk j m) n
      rw [signTwist_signTwist]
    exact DFunLike.congr_fun h x
  · have h : ((regradeTensorTo (B := B) (M := M) (N := N) j).comp
          (regradeTensorFrom j)).comp (Shift.mk j).toAddMonoidHom =
        (Shift.mk j).toAddMonoidHom := by
      apply addHom_ext
      intro m x
      change Shift.mk j (tmul B (signTwist M j (signTwist M j m)) x) = Shift.mk j (tmul B m x)
      rw [signTwist_signTwist]
    intro y
    obtain ⟨x, rfl⟩ := (Shift.mk j).surjective y
    change regradeTensorTo j (regradeTensorFrom j (Shift.mk j x)) = Shift.mk j x
    exact DFunLike.congr_fun h x

end Module

section Equiv

variable {B : Type u} [Ring B] {M N : Type u} [AddCommGroup M] [DGAddCommGroup M]
  [Module Bᵐᵒᵖ M] [AddCommGroup N] [DGAddCommGroup N] [Module B N] [DGModule B N]
  {A : Type u} [Ring A] [Module A M] [DGBimodule A B M]

/-- **Tensoring with a regraded dg bimodule is the shift of the tensor product**:
`Regrade j X ⊗_B N ≅ (X ⊗_B N)⟦j⟧`, `x ⊗ n ↦ (-1)^{j |x|} (x ⊗ n)`, for rings `A`, `B`
concentrated in degree `0`. -/
def regradeTensorEquiv (j : ℤ) :
    TensorProductOver B (Regrade j M) N ≃ᵈᵍ[A] Shift j (TensorProductOver B M N) where
  __ := regradeTensorAddEquiv j
  map_smul' a y := by
    change regradeTensorTo j (a • y) = a • regradeTensorTo j y
    induction y using TensorProductOver.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul x n =>
      obtain ⟨m, rfl⟩ := (Regrade.mk j).surjective x
      apply (Shift.unmk j).injective
      rw [TensorProductOver.smul_tmul, Regrade.smul_mk, regradeTensorTo_tmul,
        regradeTensorTo_tmul, shift_unmk_smul_of_degreeZero, Shift.unmk_mk, Shift.unmk_mk,
        TensorProductOver.smul_tmul, signTwist_smul_of_degreeZero]
  map_mem' := by
    intro k y hy
    change regradeTensorTo j y ∈ grading k
    refine lift_mem _ (regradeTensorBil_balanced (B := B) j) ?_ hy
    intro i l x n hx hn
    obtain ⟨m, rfl⟩ := (Regrade.mk j).surjective x
    rw [Regrade.mem_grading_iff] at hx
    change Shift.mk j (tmul B (signTwist M j m) n) ∈ grading (i + l)
    rw [Shift.mem_grading_iff, show i + l + j = i + j + l by ring]
    exact TensorProductOver.tmul_mem_grading (signTwist_mem j hx) hn
  map_d' y := by
    change regradeTensorTo j (d y) = d (regradeTensorTo j y)
    refine lift_d _ (regradeTensorBil_balanced (B := B) j) ?_ y
    intro i x hx n
    obtain ⟨m, rfl⟩ := (Regrade.mk j).surjective x
    rw [Regrade.mem_grading_iff] at hx
    change d (Shift.mk j (tmul B (signTwist M j m) n)) =
      Shift.mk j (tmul B (signTwist M j (d m)) n) +
        koszulSign i • Shift.mk j (tmul B (signTwist M j m) (d n))
    rw [Shift.d_mk, TensorProductOver.d_tmul_of_mem (signTwist_mem j hx), d_signTwist,
      units_smul_tmul, smul_add, smul_smul, Int.units_mul_self, one_smul, Shift.mk_add,
      smul_smul, ← koszulSign_add, Shift.mk_units_smul,
      show j + (i + j) = i + 2 * j by ring, koszulSign_add,
      koszulSign_even (even_two_mul j), mul_one]

@[simp]
theorem regradeTensorEquiv_tmul (j : ℤ) (m : M) (n : N) :
    regradeTensorEquiv (A := A) j (tmul B (Regrade.mk j m) n) =
      Shift.mk j (tmul B (signTwist M j m) n) := rfl

end Equiv

section Functor

variable (A B : Type u) [Ring A] [Ring B] (M : Type u) [AddCommGroup M] [DGAddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [DGBimodule A B M]

/-- **`Regrade n X ⊗_B - ≅ (X ⊗_B -) ⋙ [n]`** on dg modules (`regradeTensorEquiv`). -/
def tensorFunctorRegradeIso (n : ℤ) :
    DGModuleCat.tensorFunctor A (Regrade n M) (B := B) ≅
      DGModuleCat.tensorFunctor A M (B := B) ⋙ shiftFunctor (DGModuleCat.{u} A) n :=
  NatIso.ofComponents
    (fun X => DGModuleCat.isoOfDGModuleEquiv
      (M := DGModuleCat.of A (TensorProductOver B (Regrade n M) X))
      (N := DGModuleCat.of A (Shift n (TensorProductOver B M X)))
      (regradeTensorEquiv (A := A) n))
    fun {X _} _ => DGModuleCat.tensor_hom_ext (A := A) (M := Regrade n M) (N := X)
      fun _ _ => rfl

/-- **`Regrade n X ⊗_B - ≅ (X ⊗_B -) ⋙ [n]`** on homotopy categories. -/
def homotopyTensorFunctorRegradeIso (n : ℤ) :
    DG.HomotopyCategory.tensorFunctor A (Regrade n M) (B := B) ≅
      DG.HomotopyCategory.tensorFunctor A M (B := B) ⋙
        shiftFunctor (DG.HomotopyCategory.{u} A) n :=
  CategoryTheory.Quotient.natIsoLift _
    (DG.HomotopyCategory.tensorFunctorQuotientIso A (Regrade n M) ≪≫
      Functor.isoWhiskerRight (tensorFunctorRegradeIso A B M n)
        (DG.HomotopyCategory.quotient A) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (DGModuleCat.tensorFunctor A M (B := B))
        ((DG.HomotopyCategory.quotient A).commShiftIso n) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (DG.HomotopyCategory.tensorFunctorQuotientIso A M).symm _ ≪≫
      Functor.associator _ _ _)

variable [DG.HasDerivedCategory.{w, u} A] [DG.HasDerivedCategory.{w, u} B]

/-- **The derived tensor product with a regraded dg bimodule** (rings concentrated in degree
`0`): `Regrade n X ⊗ᴸ_B - ≅ (X ⊗ᴸ_B -) ⋙ [n]`. -/
def dgDerivedTensorRegradeIso (n : ℤ) :
    dgDerivedTensor.{w} A B (Regrade n M) ≅
      dgDerivedTensor.{w} A B M ⋙ shiftFunctor (DG.DerivedCategory.{w, u} A) n :=
  Functor.isoWhiskerLeft (DG.DerivedCategory.kProjectiveEquivalence.{w} B).inverse
    (Functor.isoWhiskerLeft (DG.HomotopyCategory.subcategoryKProjective B).ι
      (Functor.isoWhiskerRight (homotopyTensorFunctorRegradeIso A B M n)
          DG.DerivedCategory.Qh ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (DG.HomotopyCategory.tensorFunctor A M (B := B))
          ((DG.DerivedCategory.Qh (A := A)).commShiftIso n)))

end Functor


/-! ### Regrading with the actions fixed by the rings -/

section Bimodule

variable (A B : Type u) [Ring A] [Ring B] (n : ℤ) (M : Type u) [AddCommGroup M]
  [DGAddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M]

/-- `Regrade n M` as a dg `(A, B)`-bimodule, with the left and right actions fixed by the rings
`A` and `B`. The generic instances of `Regrade` overlap when `A` is itself an opposite ring (the
left action of `A = Cᵐᵒᵖ` could be read as a twisted right action of `C`); this synonym records
the intended ones. -/
def RegradeBimodule (_A _B : Type u) (n : ℤ) (M : Type u) : Type u := Regrade n M

namespace RegradeBimodule

instance : AddCommGroup (RegradeBimodule A B n M) := inferInstanceAs (AddCommGroup (Regrade n M))

instance : DGAddCommGroup (RegradeBimodule A B n M) :=
  inferInstanceAs (DGAddCommGroup (Regrade n M))

instance instModuleLeft : Module A (RegradeBimodule A B n M) :=
  (Regrade.instModule : Module A (Regrade n M))

instance instModuleRight : Module Bᵐᵒᵖ (RegradeBimodule A B n M) :=
  (Regrade.instModuleMulOpposite : Module Bᵐᵒᵖ (Regrade n M))

instance [DGBimodule A B M] : DGBimodule A B (RegradeBimodule A B n M) :=
  Regrade.instDGBimodule

end RegradeBimodule

variable [DGBimodule A B M] [DG.HasDerivedCategory.{w, u} A] [DG.HasDerivedCategory.{w, u} B]

/-- **The derived tensor product with a regraded dg bimodule** (`dgDerivedTensorRegradeIso`,
for `RegradeBimodule`): `M[n] ⊗ᴸ_B - ≅ (M ⊗ᴸ_B -) ⋙ [n]`. -/
def dgDerivedTensorRegradeBimoduleIso :
    dgDerivedTensor.{w} A B (RegradeBimodule A B n M) ≅
      dgDerivedTensor.{w} A B M ⋙ shiftFunctor (DG.DerivedCategory.{w, u} A) n :=
  dgDerivedTensorRegradeIso A B M n

end Bimodule

end Categorification
