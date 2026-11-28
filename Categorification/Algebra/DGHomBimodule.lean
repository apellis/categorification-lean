/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedTensorComp
import DG.Module.HomTensor


/-!
# The Hom complex of two dg bimodules as a dg bimodule

Let `S`, `R` be rings concentrated in degree `0` and `P`, `X` dg `(S, R)`-bimodules. The Hom
complex `HOM_S(P, X)` of dg-lean (`DG.DGModule.HOM`) is a left dg `R`-module through the right
action of `R` on `P` (`DG.DGModule.HOM.LeftAction`). The right action of `R` on `X` makes it a
right dg `R`-module by postcomposition, `(f • r) (p) = f (p) • r`, so `HOM_S(P, X)` is a dg
`(R, R)`-bimodule (`Categorification.HomBimodule.instDGBimodule`, scoped). The evaluation
`P ⊗_R HOM_S(P, X) → X` (the counit of the `HOM`–`⊗` adjunction,
`DG.TensorProductOver.homEquiv`) is a map of dg `(S, R)`-bimodules
(`Categorification.HomBimodule.evaluation`, `Categorification.HomBimodule.evaluation_op_smul`).

This is the dg Hom-bimodule `RHom_S(P, X)` for `P` K-projective over `S`, used to present the
S-move of B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
proof of Proposition 7.22 (b), by a dg bimodule. The results are generic dg algebra.
-/

open CategoryTheory DG DG.DGModule DG.DGModule.HOM MulOpposite
open scoped DG.DegreeZero

universe u

noncomputable section

namespace Categorification.HomBimodule

variable {S R : Type u} [Ring S] [Ring R]
  {P X : Type u} [AddCommGroup P] [DGAddCommGroup P] [Module S P] [Module Rᵐᵒᵖ P]
  [DGBimodule S R P] [AddCommGroup X] [DGAddCommGroup X] [Module S X] [Module Rᵐᵒᵖ X]
  [DGBimodule S R X]

theorem ring_mem_grading_zero (r : R) : r ∈ grading (M := R) 0 :=
  DegreeZero.mem_grading_iff.mpr (Or.inl rfl)

variable (S X) in
/-- The right action `x ↦ x • r` of `r ∈ R` on a dg `(S, R)`-bimodule, a morphism of left dg
`S`-modules. -/
def opSmulHom (r : R) : X →ᵈᵍ[S] X where
  toFun x := op r • x
  map_add' := smul_add (op r)
  map_smul' s x := (smul_comm s (op r) x).symm
  map_mem' {n x} hx := by simpa using op_smul_mem_grading (ring_mem_grading_zero r) hx
  map_d' x := (d_op_smul_of_d_eq_zero' (DegreeZero.d_apply r) x).symm

@[simp]
theorem opSmulHom_apply (r : R) (x : X) : opSmulHom S X r x = op r • x := rfl

variable (S P X) in
/-- Postcomposition with the right action of `r`, on `HOM_S(P, X)`. -/
def postRightAct (r : R) : HOM S P X →+ HOM S P X :=
  postcompAddHom P (opSmulHom S X r)

omit [Module Rᵐᵒᵖ P] [DGBimodule S R P] in
theorem postRightAct_of (r : R) {n : ℤ} (f : Cochain S P X n) :
    postRightAct S P X r (DirectSum.of _ n f) =
      DirectSum.of _ n ((Cochain.ofHom (opSmulHom S X r)).comp f (add_zero n)) :=
  postcompAddHom_of _ f

omit [Module Rᵐᵒᵖ P] [DGBimodule S R P] in
theorem postRightAct_of_apply (r : R) {n : ℤ} (f : Cochain S P X n) (p : P) :
    ((Cochain.ofHom (opSmulHom S X r)).comp f (add_zero n)) p = op r • f p := rfl

omit [Module Rᵐᵒᵖ P] [DGBimodule S R P] [Module Rᵐᵒᵖ X] [DGBimodule S R X] in
theorem postRightAct_ext {F G : HOM S P X →+ HOM S P X}
    (h : ∀ (n : ℤ) (f : Cochain S P X n), F (DirectSum.of _ n f) = G (DirectSum.of _ n f)) :
    F = G :=
  DirectSum.addHom_ext h

variable (S P X) in
/-- The right action of `R` on `HOM_S(P, X)`, as a ring homomorphism
`Rᵐᵒᵖ →+* End(HOM_S(P, X))`. -/
def postRightActHom : Rᵐᵒᵖ →+* AddMonoid.End (HOM S P X) where
  toFun r := postRightAct S P X r.unop
  map_one' := postRightAct_ext fun n f => by
    rw [postRightAct_of]
    exact congrArg (DirectSum.of _ n) (Cochain.ext fun p => one_smul _ _)
  map_mul' r r' := postRightAct_ext fun n f => by
    change postRightAct S P X (r * r').unop (DirectSum.of _ n f) =
      postRightAct S P X r.unop (postRightAct S P X r'.unop (DirectSum.of _ n f))
    rw [postRightAct_of, postRightAct_of, postRightAct_of]
    refine congrArg (DirectSum.of _ n) (Cochain.ext fun p => ?_)
    change op (r * r').unop • f p = op r.unop • op r'.unop • f p
    rw [op_unop, op_unop, op_unop, mul_smul]
  map_zero' := postRightAct_ext fun n f => by
    rw [postRightAct_of]
    refine (congrArg (DirectSum.of _ n) (Cochain.ext fun p => ?_)).trans (map_zero _)
    exact zero_smul _ _
  map_add' r r' := postRightAct_ext fun n f => by
    change postRightAct S P X (r + r').unop _ =
      postRightAct S P X r.unop _ + postRightAct S P X r'.unop _
    rw [postRightAct_of, postRightAct_of, postRightAct_of, ← map_add]
    refine congrArg (DirectSum.of _ n) (Cochain.ext fun p => ?_)
    change op (r + r').unop • f p = op r.unop • f p + op r'.unop • f p
    rw [MulOpposite.unop_add, MulOpposite.op_add, op_unop, op_unop, add_smul]

/-- The right action of `R` on `HOM_S(P, X)` by postcomposition with the right action on `X`. -/
scoped instance instModuleOp : Module Rᵐᵒᵖ (HOM S P X) :=
  Module.compHom _ (postRightActHom S P X)

omit [Module Rᵐᵒᵖ P] [DGBimodule S R P] in
theorem op_smul_def (r : R) (f : HOM S P X) : op r • f = postRightAct S P X r f := rfl

omit [Module Rᵐᵒᵖ P] [DGBimodule S R P] in
theorem op_smul_of (r : R) {n : ℤ} (f : Cochain S P X n) :
    op r • (DirectSum.of _ n f : HOM S P X) =
      DirectSum.of _ n ((Cochain.ofHom (opSmulHom S X r)).comp f (add_zero n)) :=
  postRightAct_of r f

open DGModule.HOM.LeftAction

scoped instance instDGRightModule : DGRightModule R (HOM S P X) where
  op_smul_mem' {i j r f} hr hf := by
    rcases DegreeZero.mem_grading_iff.mp hr with rfl | rfl
    · rw [add_zero]
      exact (postcompEND P (opSmulHom S X r)).map_mem hf
    · rw [op_zero, zero_smul]
      exact zero_mem _
  d_op_smul' {j f} _ r := by
    rw [DegreeZero.d_apply, op_zero, zero_smul, smul_zero, add_zero]
    exact ((postcompEND P (opSmulHom S X r)).map_d f).symm

scoped instance instSMulCommClass : SMulCommClass R Rᵐᵒᵖ (HOM S P X) where
  smul_comm r r' f :=
    ((postcompEND P (opSmulHom S X r'.unop)).map_smul (DGBimodule.toEND S P r) f).symm

scoped instance instDGBimodule : DGBimodule R R (HOM S P X) :=
  DGBimodule.mk'

/-! ### The evaluation map -/

open TensorProductOver TensorProductOver.RightAction

variable (S R P X) in
/-- **The evaluation** `P ⊗_R HOM_S(P, X) → X`, the counit of the `HOM`–`⊗` adjunction: on
homogeneous elements `p ⊗ f ↦ (-1)^{|p||f|} • f (p)`. -/
def evaluation : TensorProductOver R P (HOM S P X) →ᵈᵍ[S] X :=
  (homEquiv S R P (HOM S P X) X).symm DGModuleHom.id

theorem evaluation_tmul {i j : ℤ} {p : P} (hp : p ∈ grading i) {f : HOM S P X}
    (hf : f ∈ grading j) :
    evaluation S R P X (tmul R p f) = koszulSign (j * i) • f (j + 0) p :=
  homEquiv_symm_apply_tmul _ hp hf

theorem op_smul_eq_lTensor (r : R) (t : TensorProductOver R P (HOM S P X)) :
    op r • t = lTensor S P (LeftAction.postcomp R P (opSmulHom S X r)) t := by
  induction t using TensorProductOver.induction_on with
  | zero => simp
  | add t t' ht ht' => rw [smul_add, map_add, ht, ht']
  | tmul p f => rfl

/-- The evaluation is right `R`-linear: `ev (p ⊗ (f • r)) = ev (p ⊗ f) • r`. -/
theorem evaluation_op_smul (r : R) (t : TensorProductOver R P (HOM S P X)) :
    evaluation S R P X (op r • t) = op r • evaluation S R P X t := by
  have key : (evaluation S R P X).comp (lTensor S P (LeftAction.postcomp R P (opSmulHom S X r))) =
      (opSmulHom S X r).comp (evaluation S R P X) := by
    apply (homEquiv S R P (HOM S P X) X).injective
    rw [homEquiv_comp_lTensor, homEquiv_comp, evaluation, AddEquiv.apply_symm_apply]
    rfl
  rw [op_smul_eq_lTensor]
  exact DFunLike.congr_fun key t

end Categorification.HomBimodule
