/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Induction
import Categorification.Algebra.CornerInducedCoinduced

/-!
# The induced module as a module induced from a corner

Khovanov–Lauda I (arXiv:0803.4121v2), §2.6: the induced module
`Ind N = R(ν + ν') 1_{ν,ν'} ⊗_{R(ν) ⊗ R(ν')} N`. The concatenation `ι = concat` is a non-unital
algebra map `R(ν) ⊗ R(ν') → R(ν + ν')` with `ι(1) = 1_{ν,ν'}` (`concatNonUnitalAlgHom`), and
the bimodule `R(ν + ν') 1_{ν,ν'}` (`IndBimod`) is the corner left ideal `A ι(1)` of
`Categorification.CornerLeftIdeal` with the same right action. So
`Ind N ≃ A ι(1) ⊗_{R(ν) ⊗ R(ν')} N` as `R(ν + ν')`-modules (`indCornerEquiv`), the form in which
the generic statements about modules induced from a corner apply (for instance the base change
of `Categorification.cornerBaseChangeEquiv`, step (B-e) of Claim B in the trace half of
Webster, arXiv:1309.3796v3, proof of Lemma 7.19).

## Main definitions

* `KLR.KLRAlgebra.concatNonUnitalAlgHom`, `KLR.KLRAlgebra.indBimodCornerEquiv`,
  `KLR.KLRAlgebra.indCornerEquiv`.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open MulOpposite

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν ν' : Multiset I}

variable (Q ν ν') in
/-- **The concatenation as a non-unital algebra map** `R(ν) ⊗ R(ν') → R(ν + ν')`. -/
def concatNonUnitalAlgHom : TensorKLR Q ν ν' →ₙₐ[k] KLRAlgebra k Q (ν + ν') where
  toFun := concat Q ν ν'
  map_smul' c t := map_smul (concat Q ν ν') c t
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := concat_mul

theorem concatNonUnitalAlgHom_apply (t : TensorKLR Q ν ν') :
    concatNonUnitalAlgHom Q ν ν' t = concat Q ν ν' t := rfl

theorem mem_cornerLeftIdeal_concat_iff (z : KLRAlgebra k Q (ν + ν')) :
    z ∈ CornerLeftIdeal (concatNonUnitalAlgHom Q ν ν') ↔ z * oneConcat Q ν ν' = z := by
  change z * concat Q ν ν' 1 = z ↔ _
  rw [concat_one]

/-- **`R(ν + ν') 1_{ν,ν'}` is the corner left ideal of the concatenation**, as
`(R(ν + ν'), R(ν) ⊗ R(ν'))`-bimodules (the right actions agree, `indBimodCornerEquiv_op_smul`). -/
def indBimodCornerEquiv :
    IndBimod Q ν ν' ≃ₗ[KLRAlgebra k Q (ν + ν')] CornerLeftIdeal (concatNonUnitalAlgHom Q ν ν') where
  toFun z := ⟨z.1, (mem_cornerLeftIdeal_concat_iff z.1).2 z.2⟩
  invFun z := ⟨z.1, (mem_cornerLeftIdeal_concat_iff z.1).1 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem indBimodCornerEquiv_op_smul (t : TensorKLR Q ν ν') (z : IndBimod Q ν ν') :
    indBimodCornerEquiv (op t • z) = op t • indBimodCornerEquiv z := rfl

theorem indBimodCornerEquiv_symm_op_smul (t : TensorKLR Q ν ν')
    (z : CornerLeftIdeal (concatNonUnitalAlgHom Q ν ν')) :
    indBimodCornerEquiv.symm (op t • z) = op t • indBimodCornerEquiv.symm z := rfl

variable (N : Type) [AddCommGroup N] [Module k N] [Module (TensorKLR Q ν ν') N]

/-- **`Ind N` as a module induced from the corner of the concatenation.** -/
def indCornerEquiv :
    Ind Q ν ν' N ≃ₗ[KLRAlgebra k Q (ν + ν')]
      BalancedTensor k (KLRAlgebra k Q (ν + ν')) (TensorKLR Q ν ν')
        (CornerLeftIdeal (concatNonUnitalAlgHom Q ν ν')) N :=
  LinearEquiv.ofLinearMap
    (BalancedTensor.liftB ((BalancedTensor.mkBil k (KLRAlgebra k Q (ν + ν')) (TensorKLR Q ν ν')
        (CornerLeftIdeal (concatNonUnitalAlgHom Q ν ν')) N).comp
          (indBimodCornerEquiv.toLinearMap.restrictScalars k))
      (fun z t n => by
        change BalancedTensor.tmul (indBimodCornerEquiv (op t • z)) n = _
        rw [indBimodCornerEquiv_op_smul, BalancedTensor.op_smul_tmul]; rfl)
      (fun a z n => by
        change BalancedTensor.tmul (indBimodCornerEquiv (a • z)) n =
          a • BalancedTensor.tmul (indBimodCornerEquiv z) n
        rw [map_smul, BalancedTensor.smul_tmul']))
    (BalancedTensor.liftB ((BalancedTensor.mkBil k (KLRAlgebra k Q (ν + ν')) (TensorKLR Q ν ν')
        (IndBimod Q ν ν') N).comp (indBimodCornerEquiv.symm.toLinearMap.restrictScalars k))
      (fun z t n => by
        change BalancedTensor.tmul (indBimodCornerEquiv.symm (op t • z)) n = _
        rw [indBimodCornerEquiv_symm_op_smul, BalancedTensor.op_smul_tmul]; rfl)
      (fun a z n => by
        change BalancedTensor.tmul (indBimodCornerEquiv.symm (a • z)) n =
          a • BalancedTensor.tmul (indBimodCornerEquiv.symm z) n
        rw [map_smul, BalancedTensor.smul_tmul']))
    (BalancedTensor.extB fun _ _ => rfl) (BalancedTensor.extB fun _ _ => rfl)

theorem indCornerEquiv_tmul (z : IndBimod Q ν ν') (n : N) :
    indCornerEquiv N (BalancedTensor.tmul z n) =
      BalancedTensor.tmul (indBimodCornerEquiv z) n := rfl

end Categorification.KLR.KLRAlgebra
