/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KSpectator
import DG.Module.TensorProductOver

/-!
# Balancing the outer blocks in the ordinary trace

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19. Balancing the
ordinary spectator bimodule `D ⊠ L` with an outer module `Y` over `D`
gives `Y ⊠ L` over the algebra of the three blocks. The maps send
`(d ⊠ v) ⊗ y` to `(d • y) ⊠ v` and insert `1` in the reverse direction.
-/

noncomputable section

namespace Categorification

open MulOpposite DG
open scoped TensorProduct

variable {k A B C : Type} [Field k] [Ring A] [Ring B] [Ring C]
  [Algebra k A] [Algebra k B] [Algebra k C]

set_option hygiene false in
local notation "D" => A ⊗[k] C
set_option hygiene false in
local notation "E" => A ⊗[k] (B ⊗[k] C)

variable {L : Type} [AddCommGroup L] [Module k L] [Module B L] [IsScalarTower k B L]
variable {Y : Type} [AddCommGroup Y] [Module k Y] [Module D Y] [IsScalarTower k D Y]

set_option hygiene false in
local notation "M" => MidSpect (k := k) D L
set_option hygiene false in
local notation "N" => MidSpect (k := k) Y L

private def midSpectToSpan (y : Y) : M →ₗ[E] N :=
  midSpectMap (LinearMap.toSpanSingleton D Y y)

private theorem midSpectToSpan_pure (d : D) (v : L) (y : Y) :
    midSpectToSpan (A := A) (B := B) (C := C) y (midSpectTmul (k := k) d v) =
      (midSpectTmul (k := k) (d • y) v : N) := rfl

private def midSpectBalanceBilinear : M →+ Y →+ N where
  toFun z :=
    { toFun := fun y => midSpectToSpan (A := A) (B := B) (C := C) y z
      map_zero' := by
        change ((LinearMap.toSpanSingleton D Y 0).restrictScalars k).rTensor L (show D ⊗[k] L from z) = _
        rw [show (LinearMap.toSpanSingleton D Y 0).restrictScalars k = 0 by
              exact LinearMap.ext fun d => smul_zero d,
            LinearMap.rTensor_zero, LinearMap.zero_apply]
        rfl
      map_add' y y' := by
        change ((LinearMap.toSpanSingleton D Y (y + y')).restrictScalars k).rTensor L
          (show D ⊗[k] L from z) =
            ((LinearMap.toSpanSingleton D Y y).restrictScalars k).rTensor L
              (show D ⊗[k] L from z) +
            ((LinearMap.toSpanSingleton D Y y').restrictScalars k).rTensor L
              (show D ⊗[k] L from z)
        rw [show (LinearMap.toSpanSingleton D Y (y + y')).restrictScalars k =
              (LinearMap.toSpanSingleton D Y y).restrictScalars k +
                (LinearMap.toSpanSingleton D Y y').restrictScalars k by
            exact LinearMap.ext fun d => smul_add d y y',
          LinearMap.rTensor_add, LinearMap.add_apply] }
  map_zero' := AddMonoidHom.ext fun y =>
    (midSpectToSpan (A := A) (B := B) (C := C) y).map_zero
  map_add' z z' := AddMonoidHom.ext fun y =>
    (midSpectToSpan (A := A) (B := B) (C := C) y).map_add z z'

variable [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M]

set_option hygiene false in
local notation "P" => DG.TensorProductOver D M Y
set_option hygiene false in
local notation "T" => DG.TensorProductOver.tmul D
set_option hygiene false in
local notation "Span" => midSpectToSpan (A := A) (B := B) (C := C)

private def midSpectBalanceAdd (h : ∀ (a d : D) (v : L),
    op a • (midSpectTmul (k := k) d v : M) = midSpectTmul (k := k) (d * a) v) :
    P →+ N :=
  TensorProductOver.lift (midSpectBalanceBilinear (B := B)) (fun a z y => by
    change Span y (op a • z) = Span (a • y) z
    refine TensorProduct.inductionOn
      (motive := fun z : D ⊗[k] L => Span y (op a • (show M from z)) =
        Span (a • y) (show M from z))
      (show D ⊗[k] L from z) ?_ ?_
    · intro d v
      change Span y (op a • (midSpectTmul (k := k) d v : M)) =
        Span (a • y) (midSpectTmul (k := k) d v)
      rw [h, midSpectToSpan_pure, midSpectToSpan_pure, mul_smul]
    · intro x x' hx hx'
      change Span y (op a • ((show M from x) + (show M from x'))) =
        Span (a • y) ((show M from x) + (show M from x'))
      rw [smul_add, map_add, map_add, hx, hx'])

/-- Contraction of the regular outer block along its balanced tensor. -/
private def midSpectBalance (h : ∀ (a d : D) (v : L),
    op a • (midSpectTmul (k := k) d v : M) = midSpectTmul (k := k) (d * a) v) :
    P →ₗ[E] N where
  __ := midSpectBalanceAdd (B := B) h
  map_smul' e x := by
    let f : P →+ N := midSpectBalanceAdd (B := B) h
    have he : f.comp (DistribSMul.toAddMonoidHom P e) =
        (DistribSMul.toAddMonoidHom N e).comp f := by
      apply TensorProductOver.addHom_ext
      intro z y
      change f (e • T z y) = e • f (T z y)
      rw [TensorProductOver.smul_tmul]
      exact (Span y).map_smul e z
    exact DFunLike.congr_fun he x

set_option hygiene false in
local notation "u" v:max => (midSpectTmul (k := k) (1 : D) v : M)

private def midSpectExpansionBilinear : Y →+ L →+ P where
  toFun y :=
    { toFun := fun v => T (u v) y
      map_zero' := by
        have hz : u (0 : L) = 0 := TensorProduct.tmul_zero _ _
        change T (u (0 : L)) y = 0
        rw [hz, TensorProductOver.zero_tmul]
      map_add' v v' := by
        have ha : u (v + v') = u v + u v' := TensorProduct.tmul_add _ _ _
        change T (u (v + v')) y = T (u v) y + T (u v') y
        rw [ha, TensorProductOver.add_tmul] }
  map_zero' := AddMonoidHom.ext fun v => TensorProductOver.tmul_zero (u v)
  map_add' y y' := AddMonoidHom.ext fun v => TensorProductOver.tmul_add (u v) y y'

private def midSpectExpand (h : ∀ (a d : D) (v : L),
    op a • (midSpectTmul (k := k) d v : M) = midSpectTmul (k := k) (d * a) v) :
    N →+ P :=
  TensorProduct.liftAddHom midSpectExpansionBilinear (fun c y v => by
    change T (u v) (c • y) = T (u (c • v)) y
    calc
      _ = T (op (algebraMap k D c) • u v) y := by
        rw [TensorProductOver.op_smul_tmul, algebraMap_smul]
      _ = T (midSpectTmul (k := k) (algebraMap k D c) v) y := by rw [h, one_mul]
      _ = _ := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact congrArg (fun z : M => T z y) (TensorProduct.smul_tmul c (1 : D) v))

private theorem midSpectBalance_pure (h : ∀ (a d : D) (v : L),
    op a • (midSpectTmul (k := k) d v : M) = midSpectTmul (k := k) (d * a) v)
    (d : D) (v : L) (y : Y) :
    midSpectBalance (B := B) h (T (midSpectTmul (k := k) d v) y) =
      (midSpectTmul (k := k) (d • y) v : N) := rfl

private theorem midSpectExpand_pure (h : ∀ (a d : D) (v : L),
    op a • (midSpectTmul (k := k) d v : M) = midSpectTmul (k := k) (d * a) v)
    (v : L) (y : Y) :
    midSpectExpand h (midSpectTmul (k := k) y v) = T (u v) y := rfl

/-- Balancing the regular outer factor gives the same three-block spectator module
with the new outer coefficient. -/
def midSpectBalanceEquiv (h : ∀ (a d : D) (v : L),
    op a • (midSpectTmul (k := k) d v : M) = midSpectTmul (k := k) (d * a) v) :
    P ≃ₗ[E] N := by
  let f := midSpectBalance (B := B) (Y := Y) h
  let g := midSpectExpand (Y := Y) h
  have hR (z : N) : f (g z) = z := by
    refine TensorProduct.inductionOn
      (motive := fun z : Y ⊗[k] L => f (g (show N from z)) = (show N from z))
      (show Y ⊗[k] L from z) ?_ ?_
    · intro y v
      change midSpectBalance (B := B) h (midSpectExpand h (midSpectTmul (k := k) y v)) =
        midSpectTmul (k := k) y v
      rw [midSpectExpand_pure, midSpectBalance_pure, one_smul]
    · intro x x' hx hx'
      change f (g ((show N from x) + (show N from x'))) = _
      rw [map_add, map_add, hx, hx']
      rfl
  have hL : g.comp f.toAddMonoidHom = AddMonoidHom.id P := by
    apply TensorProductOver.addHom_ext
    intro z y
    change g (f (T z y)) = T z y
    refine TensorProduct.inductionOn
      (motive := fun z : D ⊗[k] L => g (f (T (show M from z) y)) = T (show M from z) y)
      (show D ⊗[k] L from z) ?_ ?_
    · intro d v
      change midSpectExpand h (midSpectBalance (B := B) h (T (midSpectTmul (k := k) d v) y)) =
        T (midSpectTmul (k := k) d v) y
      rw [midSpectBalance_pure, midSpectExpand_pure, ← TensorProductOver.op_smul_tmul, h, one_mul]
    · intro x x' hx hx'
      change g (f (T ((show M from x) + (show M from x')) y)) =
        T ((show M from x) + (show M from x')) y
      rw [TensorProductOver.add_tmul, map_add, map_add, hx, hx']
  exact LinearEquiv.ofBijective f (Function.bijective_iff_has_inverse.mpr
    ⟨g, fun z => DFunLike.congr_fun hL z, hR⟩)

/-- The balanced identification applies the outer coefficient to the new module. -/
theorem midSpectBalanceEquiv_tmul (h : ∀ (a d : D) (v : L),
    op a • (midSpectTmul (k := k) d v : M) = midSpectTmul (k := k) (d * a) v)
    (d : D) (v : L) (y : Y) :
    midSpectBalanceEquiv (B := B) h (T (midSpectTmul (k := k) d v) y) =
      (midSpectTmul (k := k) (d • y) v : N) := rfl

end Categorification
