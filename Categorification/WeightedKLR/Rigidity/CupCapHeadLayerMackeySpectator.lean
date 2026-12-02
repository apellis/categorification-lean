/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyWindowCoefficients

/-!
# Balancing the outer Mackey spectator

For Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, apply the second
Mackey decomposition at the start of the window. The outer spectator can first
be tensored with the bottom coefficients over its own parabolic. The other
parabolic acts on this tensor through the bottom coefficients, so the
remaining factor is ordinary KLR induction, to which Khovanov–Lauda I,
arXiv:0803.4121v2, §2.6, Proposition 2.18 applies.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open MulOpposite
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν ν' a b : Multiset I} (q : MackeyQuad ν ν' a b)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR Q a b) N]

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower

local notation "A" => TensorKLR Q q.α q.β
local notation "B" => TensorKLR Q q.γ q.δ
local notation "X" => IndBimod Q q.α q.β
local notation "Y" => IndBimod Q q.γ q.δ
local notation "Z" => BalancedTensor k (QuadAlg Q q) (TensorKLR Q a b) (MackeyBot Q q) N

/-- The spectator induction with all the bottom Mackey coefficients. -/
abbrev MackeySpectatorCoef := Ind Q q.γ q.δ Z

local notation "S" => MackeySpectatorCoef (Q := Q) q N

private def botPrefixAct : A →ₐ[k] Module.End B Z where
  toFun t :=
    { toFun := fun z => (t ⊗ₜ (1 : B) : QuadAlg Q q) • z
      map_add' _ _ := smul_add _ _ _
      map_smul' f z := by
        rw [RingHom.id_apply, botNModuleRight_smul, botNModuleRight_smul, smul_smul, smul_smul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, one_mul, mul_one] }
  map_one' := LinearMap.ext fun z => by
    change ((1 : A) ⊗ₜ (1 : B) : QuadAlg Q q) • z = z
    rw [← Algebra.TensorProduct.one_def, one_smul]
  map_mul' t f := LinearMap.ext fun z => by
    change ((t * f) ⊗ₜ (1 : B) : QuadAlg Q q) • z = (t ⊗ₜ (1 : B) : QuadAlg Q q) •
      ((f ⊗ₜ (1 : B) : QuadAlg Q q) • z)
    rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  map_zero' := LinearMap.ext fun z => by
    change ((0 : A) ⊗ₜ (1 : B) : QuadAlg Q q) • z = 0
    rw [TensorProduct.zero_tmul, zero_smul]
  map_add' t f := LinearMap.ext fun z => by
    change ((t + f) ⊗ₜ (1 : B) : QuadAlg Q q) • z = _ + _
    rw [TensorProduct.add_tmul, add_smul]; rfl
  commutes' c := LinearMap.ext fun z => by
    change (algebraMap k A c ⊗ₜ (1 : B) : QuadAlg Q q) • z = (algebraMap k (Module.End B Z) c) z
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def, smul_assoc, one_smul]
    rfl

/-- The first parabolic acts on the spectator coefficients by `t ⊗ 1` on the bottom. -/
@[instance_reducible]
def mackeySpectatorModule : Module A S :=
  Module.compHom S (BalancedTensor.endAction k (KLRAlgebra k Q (q.γ + q.δ)) Y
    (botPrefixAct (Q := Q) q N)).toRingHom

attribute [local instance] mackeySpectatorModule

theorem mackeySpectator_smul_tmul (t : A) (y : Y) (z : Z) :
    t • (BalancedTensor.tmul y z : S) = BalancedTensor.tmul y ((t ⊗ₜ (1 : B) : QuadAlg Q q) • z) :=
  rfl

/-- Scalar compatibility for applying the ordinary Mackey theorem with spectator input. -/
theorem mackeySpectator_isScalarTower : IsScalarTower k A S where
  smul_assoc c t w := by
    induction w using BalancedTensor.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, hx, hy, smul_add, smul_add]
    | tmul y z =>
      rw [mackeySpectator_smul_tmul, mackeySpectator_smul_tmul, ← TensorProduct.smul_tmul',
        smul_assoc, BalancedTensor.tmul_smul]

attribute [local instance] mackeySpectator_isScalarTower

local notation "M" => MackeyLeftInd Q N q
local notation "P" => Ind Q q.α q.β S

private def joinBil : X →ₗ[k] S →ₗ[k] M where
  toFun := mackeyWindowTensorMap q N
  map_add' x x' := BalancedTensor.ext fun y z => by
    rw [LinearMap.add_apply, mackeyWindowTensorMap_tmul, mackeyWindowTensorMap_tmul, mackeyWindowTensorMap_tmul, ExtTensor.add_tmul,
      map_add, BalancedTensor.add_tmul]
  map_smul' c x := BalancedTensor.ext fun y z => by
    rw [RingHom.id_apply, LinearMap.smul_apply, mackeyWindowTensorMap_tmul, mackeyWindowTensorMap_tmul,
      ← ExtTensor.smul_tmul', map_smul, BalancedTensor.smul_tmul]

private theorem joinBil_balanced (x : X) (t : A) (w : S) :
    joinBil q N (op t • x) w = joinBil q N x (t • w) := by
  induction w using BalancedTensor.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv, smul_add, map_add]
  | tmul y z =>
    change mackeyWindowTensorMap q N (op t • x) _ = mackeyWindowTensorMap q N x _
    rw [mackeySpectator_smul_tmul, mackeyWindowTensorMap_tmul, mackeyWindowTensorMap_tmul, ← BalancedTensor.op_smul_tmul]
    congr 1
    simpa using mackeyTopTensorEquiv_op_smul_tmul q t 1 x y

/-- Balance the spectator first, then the other block. -/
def mackeySpectatorJoin : P →ₗ[k] M :=
  BalancedTensor.lift (joinBil q N) (joinBil_balanced q N)

theorem mackeySpectatorJoin_tmul (x : X) (y : Y) (z : Z) :
    mackeySpectatorJoin q N (BalancedTensor.tmul x (BalancedTensor.tmul y z)) =
      BalancedTensor.tmul (mackeyTopTensorEquiv q (ExtTensor.tmul x y)) z := rfl

private def splitBil : MackeyTop Q q →ₗ[k] Z →ₗ[k] P :=
  ExtTensor.lift (((LinearMap.llcomp k Z S P).comp
    (BalancedTensor.mkBil k _ _ X S)).compl₂ (BalancedTensor.mkBil k _ _ Y Z)) ∘ₗ (mackeyTopTensorEquiv (Q := Q) q).symm.toLinearMap

private theorem splitBil_tmul (x : X) (y : Y) (z : Z) :
    splitBil q N (mackeyTopTensorEquiv q (ExtTensor.tmul x y)) z =
      BalancedTensor.tmul x (BalancedTensor.tmul y z) := by
  simp only [splitBil, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    ExtTensor.lift_tmul]
  rfl

private theorem splitBil_balanced (v : MackeyTop Q q) (d : QuadAlg Q q) (z : Z) :
    splitBil q N (op d • v) z = splitBil q N v (d • z) := by
  induction d using TensorProduct.inductionOn with
  | add d f hd hf => simp only [op_add, add_smul, map_add, LinearMap.add_apply, hd, hf]
  | tmul t f =>
    obtain ⟨w, rfl⟩ := (mackeyTopTensorEquiv q).surjective v
    induction w using ExtTensor.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, smul_add, LinearMap.add_apply, hu, hv]
    | tmul x y =>
      rw [← mackeyTopTensorEquiv_op_smul_tmul, splitBil_tmul, splitBil_tmul,
        BalancedTensor.op_smul_tmul, mackeySpectator_smul_tmul, BalancedTensor.op_smul_tmul,
        botNModuleRight_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private def split : M →ₗ[k] P :=
  BalancedTensor.lift (splitBil q N) (splitBil_balanced q N)

/-- The whole outer Mackey term is the ordinary induction of the spectator coefficients.
This identifies the coefficient for the second restriction in Webster v3, proof of Lemma 7.19. -/
def mackeySpectatorEquiv : P ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap (mackeySpectatorJoin q N) (split q N)
    (by
      apply BalancedTensor.ext
      intro v z
      obtain ⟨w, rfl⟩ := (mackeyTopTensorEquiv q).surjective v
      induction w using ExtTensor.induction_on with
      | zero => simp
      | add u v hu hv =>
        simpa only [map_add, BalancedTensor.add_tmul, LinearMap.id_apply] using congrArg₂ (· + ·) hu hv
      | tmul x y => exact congrArg (mackeySpectatorJoin q N) (splitBil_tmul q N x y z))
    (by
      apply BalancedTensor.ext
      intro x w
      induction w using BalancedTensor.induction_on with
      | zero => simp
      | add u v hu hv =>
        simpa only [BalancedTensor.tmul_add, map_add, LinearMap.id_apply] using congrArg₂ (· + ·) hu hv
      | tmul y z => exact splitBil_tmul q N x y z)

theorem mackeySpectatorEquiv_tmul (x : X) (y : Y) (z : Z) :
    mackeySpectatorEquiv q N (BalancedTensor.tmul x (BalancedTensor.tmul y z)) =
      BalancedTensor.tmul (mackeyTopTensorEquiv q (ExtTensor.tmul x y)) z := rfl


/-- Applying an outer spectator diagram before balancing is linear over the parabolic
of the first block. -/
def mackeySpectatorAct (d : KLRAlgebra k Q (q.γ + q.δ)) : Module.End A S where
  toFun z := d • z
  map_add' := smul_add d
  map_smul' t z := ((BalancedTensor.endAction k (KLRAlgebra k Q (q.γ + q.δ)) Y
    (botPrefixAct (Q := Q) q N) t).map_smul d z).symm

theorem mackeySpectatorAct_apply (d : KLRAlgebra k Q (q.γ + q.δ)) (w : S) :
    mackeySpectatorAct q N d w = d • w := rfl

/-- Under the iterated induction equivalence, the first block algebra acts on the
outer induction and the spectator algebra acts on its coefficients. -/
theorem mackeySpectatorEquiv_smul (c : KLRAlgebra k Q (q.α + q.β))
    (d : KLRAlgebra k Q (q.γ + q.δ)) (v : P) :
    mackeySpectatorEquiv q N (c • BalancedTensor.mapRight (mackeySpectatorAct q N d) v) =
      (castAlg Q q.h₁ c ⊗ₜ castAlg Q q.h₂ d : TensorKLR Q ν ν') • mackeySpectatorEquiv q N v := by
  induction v using BalancedTensor.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add, smul_add, map_add, hv, hw, map_add, smul_add]
  | tmul x w =>
    rw [BalancedTensor.mapRight_tmul, BalancedTensor.smul_tmul']
    induction w using BalancedTensor.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add, BalancedTensor.tmul_add, smul_add, hu, hv]
    | tmul y z =>
      rw [mackeySpectatorAct_apply, BalancedTensor.smul_tmul' d, mackeySpectatorEquiv_tmul, mackeySpectatorEquiv_tmul,
        mackeyTopTensorEquiv_smul_tmul, BalancedTensor.smul_tmul']

/-- The spectator coefficients selected by the suffix loading `t`. -/
abbrev MackeySpectatorFixedCoef (t : Seq (q.γ + q.δ)) :=
  LinearMap.range (mackeySpectatorAct (Q := Q) q N (e t))

private theorem spectatorFixed_retract (t : Seq (q.γ + q.δ)) :
    (mackeySpectatorAct (Q := Q) q N (e t)).rangeRestrict.comp
      (MackeySpectatorFixedCoef (Q := Q) q N t).subtype = LinearMap.id := by
  refine LinearMap.ext fun z => Subtype.ext ?_
  obtain ⟨x, hx⟩ := z.property
  change (e t : KLRAlgebra k Q (q.γ + q.δ)) • z.val = z.val
  rw [← hx]
  rw [mackeySpectatorAct_apply, smul_smul, e_mul_self]

/-- Ordinary induction of the suffix-fixed spectator coefficients into the actual outer term. -/
def mackeySpectatorFixedInclusion (t : Seq (q.γ + q.δ)) :
    Ind Q q.α q.β (MackeySpectatorFixedCoef (Q := Q) q N t) →ₗ[k] M :=
  (mackeySpectatorEquiv q N).toLinearMap.comp
    ((BalancedTensor.mapRight (MackeySpectatorFixedCoef (Q := Q) q N t).subtype).restrictScalars k)

theorem mackeySpectatorFixedInclusion_injective (t : Seq (q.γ + q.δ)) :
    Function.Injective (mackeySpectatorFixedInclusion (Q := Q) q N t) := by
  intro x y hxy
  apply BalancedTensor.mapRight_retract_injective (k := k) («A» := A) («B» := KLRAlgebra k Q (q.α + q.β))
    («M» := X) (spectatorFixed_retract (Q := Q) q N t)
  exact (mackeySpectatorEquiv (Q := Q) q N).injective hxy

/-- The suffix-fixed subspace of the whole outer Mackey term is exactly the induction
of the suffix-fixed spectator coefficients. -/
theorem mem_range_mackeySpectatorFixedInclusion (t : Seq (q.γ + q.δ)) (v : M) :
    v ∈ (mackeySpectatorFixedInclusion (Q := Q) q N t).range ↔
      ((1 : KLRAlgebra k Q ν) ⊗ₜ castAlg Q q.h₂ (e t) : TensorKLR Q ν ν') • v = v := by
  obtain ⟨w, rfl⟩ := (mackeySpectatorEquiv q N).surjective v
  have ht := mackeySpectatorEquiv_smul q N 1 (e t) w
  simp only [map_one (castAlg Q q.h₁), one_smul] at ht
  rw [← ht, (mackeySpectatorEquiv q N).injective.eq_iff]
  change (∃ y, mackeySpectatorEquiv q N (BalancedTensor.mapRight
    (MackeySpectatorFixedCoef (Q := Q) q N t).subtype y) = mackeySpectatorEquiv q N w) ↔ _
  simp only [(mackeySpectatorEquiv q N).injective.eq_iff]
  exact BalancedTensor.mem_range_mapRight_retract (spectatorFixed_retract q N t) w

end Categorification.KLR.KLRAlgebra
