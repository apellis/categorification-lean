/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyTop
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutTopOneCorner
import Categorification.Algebra.BalancedTensorEndAction

/-!
# Window induction with the bottom Mackey coefficients

In the trace half of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the second
Mackey restriction cuts at the start of the window. In each Mackey term its
two top induction factors face the prefix and the window. After tensoring with
the bottom coefficients, the right-module shuffle basis of the prefix
(Khovanov–Lauda I, arXiv:0803.4121v2, §2.6, Propositions 2.16 and 2.18) leaves
one copy of window induction for each prefix shuffle. The prefix loading on each
copy acts on the bottom coefficients through the shuffled concatenation idempotent.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open Equiv TypeA MulOpposite
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {p W a b : Multiset I} (r : MackeyQuad p W a b)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR Q a b) N]

attribute [local instance] botNModuleRight

local notation "BotN" => BalancedTensor k (QuadAlg Q r) (TensorKLR Q a b) (MackeyBot Q r) N
local notation "J" => Ind Q r.γ r.δ BotN
local notation "Sh" => Shuffle (Seq.card_add' r.α r.β)

private theorem top_right_prefix (x : IndBimod Q r.α r.β) (y : IndBimod Q r.γ r.δ)
    (t : TensorKLR Q r.α r.β) :
    mackeyTopTensorEquiv r (ExtTensor.tmul (op t • x) y) =
      op (t ⊗ₜ (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) •
        mackeyTopTensorEquiv r (ExtTensor.tmul x y) := by
  simpa using mackeyTopTensorEquiv_op_smul_tmul r t 1 x y

private theorem top_right_window (x : IndBimod Q r.α r.β) (y : IndBimod Q r.γ r.δ)
    (t : TensorKLR Q r.γ r.δ) :
    mackeyTopTensorEquiv r (ExtTensor.tmul x (op t • y)) =
      op ((1 : TensorKLR Q r.α r.β) ⊗ₜ t : QuadAlg Q r) •
        mackeyTopTensorEquiv r (ExtTensor.tmul x y) := by
  simpa using mackeyTopTensorEquiv_op_smul_tmul r 1 t x y

/-- Balance the window induction against the bottom with a given vector in the first
induction bimodule. -/
def mackeyWindowTensorMap (x : IndBimod Q r.α r.β) : J →ₗ[k] MackeyLeftInd Q N r :=
  BalancedTensor.lift
    (BalancedTensor.mkBil k _ _ _ _ ∘ₗ (mackeyTopTensorEquiv (Q := Q) r).toLinearMap ∘ₗ
      TensorProduct.mk k _ _ x) (fun y t z => by
        change BalancedTensor.tmul (mackeyTopTensorEquiv r (ExtTensor.tmul x
            (op t • y))) z = BalancedTensor.tmul _ (t • z)
        rw [top_right_window, BalancedTensor.op_smul_tmul]; rfl)

theorem mackeyWindowTensorMap_tmul (x : IndBimod Q r.α r.β) (y : IndBimod Q r.γ r.δ) (z : BotN) :
    mackeyWindowTensorMap r N x (BalancedTensor.tmul y z) =
      BalancedTensor.tmul (mackeyTopTensorEquiv r (ExtTensor.tmul x y)) z := rfl

/-- The window induction map for a prefix shuffle, with coefficients
`MackeyBot r ⊗ N`. -/
def mackeyWindowShuffleMap (u : Sh) : J →ₗ[k] MackeyLeftInd Q N r :=
  mackeyWindowTensorMap r N (hatWRevSub u)

theorem mackeyWindowShuffleMap_tmul (u : Sh) (y : IndBimod Q r.γ r.δ) (z : BotN) :
    mackeyWindowShuffleMap r N u (BalancedTensor.tmul y z) =
      BalancedTensor.tmul (mackeyTopTensorEquiv r (ExtTensor.tmul (hatWRevSub u) y)) z := rfl

/-- Each shuffle copy carries the usual left window action. -/
theorem mackeyWindowShuffleMap_smul (u : Sh) (d : KLRAlgebra k Q (r.γ + r.δ)) (w : J) :
    mackeyWindowShuffleMap r N u (d • w) =
      ((1 : KLRAlgebra k Q p) ⊗ₜ castAlg Q r.h₂ d : TensorKLR Q p W) •
        mackeyWindowShuffleMap r N u w := by
  induction w using BalancedTensor.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul y z =>
    rw [BalancedTensor.smul_tmul', mackeyWindowShuffleMap_tmul, mackeyWindowShuffleMap_tmul,
      BalancedTensor.smul_tmul']
    congr 1
    simpa using mackeyTopTensorEquiv_smul_tmul r 1 d (hatWRevSub u) y

/-- In prefix shuffle `u`, the fixed loading `s` passes to the bottom coefficients as
`1_{u s} ⊗ 1`. -/
theorem mackeyWindowShuffleMap_loading (s : Seq (r.α + r.β)) (u : Sh)
    (y : IndBimod Q r.γ r.δ) (z : BotN) :
    (castAlg Q r.h₁ (e s) ⊗ₜ (1 : KLRAlgebra k Q W) : TensorKLR Q p W) •
        mackeyWindowShuffleMap r N u (BalancedTensor.tmul y z) =
      mackeyWindowShuffleMap r N u (BalancedTensor.tmul y
        ((concatIdem (Q := Q) (ν := r.α) (ν' := r.β) (u.1 • s) ⊗ₜ
          (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z)) := by
  rw [mackeyWindowShuffleMap_tmul, BalancedTensor.smul_tmul', mackeyWindowShuffleMap_tmul,
    ← BalancedTensor.op_smul_tmul, ← top_right_prefix]
  have hx : (e s : KLRAlgebra k Q (r.α + r.β)) • (hatWRevSub u : IndBimod Q r.α r.β) =
      op (concatIdem (Q := Q) (ν := r.α) (ν' := r.β) (u.1 • s)) • hatWRevSub u := by
    apply Subtype.ext
    exact e_mul_hatWRevOf shufWord shufWord_spec s u
  congr 1
  simpa [hx] using (mackeyTopTensorEquiv_smul_tmul r (e s) 1 (hatWRevSub u) y).symm

variable (hsym : KLRSymm Q)

private def shuffleCoord (u : Sh) : IndBimod Q r.α r.β →ₗ[k] TensorKLR Q r.α r.β :=
  Finsupp.lapply u ∘ₗ (rightFreeEquiv r.α r.β hsym).symm.toLinearMap

private theorem shuffleCoord_op_smul (u : Sh) (x : IndBimod Q r.α r.β)
    (t : TensorKLR Q r.α r.β) :
    shuffleCoord r hsym u (op t • x) = shuffleCoord r hsym u x * t := by
  change (rightFreeEquivOf _ _ shufWord hsym shufWord_spec).symm (op t • x) u = _
  rw [rightFreeEquivOf_symm_op_smul, Finsupp.mapRange_apply]
  rfl

private def coordBil (u : Sh) : MackeyTop Q r →ₗ[k] BotN →ₗ[k] J :=
  ExtTensor.lift ((topOneIndCoordBil r N).comp (shuffleCoord r hsym u)) ∘ₗ (mackeyTopTensorEquiv (Q := Q) r).symm.toLinearMap

private theorem coordBil_tmul (u : Sh) (x : IndBimod Q r.α r.β)
    (y : IndBimod Q r.γ r.δ) (z : BotN) :
    coordBil r N hsym u (mackeyTopTensorEquiv r (ExtTensor.tmul x y)) z =
      BalancedTensor.tmul y ((shuffleCoord r hsym u x ⊗ₜ
        (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z) := by
  simp only [coordBil, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private theorem coordBil_balanced (u : Sh) (x : MackeyTop Q r) (t : QuadAlg Q r) (z : BotN) :
    coordBil r N hsym u (op t • x) z = coordBil r N hsym u x (t • z) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [op_add, add_smul, map_add, LinearMap.add_apply, ht, ht']
  | tmul d f =>
    obtain ⟨w, rfl⟩ := (mackeyTopTensorEquiv r).surjective x
    induction w using ExtTensor.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, LinearMap.add_apply, hx, hy]
    | tmul x y =>
      rw [← mackeyTopTensorEquiv_op_smul_tmul, coordBil_tmul, coordBil_tmul,
        shuffleCoord_op_smul, BalancedTensor.op_smul_tmul, botNModuleRight_smul,
        smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul]

/-- Project the Mackey term with coefficients onto the indicated window-induced copy. -/
def mackeyWindowShuffleCoord (u : Sh) : MackeyLeftInd Q N r →ₗ[k] J :=
  BalancedTensor.lift (coordBil r N hsym u) (coordBil_balanced r N hsym u)

open Classical in
theorem mackeyWindowShuffleCoord_map (u v : Sh) (w : J) :
    mackeyWindowShuffleCoord r N hsym u (mackeyWindowShuffleMap r N v w) =
      if u = v then w else 0 := by
  induction w using BalancedTensor.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; split <;> simp
  | tmul y z =>
    rw [mackeyWindowShuffleMap_tmul, mackeyWindowShuffleCoord, BalancedTensor.lift_tmul,
      coordBil_tmul]
    have hc : shuffleCoord r hsym u (hatWRevSub v) = Finsupp.single v 1 u := by
      change (rightFreeEquivOf _ _ _ hsym shufWord_spec).symm (hatWRevSubOf shufWord v) u = _
      rw [← rightFreeEquivOf_single_one (hsym := hsym) shufWord_spec, LinearEquiv.symm_apply_apply]
    by_cases h : u = v
    · subst u
      rw [hc, Finsupp.single_eq_same, ← Algebra.TensorProduct.one_def, one_smul, ite_eq_left rfl]
    · rw [hc, Finsupp.single_eq_of_ne h, TensorProduct.zero_tmul, zero_smul,
        BalancedTensor.tmul_zero, ite_eq_right h]

open Classical in
private def assemble : (Sh → J) →ₗ[k] MackeyLeftInd Q N r :=
  ∑ u, (mackeyWindowShuffleMap (Q := Q) r N u).comp (LinearMap.proj u)

open Classical in
private theorem assemble_single (u : Sh) (w : J) :
    assemble r N (Pi.single u w) = mackeyWindowShuffleMap r N u w := by
  rw [assemble, LinearMap.sum_apply, Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

include hsym in
private theorem assemble_surjective : Function.Surjective (assemble (Q := Q) r N) := by
  classical
  intro m
  change m ∈ LinearMap.range (assemble r N)
  induction m using BalancedTensor.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul top z =>
    obtain ⟨w, rfl⟩ := (mackeyTopTensorEquiv r).surjective top
    induction w using ExtTensor.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, BalancedTensor.add_tmul]; exact add_mem hx hy
    | tmul x y =>
      obtain ⟨f, rfl⟩ := (rightFreeEquiv r.α r.β hsym).surjective x
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add x x' hx hx' =>
        rw [map_add, ExtTensor.add_tmul, map_add, BalancedTensor.add_tmul]
        exact add_mem hx hx'
      | single u t =>
        have hx : rightFreeEquiv r.α r.β hsym (Finsupp.single u t) = op t • hatWRevSub u := by
          apply Subtype.ext
          exact rightFreeMapOf_single shufWord u t
        rw [hx, top_right_prefix, BalancedTensor.op_smul_tmul]
        exact ⟨_, assemble_single r N u (BalancedTensor.tmul y
          ((t ⊗ₜ (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z))⟩

open Classical in
private theorem coord_assemble (u : Sh) (w : Sh → J) :
    mackeyWindowShuffleCoord r N hsym u (assemble r N w) = w u := by
  simp [assemble, LinearMap.sum_apply, mackeyWindowShuffleCoord_map]

/-- Each prefix shuffle gives one window-induced copy with the actual bottom coefficients,
and the copies exhaust the Mackey term. This applies to an inner datum of the second
restriction in Webster v3, §7.3, proof of Lemma 7.19, by Khovanov–Lauda I v2, Prop. 2.16. -/
def mackeyWindowShuffleEquiv : (Sh → J) ≃ₗ[k] MackeyLeftInd Q N r :=
  LinearEquiv.ofBijective (assemble r N) ⟨by
    intro x y h
    funext u
    simpa only [coord_assemble] using congrArg (mackeyWindowShuffleCoord r N hsym u) h,
    assemble_surjective r N hsym⟩

open Classical in
theorem mackeyWindowShuffleEquiv_single (u : Sh) (w : J) :
    mackeyWindowShuffleEquiv r N hsym (Pi.single u w) = mackeyWindowShuffleMap r N u w :=
  assemble_single r N u w

attribute [local instance] botNModuleRight_isScalarTower

/-- In shuffle `u`, the prefix loading acts on `MackeyBot r ⊗ N` by a window-factor
linear projector. -/
def mackeyWindowPrefixProj (s : Seq (r.α + r.β)) (u : Sh) :
    Module.End (TensorKLR Q r.γ r.δ) BotN where
  toFun z := (concatIdem (Q := Q) (ν := r.α) (ν' := r.β) (u.1 • s) ⊗ₜ
    (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z
  map_add' _ _ := smul_add _ _ _
  map_smul' t z := by
    rw [RingHom.id_apply, botNModuleRight_smul, botNModuleRight_smul, smul_smul, smul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_one, one_mul]

private theorem prefixProj_idem (s : Seq (r.α + r.β)) (u : Sh) (z : BotN) :
    mackeyWindowPrefixProj r N s u (mackeyWindowPrefixProj r N s u z) =
      mackeyWindowPrefixProj r N s u z := by
  let t : TensorKLR Q r.α r.β := concatIdem (u.1 • s)
  change (t ⊗ₜ (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) •
    ((t ⊗ₜ (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z) =
      (t ⊗ₜ (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z
  rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, (show t * t = t from (concatIdem_idem _).eq), one_mul]

/-- The bottom coefficient module surviving the fixed prefix loading in a given shuffle. -/
abbrev MackeyWindowFixedCoef (s : Seq (r.α + r.β)) (u : Sh) :=
  LinearMap.range (mackeyWindowPrefixProj (Q := Q) r N s u)

private theorem prefixProj_retract (s : Seq (r.α + r.β)) (u : Sh) :
    (mackeyWindowPrefixProj (Q := Q) r N s u).rangeRestrict.comp
      (MackeyWindowFixedCoef (Q := Q) r N s u).subtype = LinearMap.id := by
  refine LinearMap.ext fun z => Subtype.ext ?_
  obtain ⟨x, hx⟩ := z.property
  change mackeyWindowPrefixProj r N s u z.val = z.val
  rw [← hx, prefixProj_idem]

include hsym in
/-- For each prefix shuffle, fixing the prefix loading restricts the induction
coefficients. The resulting subspace is the image of window induction of the
explicit projected bottom module. -/
theorem mackeyWindowShuffleMap_fixed_iff (s : Seq (r.α + r.β)) (u : Sh) (w : J) :
    (castAlg Q r.h₁ (e s) ⊗ₜ (1 : KLRAlgebra k Q W) : TensorKLR Q p W) •
        mackeyWindowShuffleMap r N u w = mackeyWindowShuffleMap r N u w ↔
      w ∈ LinearMap.range (BalancedTensor.mapRight (k := k) (M := IndBimod Q r.γ r.δ)
        (B := KLRAlgebra k Q (r.γ + r.δ)) (MackeyWindowFixedCoef (Q := Q) r N s u).subtype) := by
  have hact : (castAlg Q r.h₁ (e s) ⊗ₜ (1 : KLRAlgebra k Q W) : TensorKLR Q p W) •
        mackeyWindowShuffleMap r N u w = mackeyWindowShuffleMap r N u
        (BalancedTensor.mapRight (mackeyWindowPrefixProj (Q := Q) r N s u) w) := by
    induction w using BalancedTensor.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, smul_add, hx, hy, map_add, map_add]
    | tmul y z => exact mackeyWindowShuffleMap_loading r N s u y z
  have hinj : Function.Injective (mackeyWindowShuffleMap (Q := Q) r N u) := by
    intro x y hxy
    simpa [mackeyWindowShuffleCoord_map] using
      congrArg (mackeyWindowShuffleCoord r N hsym u) hxy
  rw [hact, hinj.eq_iff, BalancedTensor.mem_range_mapRight_retract (prefixProj_retract r N s u)]
  rfl

/-- Induction preserves the inclusion of the projected bottom coefficients. -/
theorem mackeyWindowFixedCoef_ind_injective (s : Seq (r.α + r.β)) (u : Sh) :
    Function.Injective (BalancedTensor.mapRight (k := k) (M := IndBimod Q r.γ r.δ)
      (B := KLRAlgebra k Q (r.γ + r.δ)) (MackeyWindowFixedCoef (Q := Q) r N s u).subtype) :=
  BalancedTensor.mapRight_retract_injective (prefixProj_retract r N s u)

/-- With a scalar-compatible bottom input, the prefix projector acts on the actual
bottom corner of `N` through `quadBot`. -/
theorem mackeyWindowPrefixProj_botCorner [IsScalarTower k (TensorKLR Q a b) N]
    (s : Seq (r.α + r.β)) (u : Sh) (z : BotN) :
    (botTensorEquiv Q r N (mackeyWindowPrefixProj r N s u z) : N) =
      quadBot r (concatIdem (Q := Q) (ν := r.α) (ν' := r.β) (u.1 • s) ⊗ₜ
        (1 : TensorKLR Q r.γ r.δ)) • (botTensorEquiv Q r N z : N) :=
  botTensorEquiv_smul (Q := Q) r N _ z

/-- A prefix shuffle whose loading cannot be cut into the required blocks has zero
fixed coefficient module. -/
theorem mackeyWindowFixedCoef_eq_bot (s : Seq (r.α + r.β)) (u : Sh)
    (hu : u.1 • s ∉ concatSet r.α r.β) : MackeyWindowFixedCoef (Q := Q) r N s u = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨z, rfl⟩
  change (concatIdem (Q := Q) (ν := r.α) (ν' := r.β) (u.1 • s) ⊗ₜ
    (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z = 0
  rw [concatIdem_of_not_mem hu, TensorProduct.zero_tmul, zero_smul]

end Categorification.KLR.KLRAlgebra
