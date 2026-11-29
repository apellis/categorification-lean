/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockICFlip
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockIndCoind
import Categorification.Algebra.CornerInducedCoinduced

/-!
# Left modules induced from the black block are coinduced

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19 (trace half), the left-module form of the
identity (IC′), at `ℓ = 0`. Let `A = T̃^{λ⁺}(ν + ν₀)`, `D = T̃^λ(ν) ⊗ T̃^{(μ,μ*)}(ν₀)` (for `ℓ = 0`
the first factor is the KLR algebra of the black block `b = ν`), `ι : D → A` the juxtaposition
with the black block on the left (`blockTensor`, `ι(1) = e_L`) and `δ = ι_R ∘ swap : D → A` the
juxtaposition with the black block on the right (`blockTensorSwap`, `δ(1) = e_R`). For every left
`D`-module `V`,

  `A e_L ⊗_D V ≅ Hom_D(e_R A, V)`, `z ⊗ v ↦ (y ↦ c^♭(y z) v)`,

as left `A`-modules (`inducedEndCornerEquiv`), where `c^♭ = flip_D ∘ c ∘ flip` is the flipped
trace (`flipBlockTrace`). Consequently `A e_L ⊗_D V` is right orthogonal (`Hom` and `Ext¹` vanish,
`IsRightOrthogonal`) to every `A`-module `L` with `e_R L = 0`
(`isRightOrthogonal_inducedEndCorner`); for Webster's `L` this holds because its last strand is
the red `μ*`.

Inputs: (IC′) (`existsUnique_flipTrace_mul_eq`) identifies `A e_L` with `Hom_D(e_R A, D)`, and the
flip of (B3-R) (`frontRightCoord`, `sum_op_smul_frontRightGen`) gives a finite dual basis of
`e_R A` over `D`; then `Categorification.inducedCornerEquiv` applies.

Symmetric `Q` (`KLRSymm Q`), any commutative ring `k`, `ℓ = 0`.

## Main definitions

* `CupCap.blockTensorSwap`, `CupCap.flipBlockTrace`, `CupCap.flipFrontCoord`,
  `CupCap.inducedEndCornerEquiv`.

## Main results

* `CupCap.isRightOrthogonal_inducedEndCorner`.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA Equiv MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u

variable {I : Type} [DecidableEq I] {k : Type u} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 0 → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {ν ν₀ : Multiset I}

local notation "T" => StendhalAlgebra k Q Λ ν
local notation "Tc" => StendhalAlgebra k Q Λc ν₀
local notation "Tp" => StendhalAlgebra k Q (plusLabels Λ Λc 0 le_rfl) (ν + ν₀)

omit [DecidableEq I] in
theorem tensorComm_tensorComm {B C : Type*} [AddCommGroup B] [Module k B] [AddCommGroup C]
    [Module k C] (d : B ⊗[k] C) :
    TensorProduct.comm k C B (TensorProduct.comm k B C d) = d := by
  rw [← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply]

variable (Q Λ Λc ν ν₀) in
/-- `δ = ι_R ∘ swap : D → A`: the juxtaposition with the black block on the right, with the
factors of `D = T̃^λ ⊗ T̃^{(μ,μ*)}` exchanged. -/
def blockTensorSwap : T ⊗[k] Tc →ₙₐ[k] Tp :=
  (blockTensorR Q Λ Λc ν ν₀).comp
    ((Algebra.TensorProduct.comm k T Tc : T ⊗[k] Tc →ₐ[k] Tc ⊗[k] T) :
      T ⊗[k] Tc →ₙₐ[k] Tc ⊗[k] T)

theorem blockTensorSwap_apply (d : T ⊗[k] Tc) :
    blockTensorSwap Q Λ Λc ν ν₀ d = blockTensorR Q Λ Λc ν ν₀ (TensorProduct.comm k T Tc d) :=
  rfl

theorem blockTensorSwap_one :
    blockTensorSwap Q Λ Λc ν ν₀ 1 = blockTensorR Q Λ Λc ν ν₀ 1 := by
  rw [blockTensorSwap_apply, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul,
    ← Algebra.TensorProduct.one_def]

theorem flipDF_one : flipDF Q Λ Λc ν ν₀ 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, flipDF_tmul, StendhalAlgebra.flip_one,
    StendhalAlgebra.flip_one]

variable {ρ₁ : Perm (Fin (Multiset.card (stendhalWeight 0 ν))) → List ℕ}
  {ρ₂ : Perm (Fin (Multiset.card (stendhalWeight 2 ν₀))) → List ℕ}
  {ρ₃ : Perm (Fin (Multiset.card (stendhalWeight (0 + 2) (ν + ν₀)))) → List ℕ}
  [DecidableEq (EndGen ν₀ ρ₁)]

variable (hQ : KLRSymm Q)
  (hρ₁ : ∀ a, IsReduced (Multiset.card (stendhalWeight 0 ν)) (ρ₁ a) ∧
    wordProd (Multiset.card (stendhalWeight 0 ν)) (ρ₁ a) = a)
  (hρ₂ : ∀ b, IsReduced (Multiset.card (stendhalWeight 2 ν₀)) (ρ₂ b) ∧
    wordProd (Multiset.card (stendhalWeight 2 ν₀)) (ρ₂ b) = b)
  (hρ₃ : ∀ w, IsReduced (Multiset.card (stendhalWeight (0 + 2) (ν + ν₀))) (ρ₃ w) ∧
    wordProd (Multiset.card (stendhalWeight (0 + 2) (ν + ν₀))) (ρ₃ w) = w)

variable (Q Λ Λc ρ₁ ρ₃) in
/-- **The flipped trace** `c^♭ = flip_D ∘ c ∘ flip : A → D`. -/
def flipBlockTrace : Tp →ₗ[k] T ⊗[k] Tc :=
  (flipD Q Λ Λc ν ν₀).comp ((blockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃).comp
    (flipLin Q (plusLabels Λ Λc 0 le_rfl) (ν + ν₀)))

theorem flipBlockTrace_apply (y : Tp) :
    flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ y =
      flipD Q Λ Λc ν ν₀ (blockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ (StendhalAlgebra.flip y)) :=
  rfl

/-- `c^♭(x ι(d)) = c^♭(x) d`. -/
theorem flipBlockTrace_mul_blockTensor (x : Tp) (d : T ⊗[k] Tc) :
    flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ (x * blockTensor Q Λ Λc ν ν₀ d) =
      flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ x * d := by
  rw [flipBlockTrace_apply, flipBlockTrace_apply, StendhalAlgebra.flip_mul, flip_blockTensor,
    blockTrace_blockTensor_mul, flipD_mul, flipD_flipD]

/-- `c^♭(δ(d) x) = d c^♭(x)`. -/
theorem flipBlockTrace_blockTensorSwap_mul (d : T ⊗[k] Tc) (x : Tp) :
    flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ (blockTensorSwap Q Λ Λc ν ν₀ d * x) =
      d * flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ x := by
  rw [flipBlockTrace_apply, flipBlockTrace_apply, blockTensorSwap_apply, StendhalAlgebra.flip_mul,
    flip_blockTensorR, blockTrace_mul_blockTensorR, flipD_mul, flipD_comm, flipDF_flipDF,
    tensorComm_tensorComm]

theorem exists_flipBlockTrace_mul_eq (G : Tp →ₗ[k] T ⊗[k] Tc)
    (hG : ∀ d y, G (blockTensorSwap Q Λ Λc ν ν₀ d * y) = d * G y) :
    ∃ z, z * blockTensor Q Λ Λc ν ν₀ 1 = z ∧
      ∀ y, flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ (y * z) = G y := by
  obtain ⟨z, ⟨hz, hzG⟩, -⟩ := existsUnique_flipTrace_mul_eq hQ hρ₁ hρ₂ hρ₃ G fun y d' => by
    have h := hG (TensorProduct.comm k Tc T d') y
    rwa [blockTensorSwap_apply, tensorComm_tensorComm] at h
  exact ⟨z, by rwa [blockTensor_one], hzG⟩

theorem eq_zero_of_flipBlockTrace_mul_eq_zero (z : Tp) (hz : z * blockTensor Q Λ Λc ν ν₀ 1 = z)
    (h0 : ∀ y, flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ (y * z) = 0) : z = 0 := by
  have E := existsUnique_flipTrace_mul_eq hQ hρ₁ hρ₂ hρ₃ (0 : Tp →ₗ[k] T ⊗[k] Tc)
    fun y d' => by rw [LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]
  rw [blockTensor_one] at hz
  refine E.unique ⟨hz, fun y => h0 y⟩ ⟨zero_mul _, fun y => ?_⟩
  rw [LinearMap.zero_apply, mul_zero]
  exact (flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃).map_zero

/-! ### The dual basis of `e_R A` over `D` -/

variable [DecidableEq (FrontGen 0 ν ν₀)] [Fintype (FrontGen 0 ν ν₀)]

variable (Q Λ Λc ρ₃) in
/-- The coordinate functionals of `e_R A` over `D`: `y ↦ flip_D(κ(flip y)_c)`, the flip of the
(B3-R) coordinates of `A e_R`. -/
def flipFrontCoord (c' : FrontGen 0 ν ν₀) : Tp →ₗ[k] T ⊗[k] Tc :=
  (flipD Q Λ Λc ν ν₀).comp ((frontCoordFun Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ c').comp
    (flipLin Q (plusLabels Λ Λc 0 le_rfl) (ν + ν₀)))

omit [DecidableEq (EndGen ν₀ ρ₁)] [Fintype (FrontGen 0 ν ν₀)] in
theorem flipFrontCoord_apply (c' : FrontGen 0 ν ν₀) (y : Tp) :
    flipFrontCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ c' y =
      flipD Q Λ Λc ν ν₀ (frontCoordFun Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ c' (StendhalAlgebra.flip y)) :=
  rfl

omit [DecidableEq (EndGen ν₀ ρ₁)] [Fintype (FrontGen 0 ν ν₀)] in
theorem flipFrontCoord_blockTensorSwap_mul (c' : FrontGen 0 ν ν₀) (d : T ⊗[k] Tc) (y : Tp) :
    flipFrontCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ c' (blockTensorSwap Q Λ Λc ν ν₀ d * y) =
      d * flipFrontCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ c' y := by
  rw [flipFrontCoord_apply, flipFrontCoord_apply, blockTensorSwap_apply, StendhalAlgebra.flip_mul,
    flip_blockTensorR, frontCoordFun_mul_blockTensorR, flipD_mul, flipD_comm, flipDF_flipDF,
    tensorComm_tensorComm]

omit [DecidableEq (FrontGen 0 ν ν₀)] [Fintype (FrontGen 0 ν ν₀)] in
theorem frontRightGen_val (c' : FrontGen 0 ν ν₀) :
    (frontRightGen Q Λ Λc ρ₃ c').1 = StendhalAlgebra.flip (genEltF Q Λ Λc ρ₃ c') :=
  rfl

omit [DecidableEq (FrontGen 0 ν ν₀)] [Fintype (FrontGen 0 ν ν₀)] in
theorem flipLin_apply' (y : Tp) :
    flipLin Q (plusLabels Λ Λc 0 le_rfl) (ν + ν₀) y = StendhalAlgebra.flip y :=
  rfl

omit [DecidableEq (EndGen ν₀ ρ₁)] in
/-- **The dual basis of `e_R A`**: `e_R y = ∑_c δ(κ^♭_c(y)) γ_c`, with `γ_c` the (B3) front
generators. -/
theorem blockTensorSwap_one_mul_eq_sum (y : Tp) :
    blockTensorSwap Q Λ Λc ν ν₀ 1 * y = ∑ c', blockTensorSwap Q Λ Λc ν ν₀
      (flipFrontCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ c' y) * genEltF Q Λ Λc ρ₃ c' := by
  set w := frontRightProj Q Λ Λc ν ν₀ (StendhalAlgebra.flip y)
  have hw := congrArg Subtype.val (sum_op_smul_frontRightGen hQ hρ₁ hρ₂ hρ₃ w)
  rw [Submodule.coe_sum] at hw
  have hw' : StendhalAlgebra.flip y * blockTensorR Q Λ Λc ν ν₀ 1 =
      ∑ c', (frontRightGen Q Λ Λc ρ₃ c').1 *
        blockTensorR Q Λ Λc ν ν₀ (frontRightCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃ w c') := hw.symm
  have hf := congrArg (flipLin Q (plusLabels Λ Λc 0 le_rfl) (ν + ν₀)) hw'
  rw [map_sum] at hf
  simp only [flipLin_apply'] at hf
  rw [StendhalAlgebra.flip_mul, StendhalAlgebra.flip_flip, flip_blockTensorR, flipDF_one] at hf
  rw [blockTensorSwap_one, hf]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [StendhalAlgebra.flip_mul, flip_blockTensorR, frontRightGen_val, StendhalAlgebra.flip_flip,
    flipFrontCoord_apply, frontCoordFun_apply, flipD_comm, blockTensorSwap_apply,
    tensorComm_tensorComm]

/-! ### Induction is coinduction for left modules -/

variable (V : Type u) [AddCommGroup V] [Module k V]
  [Module (StendhalAlgebra k Q Λ ν ⊗[k] StendhalAlgebra k Q Λc ν₀) V]
  [IsScalarTower k (StendhalAlgebra k Q Λ ν ⊗[k] StendhalAlgebra k Q Λc ν₀) V]

variable (Q Λ Λc ρ₁ ρ₃) in
/-- **(IC′) on left modules**: `A e_L ⊗_D V ≅ Hom_D(e_R A, V)`, `z ⊗ v ↦ (y ↦ c^♭(y z) v)`, as
left `A`-modules. -/
def inducedEndCornerEquiv :
    BalancedTensor k Tp (T ⊗[k] Tc) (CornerLeftIdeal (k := k) (A := Tp) (D := T ⊗[k] Tc)
      (blockTensor Q Λ Λc ν ν₀)) V ≃ₗ[Tp]
      CornerCoindAlong (blockTensorSwap Q Λ Λc ν ν₀ 1) (blockTensorSwap Q Λ Λc ν ν₀) V :=
  inducedCornerEquiv (flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃)
    (flipBlockTrace_mul_blockTensor hQ hρ₁ hρ₂ hρ₃)
    (flipBlockTrace_blockTensorSwap_mul hQ hρ₁ hρ₂ hρ₃) (genEltF Q Λ Λc ρ₃)
    (flipFrontCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃) (flipFrontCoord_blockTensorSwap_mul hQ hρ₁ hρ₂ hρ₃)
    (blockTensorSwap_one_mul_eq_sum hQ hρ₁ hρ₂ hρ₃)
    (exists_flipBlockTrace_mul_eq hQ hρ₁ hρ₂ hρ₃)
    (eq_zero_of_flipBlockTrace_mul_eq_zero hQ hρ₁ hρ₂ hρ₃)

theorem inducedEndCornerEquiv_tmul_apply
    (z : CornerLeftIdeal (k := k) (A := Tp) (D := T ⊗[k] Tc) (blockTensor Q Λ Λc ν ν₀)) (v : V)
    (y : Tp) :
    (inducedEndCornerEquiv Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ V (BalancedTensor.tmul z v)).1 y =
      flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ (y * z.1) • v :=
  rfl

include ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃ in
/-- **Left modules induced from the black block are right orthogonal to modules killed by
`e_R`**: `Hom_A(L, A e_L ⊗_D V) = 0`, and every extension of `L` by `A e_L ⊗_D V` splits, for
every `A`-module `L` with `e_R L = 0` (Webster v3, proof of Lemma 7.19, (IC′); the form in which
Claim B uses it for the exchange layers). -/
theorem isRightOrthogonal_inducedEndCorner {L : Type u} [AddCommGroup L] [Module Tp L]
    (hL : ∀ l : L, blockTensorR Q Λ Λc ν ν₀ 1 • l = 0) :
    IsRightOrthogonal Tp L
      (BalancedTensor k Tp (T ⊗[k] Tc) (CornerLeftIdeal (k := k) (A := Tp) (D := T ⊗[k] Tc)
        (blockTensor Q Λ Λc ν ν₀)) V) :=
  isRightOrthogonal_inducedCorner (flipBlockTrace Q Λ Λc ρ₁ ρ₃ hQ hρ₁ hρ₂ hρ₃)
    (flipBlockTrace_mul_blockTensor hQ hρ₁ hρ₂ hρ₃)
    (flipBlockTrace_blockTensorSwap_mul hQ hρ₁ hρ₂ hρ₃) (genEltF Q Λ Λc ρ₃)
    (flipFrontCoord Q Λ Λc ρ₃ hQ hρ₁ hρ₂ hρ₃) (flipFrontCoord_blockTensorSwap_mul hQ hρ₁ hρ₂ hρ₃)
    (blockTensorSwap_one_mul_eq_sum hQ hρ₁ hρ₂ hρ₃)
    (exists_flipBlockTrace_mul_eq hQ hρ₁ hρ₂ hρ₃)
    (eq_zero_of_flipBlockTrace_mul_eq_zero hQ hρ₁ hρ₂ hρ₃)
    (fun l => by rw [blockTensorSwap_one]; exact hL l)

end Categorification.Stendhal.CupCap
