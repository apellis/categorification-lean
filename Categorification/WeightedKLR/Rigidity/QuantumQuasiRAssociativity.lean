/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LieLean.Algebra.QuantumGroup.QuasiR.BraidingHighestWeight
import LieLean.Algebra.QuantumGroup.Modified.TensorQuotientQuasiR
import LieLean.Algebra.QuantumGroup.CrystalBasis.GrandLoop.DirectSumAut
import Categorification.WeightedKLR.RedStrands.TensorSplit

/-!
# Associativity of the quasi-R-matrix on a triple tensor product

Let `M` be a `U`-module and `V₁ = L(Λ₁)`, `V₂ = L(Λ₂)` simple highest weight modules. The two
ways of building an operator on `M ⊗ V₁ ⊗ V₂` from Lusztig's quasi-R-matrix `Θ` agree:
`Θ_{M ⊗ V₁, V₂} ∘ (Θ_{M, V₁} ⊗ 1) = Θ_{M, V₁ ⊗ V₂} ∘ (1 ⊗ Θ_{V₁, V₂})`. This is the module
form of Lusztig, *Introduction to quantum groups*, 4.2.2-type identities for `(Δ ⊗ 1) Θ` and
`(1 ⊗ Δ) Θ`; here it is deduced from the intertwining property `Δ(u) Θ = Θ Δ̄(u)`
([Lus] 4.1.2 (a), 24.1.2) and the fact that a `U`-linear map out of `N ⊗ V₂` is determined on
`N ⊗ v_{Λ₂}`.

## Main results

* `isPlusLocallyNilpotent_of_depth`: a module with weights in `Λ - ℕ[I]` has the property of
  [Lus] 3.4.7, so `Θ` acts on `M ⊗ (V₁ ⊗ V₂)` (`isPlusLocallyNilpotent_tensorHw`).
* `quasiRAct_lTensor_of_plus`: `Θ` is natural in the second factor for maps commuting with
  `U⁺`.
* `quasiRAct_tmul_of_invariant`: `Θ (m ⊗ c) = m ⊗ c` for an invariant vector `c`.
* `quasiRAct_rTensor_quasiRAct`: the associativity identity above.

The argument is ours.
-/

open LieLean LusztigF TensorProduct

noncomputable section

namespace Categorification.Stendhal.QuantumDual

open LieLean.QuantumGroup

local notation "𝕂" => RatFunc ℚ
local notation "𝕧" => (RatFunc.X : RatFunc ℚ)
attribute [local instance] neZero_ratFunc_X

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y}

local notation "𝕌" => QuantumGroup R 𝕧

/-! ### Weights below a highest weight give the property of [Lus] 3.4.7 -/

section Depth

variable {M : Type*} [AddCommGroup M] [Module 𝕂 M] [Module (QuantumGroup R 𝕧) M]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M]

omit [DecidableEq I] in
theorem rootSum_injective_of_isXRegular (hR : R.IsXRegular) : Function.Injective R.rootSum := by
  intro ν ν' h
  by_contra hne
  obtain ⟨μ, hμ⟩ := R.exists_rootSum_ne hR hne
  exact hμ (by rw [h])

theorem plusHom_smul_mem_weightSpace {Λ : Y →+ ℤ} {ν : I →₀ ℕ} {x : LusztigF 𝕂 I}
    (hx : x ∈ LusztigF.weightSpace 𝕂 ν) {m : M} (hm : m ∈ QuantumGroup.weightSpace R 𝕧 M Λ) :
    plusHom R 𝕧 x • m ∈ QuantumGroup.weightSpace R 𝕧 M (Λ + R.rootSum ν) := fun l ↦ by
  rw [← mul_smul, K_mul_plusHom_of_mem hx l, smul_assoc, mul_smul, hm l,
    smul_comm (plusHom R 𝕧 x) (_ : 𝕂), smul_smul, AddMonoidHom.add_apply,
    zpow_add₀ RatFunc.X_ne_zero, mul_comm]

variable [Finite I]

/-- A module whose weights lie in `Λ - ℕ[I]` has the property of [Lus] 3.4.7. -/
theorem isPlusLocallyNilpotent_of_depth (hR : R.IsXRegular) {Λ : Y →+ ℤ}
    (hM : ⨆ ν, depthSpace R M Λ ν = ⊤) : IsPlusLocallyNilpotent R M := by
  intro m
  have hm : m ∈ ⨆ ν, depthSpace R M Λ ν := by rw [hM]; trivial
  induction hm using Submodule.iSup_induction' with
  | zero => exact ⟨0, fun ν _ x _ ↦ smul_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨N₁, h₁⟩ := ha
    obtain ⟨N₂, h₂⟩ := hb
    exact ⟨max N₁ N₂, fun ν hν x hx ↦ by
      rw [smul_add, h₁ ν (le_of_max_le_left hν) x hx, h₂ ν (le_of_max_le_right hν) x hx,
        add_zero]⟩
  | mem d m hm =>
    refine ⟨d.degree + 1, fun ν hν x hx ↦ ?_⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    rw [AlgHom.toLinearMap_apply, quotientPlus_toQuotient]
    have hw := plusHom_smul_mem_weightSpace hx₀ hm
    have hbot : QuantumGroup.weightSpace R 𝕧 M (Λ - R.rootSum d + R.rootSum ν) = ⊥ := by
      refine weightSpace_eq_bot_of_depth hM fun d' he ↦ ?_
      have h' : R.rootSum (d' + ν) = R.rootSum d := by
        rw [R.rootSum_add]
        rw [← sub_eq_zero] at he ⊢
        rw [← he]
        abel
      have hd := rootSum_injective_of_isXRegular hR h'
      have := congrArg Finsupp.degree hd
      rw [_root_.map_add] at this
      omega
    rw [hbot] at hw
    exact (Submodule.mem_bot _).1 hw

end Depth

section Tensor

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module 𝕂 M₁] [Module (QuantumGroup R 𝕧) M₁]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₁]
  [AddCommGroup M₂] [Module 𝕂 M₂] [Module (QuantumGroup R 𝕧) M₂]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₂]

/-- The weights of `M₁ ⊗ M₂` lie in `Λ₁ + Λ₂ - ℕ[I]` when those of `M₁`, `M₂` lie in
`Λ₁ - ℕ[I]`, `Λ₂ - ℕ[I]`. -/
theorem iSup_depthSpace_tensorModule {Λ₁ Λ₂ : Y →+ ℤ} (hM₁ : ⨆ ν, depthSpace R M₁ Λ₁ ν = ⊤)
    (hM₂ : ⨆ ν, depthSpace R M₂ Λ₂ ν = ⊤) :
    ⨆ ν, depthSpace R (TensorModule 𝕂 M₁ M₂) (Λ₁ + Λ₂) ν = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨z, rfl⟩ := (TensorModule.mk M₁ M₂).surjective z
  have hz : z ∈ Submodule.span 𝕂 {z : M₁ ⊗[𝕂] M₂ | ∃ ν ν' m m', m ∈ depthSpace R M₁ Λ₁ ν ∧
      m' ∈ depthSpace R M₂ Λ₂ ν' ∧ z = m ⊗ₜ m'} := by
    rw [span_tmul_depth hM₁ hM₂]; trivial
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem z hz =>
    obtain ⟨ν, ν', m, m', hm, hm', rfl⟩ := hz
    refine Submodule.mem_iSup_of_mem (ν + ν') ?_
    have h := TensorModule.tmul_mem_weightSpace hm hm'
    change TensorModule.mk M₁ M₂ (m ⊗ₜ m') ∈ QuantumGroup.weightSpace R 𝕧 (TensorModule 𝕂 M₁ M₂)
        (Λ₁ + Λ₂ - R.rootSum (ν + ν'))
    rw [show Λ₁ + Λ₂ - R.rootSum (ν + ν') = Λ₁ - R.rootSum ν + (Λ₂ - R.rootSum ν') by
        rw [R.rootSum_add]; abel]
    exact h

variable [Finite I]

theorem isPlusLocallyNilpotent_tensorHw (hR : R.IsXRegular) (Λ₁ Λ₂ : Y →+ ℤ) :
    IsPlusLocallyNilpotent R
      (TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂)) :=
  isPlusLocallyNilpotent_of_depth hR (iSup_depthSpace_tensorModule
    (IrreducibleModule.iSup_depthSpace_eq_top Λ₁) (IrreducibleModule.iSup_depthSpace_eq_top Λ₂))

end Tensor

/-! ### Naturality in the second factor for maps commuting with `U⁺` -/

section Plus

variable {M₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module 𝕂 M₁] [Module (QuantumGroup R 𝕧) M₁]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₁]
  [AddCommGroup M₂] [Module 𝕂 M₂] [Module (QuantumGroup R 𝕧) M₂]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₂]
  [AddCommGroup N₂] [Module 𝕂 N₂] [Module (QuantumGroup R 𝕧) N₂]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) N₂]

theorem counit_plusHom (x : LusztigF 𝕂 I) :
    counit R 𝕧 (plusHom R 𝕧 x) = LusztigF.counit x := by
  induction x using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, LusztigF.counit_algebraMap, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
  | grade1 i => rw [plusHom_θ, counit_E, LusztigF.counit_θ]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

/-- A map commuting with the `x⁺` commutes with the action of every element of `U ⊗ U⁺_ν`
on the second factor. -/
theorem actPair_lTensor_of_plus {ν : I →₀ ℕ} {t : QuantumGroup R 𝕧 ⊗[𝕂] QuantumGroup R 𝕧}
    (ht : t ∈ plusPart R ν) (g : M₂ →ₗ[𝕂] N₂)
    (hg : ∀ (x : LusztigF 𝕂 I) (m : M₂), g (plusHom R 𝕧 x • m) = plusHom R 𝕧 x • g m)
    (z : M₁ ⊗[𝕂] M₂) :
    TensorModule.actPair R 𝕧 M₁ N₂ t (g.lTensor M₁ z) =
      g.lTensor M₁ (TensorModule.actPair R 𝕧 M₁ M₂ t z) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, x, -, rfl⟩ := ht
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
    | tmul y m => rw [LinearMap.lTensor_tmul, TensorModule.act_tmul, TensorModule.act_tmul,
        LinearMap.lTensor_tmul, hg]
  | zero => simp
  | add s t _ _ hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | smul c t _ ht => simp only [map_smul, LinearMap.smul_apply, ht]

variable [Finite I]

/-- `Θ` is natural in the second factor for maps commuting with `U⁺`. -/
theorem quasiRAct_lTensor_of_plus (h₂ : IsPlusLocallyNilpotent R M₂)
    (h₂' : IsPlusLocallyNilpotent R N₂) (g : M₂ →ₗ[𝕂] N₂)
    (hg : ∀ (x : LusztigF 𝕂 I) (m : M₂), g (plusHom R 𝕧 x • m) = plusHom R 𝕧 x • g m)
    (z : M₁ ⊗[𝕂] M₂) :
    quasiRAct (M₁ := M₁) h₂' (g.lTensor M₁ z) = g.lTensor M₁ (quasiRAct h₂ z) := by
  rw [quasiRAct_apply, quasiRAct_apply, map_finsum _ (support_quasiR_finite h₂ z)]
  exact finsum_congr fun ν ↦ actPair_lTensor_of_plus (quasiR_mem_plusPart ν) g hg z

/-- `Θ̄` is natural in the second factor for maps commuting with `U⁺`. -/
theorem quasiRBarAct_lTensor_of_plus (h₂ : IsPlusLocallyNilpotent R M₂)
    (h₂' : IsPlusLocallyNilpotent R N₂) (g : M₂ →ₗ[𝕂] N₂)
    (hg : ∀ (x : LusztigF 𝕂 I) (m : M₂), g (plusHom R 𝕧 x • m) = plusHom R 𝕧 x • g m)
    (z : M₁ ⊗[𝕂] M₂) :
    quasiRBarAct (M₁ := M₁) h₂' (g.lTensor M₁ z) = g.lTensor M₁ (quasiRBarAct h₂ z) := by
  rw [quasiRBarAct_apply, quasiRBarAct_apply,
    map_finsum _ (support_actPair_finite h₂ barTensor_quasiR_mem_plusPart z)]
  exact finsum_congr fun ν ↦ actPair_lTensor_of_plus (barTensor_quasiR_mem_plusPart ν) g hg z

/-- `Θ (m ⊗ y) = m ⊗ y` when `y` is killed by `U⁺_ν` for `ν ≠ 0`. -/
theorem quasiRAct_tmul_of_highest (h : IsPlusLocallyNilpotent R M₂) (x : M₁) {y : M₂}
    (hy : ∀ ν : I →₀ ℕ, ν ≠ 0 → ∀ x' ∈ LusztigF.weightSpace 𝕂 ν, plusHom R 𝕧 x' • y = 0) :
    quasiRAct h (x ⊗ₜ y) = x ⊗ₜ y := by
  rw [quasiRAct_apply, finsum_eq_single _ 0 fun ν hν ↦
    actPair_eq_zero_of_mem_plusPart (quasiR_mem_plusPart ν) (hy ν hν) x,
    quasiR_zero, _root_.map_one, Module.End.one_apply]

omit [Finite I] [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₂] in
theorem plusHom_smul_eq_zero_of_invariant {c : M₂}
    (hc : ∀ u : QuantumGroup R 𝕧, u • c = counit R 𝕧 u • c) {ν : I →₀ ℕ} (hν : ν ≠ 0)
    {x : LusztigF 𝕂 I} (hx : x ∈ LusztigF.weightSpace 𝕂 ν) : plusHom R 𝕧 x • c = 0 := by
  rw [hc, counit_plusHom, LusztigF.counit_eq_zero_of_mem hν hx, zero_smul]

/-- `Θ (m ⊗ c) = m ⊗ c` for an invariant vector `c`. -/
theorem quasiRAct_tmul_of_invariant (h : IsPlusLocallyNilpotent R M₂) (x : M₁) {c : M₂}
    (hc : ∀ u : QuantumGroup R 𝕧, u • c = counit R 𝕧 u • c) :
    quasiRAct h (x ⊗ₜ c) = x ⊗ₜ c :=
  quasiRAct_tmul_of_highest h x fun _ hν _ hx ↦ plusHom_smul_eq_zero_of_invariant hc hν hx

end Plus

/-! ### The tensor product with the bar coproduct action -/

section BarTensor

/-- `Δ̄` as an algebra map. -/
def barComulAlgHom : QuantumGroup R 𝕧 →ₐ[𝕂] QuantumGroup R 𝕧 ⊗[𝕂] QuantumGroup R 𝕧 :=
  { barComul R with commutes' := barComul_algebraMap R }

@[simp] theorem barComulAlgHom_apply (u : QuantumGroup R 𝕧) :
    barComulAlgHom (R := R) u = barComul R u := rfl

/-- Coassociativity of `Δ̄`. -/
theorem barComulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 (QuantumGroup R 𝕧) (QuantumGroup R 𝕧)
      (QuantumGroup R 𝕧)).toAlgHom.comp
        ((Algebra.TensorProduct.map (barComulAlgHom (R := R)) (.id 𝕂 _)).comp barComulAlgHom) =
      (Algebra.TensorProduct.map (.id 𝕂 _) (barComulAlgHom (R := R))).comp barComulAlgHom := by
  ext i <;> simp [barComul_E, barComul_F, barComul_K, TensorProduct.add_tmul,
    TensorProduct.tmul_add, Algebra.TensorProduct.one_def, add_assoc]

variable (M₁ M₂ : Type*) [AddCommGroup M₁] [Module 𝕂 M₁] [AddCommGroup M₂] [Module 𝕂 M₂]

/-- The tensor product `M₁ ⊗ M₂`, to be equipped with the `U`-module structure through the bar
coproduct `Δ̄`. -/
def BarTensorModule : Type _ := M₁ ⊗[𝕂] M₂

namespace BarTensorModule

instance : AddCommGroup (BarTensorModule M₁ M₂) := inferInstanceAs (AddCommGroup (M₁ ⊗[𝕂] M₂))

instance : Module 𝕂 (BarTensorModule M₁ M₂) := inferInstanceAs (Module 𝕂 (M₁ ⊗[𝕂] M₂))

/-- The identification of `BarTensorModule M₁ M₂` with `M₁ ⊗ M₂`. -/
def mk : M₁ ⊗[𝕂] M₂ ≃ₗ[𝕂] BarTensorModule M₁ M₂ := LinearEquiv.refl 𝕂 _

variable [Module (QuantumGroup R 𝕧) M₁] [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₁]
  [Module (QuantumGroup R 𝕧) M₂] [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₂]

variable (R) in
/-- The action of `U` on `M₁ ⊗ M₂` through `Δ̄`. -/
def act : QuantumGroup R 𝕧 →ₐ[𝕂] Module.End 𝕂 (M₁ ⊗[𝕂] M₂) :=
  (TensorModule.actPair R 𝕧 M₁ M₂).comp barComulAlgHom

instance : Module (QuantumGroup R 𝕧) (BarTensorModule M₁ M₂) :=
  Module.compHom (M₁ ⊗[𝕂] M₂) (act R M₁ M₂).toRingHom

variable {M₁ M₂}

theorem smul_mk (u : QuantumGroup R 𝕧) (z : M₁ ⊗[𝕂] M₂) :
    u • mk M₁ M₂ z = mk M₁ M₂ (TensorModule.actPair R 𝕧 M₁ M₂ (barComul R u) z) := rfl

instance : IsScalarTower 𝕂 (QuantumGroup R 𝕧) (BarTensorModule M₁ M₂) where
  smul_assoc c u z := by
    obtain ⟨z, rfl⟩ := (mk M₁ M₂).surjective z
    show mk M₁ M₂ (act R M₁ M₂ (c • u) z) = c • mk M₁ M₂ (act R M₁ M₂ u z)
    rw [map_smul, LinearMap.smul_apply, map_smul]

end BarTensorModule

section Assoc

open Categorification.Stendhal.FirstWeight

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module 𝕂 M₁] [AddCommGroup M₂] [Module 𝕂 M₂]
  [AddCommGroup M₃] [Module 𝕂 M₃]

/-- The associator intertwines the two iterated actions of a coassociative coproduct `δ`. -/
theorem assoc_pairRep_of_coassoc
    (δ : QuantumGroup R 𝕧 →ₐ[𝕂] QuantumGroup R 𝕧 ⊗[𝕂] QuantumGroup R 𝕧)
    (hδ : (Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 (QuantumGroup R 𝕧) (QuantumGroup R 𝕧)
        (QuantumGroup R 𝕧)).toAlgHom.comp ((Algebra.TensorProduct.map δ (.id 𝕂 _)).comp δ) =
      (Algebra.TensorProduct.map (.id 𝕂 _) δ).comp δ)
    (ρ₁ : QuantumGroup R 𝕧 →ₐ[𝕂] Module.End 𝕂 M₁) (ρ₂ : QuantumGroup R 𝕧 →ₐ[𝕂] Module.End 𝕂 M₂)
    (ρ₃ : QuantumGroup R 𝕧 →ₐ[𝕂] Module.End 𝕂 M₃) (u : QuantumGroup R 𝕧)
    (z : (M₁ ⊗[𝕂] M₂) ⊗[𝕂] M₃) :
    TensorProduct.assoc 𝕂 M₁ M₂ M₃ (pairRep ((pairRep ρ₁ ρ₂).comp δ) ρ₃ (δ u) z) =
      pairRep ρ₁ ((pairRep ρ₂ ρ₃).comp δ) (δ u) (TensorProduct.assoc 𝕂 M₁ M₂ M₃ z) := by
  have hL : ∀ w : (QuantumGroup R 𝕧 ⊗[𝕂] QuantumGroup R 𝕧) ⊗[𝕂] QuantumGroup R 𝕧,
      ∀ z : (M₁ ⊗[𝕂] M₂) ⊗[𝕂] M₃, TensorProduct.assoc 𝕂 M₁ M₂ M₃
          (pairRep (pairRep ρ₁ ρ₂) ρ₃ w z) =
        pairRep ρ₁ (pairRep ρ₂ ρ₃) (Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 (QuantumGroup R 𝕧)
          (QuantumGroup R 𝕧) (QuantumGroup R 𝕧) w) (TensorProduct.assoc 𝕂 M₁ M₂ M₃ z) := by
    intro w z
    induction w using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul st c =>
      induction st using TensorProduct.inductionOn with
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hs, ht]
      | tmul a b =>
        induction z using TensorProduct.inductionOn with
        | add z z' hz hz' => simp only [map_add, hz, hz']
        | tmul xy w =>
          induction xy using TensorProduct.inductionOn with
          | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
          | tmul x y => simp
  have h1 : (pairRep ((pairRep ρ₁ ρ₂).comp δ) ρ₃) (δ u) =
      pairRep (pairRep ρ₁ ρ₂) ρ₃ (Algebra.TensorProduct.map δ (AlgHom.id 𝕂 _) (δ u)) :=
    pairRep_comp_left _ _ _ _
  have h2 : ∀ t : QuantumGroup R 𝕧 ⊗[𝕂] QuantumGroup R 𝕧,
      pairRep ρ₁ ((pairRep ρ₂ ρ₃).comp δ) t =
        pairRep ρ₁ (pairRep ρ₂ ρ₃) (Algebra.TensorProduct.map (AlgHom.id 𝕂 _) δ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp [pairRep]
  have hc : Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 (QuantumGroup R 𝕧) (QuantumGroup R 𝕧)
      (QuantumGroup R 𝕧) (Algebra.TensorProduct.map δ (AlgHom.id 𝕂 _) (δ u)) =
        Algebra.TensorProduct.map (AlgHom.id 𝕂 _) δ (δ u) :=
    congrArg (fun φ : QuantumGroup R 𝕧 →ₐ[𝕂]
      QuantumGroup R 𝕧 ⊗[𝕂] (QuantumGroup R 𝕧 ⊗[𝕂] QuantumGroup R 𝕧) ↦ φ u) hδ
  rw [h1, hL, hc, h2]

variable [Module (QuantumGroup R 𝕧) M₁] [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₁]
  [Module (QuantumGroup R 𝕧) M₂] [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₂]
  [Module (QuantumGroup R 𝕧) M₃] [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₃]

/-- The associator of `Δ`-tensor products, as an isomorphism of `U`-modules. -/
def assocTensorModule :
    TensorModule 𝕂 (TensorModule 𝕂 M₁ M₂) M₃ →ₗ[QuantumGroup R 𝕧]
      TensorModule 𝕂 M₁ (TensorModule 𝕂 M₂ M₃) where
  toFun z := TensorProduct.assoc 𝕂 M₁ M₂ M₃ z
  map_add' a b := map_add _ a b
  map_smul' u z := assoc_pairRep_of_coassoc (comul R 𝕧) (comul_coassoc R 𝕧)
    (Algebra.lsmul 𝕂 𝕂 M₁) (Algebra.lsmul 𝕂 𝕂 M₂) (Algebra.lsmul 𝕂 𝕂 M₃) u z

/-- The associator of `Δ̄`-tensor products, as a map of `U`-modules. -/
def assocBarTensorModule :
    BarTensorModule (BarTensorModule M₁ M₂) M₃ →ₗ[QuantumGroup R 𝕧]
      BarTensorModule M₁ (BarTensorModule M₂ M₃) where
  toFun z := TensorProduct.assoc 𝕂 M₁ M₂ M₃ z
  map_add' a b := map_add _ a b
  map_smul' u z := assoc_pairRep_of_coassoc barComulAlgHom barComulAlgHom_coassoc
    (Algebra.lsmul 𝕂 𝕂 M₁) (Algebra.lsmul 𝕂 𝕂 M₂) (Algebra.lsmul 𝕂 𝕂 M₃) u z

/-- The inverse associator of `Δ̄`-tensor products, as a map of `U`-modules. -/
def assocBarTensorModuleSymm :
    BarTensorModule M₁ (BarTensorModule M₂ M₃) →ₗ[QuantumGroup R 𝕧]
      BarTensorModule (BarTensorModule M₁ M₂) M₃ where
  toFun z := (TensorProduct.assoc 𝕂 M₁ M₂ M₃).symm z
  map_add' a b := map_add _ a b
  map_smul' u z := by
    obtain ⟨z, rfl⟩ := (TensorProduct.assoc 𝕂 M₁ M₂ M₃).surjective z
    have h := assoc_pairRep_of_coassoc barComulAlgHom barComulAlgHom_coassoc
      (Algebra.lsmul 𝕂 𝕂 M₁) (Algebra.lsmul 𝕂 𝕂 M₂) (Algebra.lsmul 𝕂 𝕂 M₃) u z
    apply (TensorProduct.assoc 𝕂 M₁ M₂ M₃).injective
    refine ((LinearEquiv.apply_symm_apply _ _).trans h.symm).trans ?_
    exact congrArg (TensorProduct.assoc 𝕂 M₁ M₂ M₃) (congrArg _
      (LinearEquiv.symm_apply_apply _ z).symm)

end Assoc

section Maps

variable {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module 𝕂 M₁] [Module (QuantumGroup R 𝕧) M₁]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₁]
  [AddCommGroup M₂] [Module 𝕂 M₂] [Module (QuantumGroup R 𝕧) M₂]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M₂]
  [AddCommGroup N₁] [Module 𝕂 N₁] [Module (QuantumGroup R 𝕧) N₁]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) N₁]
  [AddCommGroup N₂] [Module 𝕂 N₂] [Module (QuantumGroup R 𝕧) N₂]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) N₂]

/-- The tensor product of two `U`-module maps between `Δ̄`-tensor products. -/
def barTensorMap (f : M₁ →ₗ[QuantumGroup R 𝕧] N₁) (g : M₂ →ₗ[QuantumGroup R 𝕧] N₂) :
    BarTensorModule M₁ M₂ →ₗ[QuantumGroup R 𝕧] BarTensorModule N₁ N₂ where
  toFun z := tensorMap f g z
  map_add' a b := map_add _ a b
  map_smul' u z := (actPair_tensorMap f g (barComul R u) z).symm

variable [Finite I]

/-- `Θ : M₁ ⊗̄ M₂ → M₁ ⊗ M₂` as a map of `U`-modules ([Lus] 24.1.2). -/
def quasiRLinear (h : IsPlusLocallyNilpotent R M₂) :
    BarTensorModule M₁ M₂ →ₗ[QuantumGroup R 𝕧] TensorModule 𝕂 M₁ M₂ where
  toFun z := quasiRAct h z
  map_add' a b := map_add _ a b
  map_smul' u z := (act_quasiRAct h u z).symm

/-- `Θ̄ : M₁ ⊗ M₂ → M₁ ⊗̄ M₂` as a map of `U`-modules. -/
def quasiRBarLinear (h : IsPlusLocallyNilpotent R M₂) :
    TensorModule 𝕂 M₁ M₂ →ₗ[QuantumGroup R 𝕧] BarTensorModule M₁ M₂ where
  toFun z := quasiRBarAct h z
  map_add' a b := map_add _ a b
  map_smul' u z := quasiRBarAct_act h u z

end Maps

end BarTensor

/-! ### The associativity identity -/

section Hexagon

variable (Λ₁ Λ₂ : Y →+ ℤ)

theorem plusHom_smul_irreducibleHwv (Λ : Y →+ ℤ) (x : LusztigF 𝕂 I) :
    plusHom R 𝕧 x • IrreducibleModule.hwv R 𝕧 Λ =
      LusztigF.counit x • IrreducibleModule.hwv R 𝕧 Λ := by
  rw [IrreducibleModule.hwv, ← Submodule.Quotient.mk_smul, VermaModule.plusHom_smul_hwv,
    Submodule.Quotient.mk_smul]

theorem plusHom_smul_irreducibleHwv_eq_zero (Λ : Y →+ ℤ) {ν : I →₀ ℕ} (hν : ν ≠ 0)
    {x : LusztigF 𝕂 I} (hx : x ∈ LusztigF.weightSpace 𝕂 ν) :
    plusHom R 𝕧 x • IrreducibleModule.hwv R 𝕧 Λ = 0 := by
  rw [plusHom_smul_irreducibleHwv, LusztigF.counit_eq_zero_of_mem hν hx, zero_smul]

/-- The map `x ↦ x ⊗ v_{Λ₂}` from `V₁` to `V₁ ⊗ V₂`. -/
def tmulHwv : IrreducibleModule R 𝕧 Λ₁ →ₗ[𝕂]
    TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂) :=
  (TensorModule.mk _ _).toLinearMap ∘ₗ
    (TensorProduct.mk 𝕂 _ _).flip (IrreducibleModule.hwv R 𝕧 Λ₂)

theorem tmulHwv_apply (x : IrreducibleModule R 𝕧 Λ₁) :
    tmulHwv Λ₁ Λ₂ x = TensorModule.mk _ _ (x ⊗ₜ[𝕂] IrreducibleModule.hwv R 𝕧 Λ₂) := rfl

/-- `x ↦ x ⊗ v_{Λ₂}` commutes with `U⁺`. -/
theorem tmulHwv_plusHom (x : LusztigF 𝕂 I) (m : IrreducibleModule R 𝕧 Λ₁) :
    tmulHwv Λ₁ Λ₂ (plusHom R 𝕧 x • m) = plusHom R 𝕧 x • tmulHwv Λ₁ Λ₂ m := by
  induction x using FreeAlgebra.induction generalizing m with
  | grade0 c => rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | grade1 i =>
    have hE : E R 𝕧 i • IrreducibleModule.hwv R 𝕧 Λ₂ = 0 := by
      rw [← plusHom_θ (k := 𝕂), plusHom_smul_irreducibleHwv, LusztigF.counit_θ, zero_smul]
    change tmulHwv Λ₁ Λ₂ (plusHom R 𝕧 (θ 𝕂 i) • m) = plusHom R 𝕧 (θ 𝕂 i) • tmulHwv Λ₁ Λ₂ m
    rw [plusHom_θ, tmulHwv_apply, tmulHwv_apply, TensorModule.E_smul_tmul, hE,
      TensorProduct.tmul_zero, add_zero]
  | mul a b ha hb => rw [map_mul, mul_smul, mul_smul, ha, hb]
  | add a b ha hb => rw [map_add, add_smul, add_smul, map_add, ha, hb]

variable [Finite I] (hR : R.IsXRegular)
  (M : Type*) [AddCommGroup M] [Module 𝕂 M] [Module (QuantumGroup R 𝕧) M]
  [IsScalarTower 𝕂 (QuantumGroup R 𝕧) M]

/-- The composite `Θ_{M ⊗ V₁, V₂} (Θ_{M, V₁} ⊗ 1) (1 ⊗ Θ̄_{V₁, V₂}) Θ̄_{M, V₁ ⊗ V₂}`, a
`U`-linear endomorphism of `(M ⊗ V₁) ⊗ V₂`; it is the identity
(`quasiRHexagonComparison_eq_id`). -/
def quasiRHexagonComparison :
    TensorModule 𝕂 (TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁)) (IrreducibleModule R 𝕧 Λ₂)
      →ₗ[QuantumGroup R 𝕧]
    TensorModule 𝕂 (TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁)) (IrreducibleModule R 𝕧 Λ₂) :=
  quasiRLinear (M₁ := TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁))
      (IrreducibleModule.isPlusLocallyNilpotent Λ₂) ∘ₗ
    barTensorMap (quasiRLinear (M₁ := M) (IrreducibleModule.isPlusLocallyNilpotent Λ₁))
      LinearMap.id ∘ₗ
    assocBarTensorModuleSymm ∘ₗ
    barTensorMap LinearMap.id (quasiRBarLinear (M₁ := IrreducibleModule R 𝕧 Λ₁)
      (IrreducibleModule.isPlusLocallyNilpotent Λ₂)) ∘ₗ
    quasiRBarLinear (M₁ := M) (isPlusLocallyNilpotent_tensorHw hR Λ₁ Λ₂) ∘ₗ
    assocTensorModule

variable {Λ₁ Λ₂ M} in
/-- `Θ_{M, V₁}` as an operator on `M ⊗ V₁`. -/
abbrev quasiRP : TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁) →ₗ[𝕂]
    TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁) :=
  (TensorModule.mk _ _).toLinearMap ∘ₗ
    quasiRAct (M₁ := M) (IrreducibleModule.isPlusLocallyNilpotent Λ₁) ∘ₗ
    (TensorModule.mk _ _).symm.toLinearMap

/-- `Θ_{V₁, V₂}` as an operator on `V₁ ⊗ V₂`. -/
abbrev quasiRW : TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂) →ₗ[𝕂]
    TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂) :=
  (TensorModule.mk _ _).toLinearMap ∘ₗ
    quasiRAct (M₁ := IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule.isPlusLocallyNilpotent Λ₂) ∘ₗ
    (TensorModule.mk _ _).symm.toLinearMap

/-- `Θ̄_{V₁, V₂}` as an operator on `V₁ ⊗ V₂`. -/
abbrev quasiRBarW : TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂) →ₗ[𝕂]
    TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂) :=
  (TensorModule.mk _ _).toLinearMap ∘ₗ
    quasiRBarAct (M₁ := IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule.isPlusLocallyNilpotent Λ₂) ∘ₗ
    (TensorModule.mk _ _).symm.toLinearMap

/-- The associator `(M ⊗ V₁) ⊗ V₂ ≃ M ⊗ (V₁ ⊗ V₂)`. -/
abbrev assocHw : TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁) ⊗[𝕂] IrreducibleModule R 𝕧 Λ₂ ≃ₗ[𝕂]
    M ⊗[𝕂] TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂) :=
  TensorProduct.assoc 𝕂 M (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂)

theorem quasiRHexagonComparison_apply
    (z : TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁) ⊗[𝕂] IrreducibleModule R 𝕧 Λ₂) :
    quasiRHexagonComparison Λ₁ Λ₂ hR M (TensorModule.mk _ _ z) =
      TensorModule.mk _ _ (quasiRAct (M₁ := TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁))
        (IrreducibleModule.isPlusLocallyNilpotent Λ₂) (quasiRP.rTensor _
          ((assocHw Λ₁ Λ₂ M).symm ((quasiRBarW Λ₁ Λ₂).lTensor M
            (quasiRBarAct (M₁ := M) (isPlusLocallyNilpotent_tensorHw hR Λ₁ Λ₂)
              (assocHw Λ₁ Λ₂ M z)))))) := by
  rfl

theorem quasiRHexagonComparison_tmul_hwv (p : TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁)) :
    quasiRHexagonComparison Λ₁ Λ₂ hR M
        (TensorModule.mk _ _ (p ⊗ₜ[𝕂] IrreducibleModule.hwv R 𝕧 Λ₂)) =
      TensorModule.mk _ _ (p ⊗ₜ[𝕂] IrreducibleModule.hwv R 𝕧 Λ₂) := by
  set v := IrreducibleModule.hwv R 𝕧 Λ₂
  set j := tmulHwv (R := R) Λ₁ Λ₂
  have hv := fun ν hν x hx ↦ plusHom_smul_irreducibleHwv_eq_zero (R := R) Λ₂ (ν := ν) hν
    (x := x) hx
  -- the associator sends `p ⊗ v` to `(1 ⊗ j) p`
  have h1 : ∀ p : M ⊗[𝕂] IrreducibleModule R 𝕧 Λ₁,
      assocHw Λ₁ Λ₂ M (TensorModule.mk _ _ p ⊗ₜ[𝕂] v) = j.lTensor M p := by
    intro p
    induction p using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, TensorProduct.add_tmul, map_add, ha, hb, map_add]
    | tmul y x => rfl
  -- `1 ⊗ Θ̄_{V₁, V₂}` fixes the image of `1 ⊗ j`
  have h2 : ∀ w : M ⊗[𝕂] IrreducibleModule R 𝕧 Λ₁,
      (quasiRBarW Λ₁ Λ₂).lTensor M (j.lTensor M w) = j.lTensor M w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul y x =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      exact congrArg (y ⊗ₜ[𝕂] ·) (quasiRBarAct_tmul_of_highest
        (IrreducibleModule.isPlusLocallyNilpotent Λ₂) x hv)
  -- the inverse associator sends `(1 ⊗ j) w` to `w ⊗ v`
  have h3 : ∀ w : M ⊗[𝕂] IrreducibleModule R 𝕧 Λ₁,
      (assocHw Λ₁ Λ₂ M).symm (j.lTensor M w) = TensorModule.mk _ _ w ⊗ₜ[𝕂] v := by
    intro w
    rw [← h1, LinearEquiv.symm_apply_apply]
  obtain ⟨p, rfl⟩ := (TensorModule.mk M (IrreducibleModule R 𝕧 Λ₁)).surjective p
  rw [quasiRHexagonComparison_apply, h1, quasiRBarAct_lTensor_of_plus
    (IrreducibleModule.isPlusLocallyNilpotent Λ₁) (isPlusLocallyNilpotent_tensorHw hR Λ₁ Λ₂) j
    (tmulHwv_plusHom Λ₁ Λ₂), h2, h3, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, quasiRAct_quasiRBarAct]
  exact congrArg _ (quasiRAct_tmul_of_highest _ _ hv)

theorem quasiRHexagonComparison_eq_id : quasiRHexagonComparison Λ₁ Λ₂ hR M = LinearMap.id := by
  have hspan : Submodule.span (QuantumGroup R 𝕧) {IrreducibleModule.hwv R 𝕧 Λ₂} = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨u, rfl⟩ := IrreducibleModule.exists_smul_hwv_eq x
    exact Submodule.smul_mem _ u (Submodule.subset_span rfl)
  refine ext_tmul_of_span hspan fun p y hy ↦ ?_
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact quasiRHexagonComparison_tmul_hwv Λ₁ Λ₂ hR M p

/-- **Associativity of the quasi-R-matrix** on `M ⊗ V₁ ⊗ V₂`:
`Θ_{M ⊗ V₁, V₂} ∘ (Θ_{M, V₁} ⊗ 1) = Θ_{M, V₁ ⊗ V₂} ∘ (1 ⊗ Θ_{V₁, V₂})` (cf. [Lus] 4.2.2). -/
theorem quasiRAct_rTensor_quasiRAct
    (z : TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁) ⊗[𝕂] IrreducibleModule R 𝕧 Λ₂) :
    quasiRAct (M₁ := TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁))
        (IrreducibleModule.isPlusLocallyNilpotent Λ₂) (quasiRP.rTensor _ z) =
      (assocHw Λ₁ Λ₂ M).symm
        (quasiRAct (M₁ := M) (isPlusLocallyNilpotent_tensorHw hR Λ₁ Λ₂)
          ((quasiRW Λ₁ Λ₂).lTensor M (assocHw Λ₁ Λ₂ M z))) := by
  set r := (assocHw Λ₁ Λ₂ M).symm
    (quasiRAct (M₁ := M) (isPlusLocallyNilpotent_tensorHw hR Λ₁ Λ₂)
      ((quasiRW Λ₁ Λ₂).lTensor M (assocHw Λ₁ Λ₂ M z)))
  have hid : quasiRBarW (R := R) Λ₁ Λ₂ ∘ₗ quasiRW (R := R) Λ₁ Λ₂ = LinearMap.id :=
    LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact congrArg (TensorModule.mk _ _) (quasiRBarAct_quasiRAct _ _)
  have hr : (assocHw Λ₁ Λ₂ M).symm ((quasiRBarW Λ₁ Λ₂).lTensor M
      (quasiRBarAct (M₁ := M) (isPlusLocallyNilpotent_tensorHw hR Λ₁ Λ₂)
        (assocHw Λ₁ Λ₂ M r))) = z := by
    rw [LinearEquiv.apply_symm_apply, quasiRBarAct_quasiRAct, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hid, LinearMap.lTensor_id, LinearMap.id_apply,
      LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun (quasiRHexagonComparison_eq_id Λ₁ Λ₂ hR M) (TensorModule.mk _ _ r)
  rw [quasiRHexagonComparison_apply, hr, LinearMap.id_apply] at h
  exact (TensorModule.mk _ _).injective h

include hR in
/-- For `c ∈ V₁ ⊗ V₂` with `Θ_{V₁, V₂} d = c` and `c` invariant,
`Θ_{M ⊗ V₁, V₂} (Θ_{M, V₁} ⊗ 1) (m ⊗ d) = m ⊗ c` in `(M ⊗ V₁) ⊗ V₂`. -/
theorem quasiRAct_rTensor_quasiRAct_assoc_tmul (m : M)
    (d c : TensorModule 𝕂 (IrreducibleModule R 𝕧 Λ₁) (IrreducibleModule R 𝕧 Λ₂))
    (hd : quasiRW Λ₁ Λ₂ d = c)
    (hc : ∀ u : QuantumGroup R 𝕧, u • c = counit R 𝕧 u • c) :
    quasiRAct (M₁ := TensorModule 𝕂 M (IrreducibleModule R 𝕧 Λ₁))
        (IrreducibleModule.isPlusLocallyNilpotent Λ₂)
        (quasiRP.rTensor _ ((assocHw Λ₁ Λ₂ M).symm (m ⊗ₜ[𝕂] d))) =
      (assocHw Λ₁ Λ₂ M).symm (m ⊗ₜ[𝕂] c) := by
  rw [quasiRAct_rTensor_quasiRAct Λ₁ Λ₂ hR, LinearEquiv.apply_symm_apply,
    LinearMap.lTensor_tmul, hd]
  exact congrArg _ (quasiRAct_tmul_of_invariant (isPlusLocallyNilpotent_tensorHw hR Λ₁ Λ₂) m hc)

end Hexagon

end Categorification.Stendhal.QuantumDual
