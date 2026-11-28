/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.FirstWeightTensor
import LieLean.Algebra.QuantumGroup.CrystalBasis.Global.TensorLattice

/-!
# The classical tensor product `V₁ ⊗ ⋯ ⊗ Vₙ` at `q = 1`

Losev–Webster, arXiv:1303.1336v3, §3.2, condition (TPC2), asks for an isomorphism
`K⁰(gr 𝒞) ≅ V₁ ⊗ ⋯ ⊗ Vₙ` of `g^{⊕n}`-modules, where `Vⱼ` is the irreducible integrable module
of highest weight `νⱼ`. We model this target as the specialization at `q = 1` of the tensor
product of the integral forms `V_ℤ(νⱼ) = U⁻_ℤ u_{νⱼ}` (`hwIntegral`) of the quantum
irreducible modules over `𝒜 = ℤ[q, q⁻¹]`:

  `classicalTensor wt = ℚ ⊗[𝒜] (⨂[𝒜] j, V_ℤ(wt j))`,

with `𝒜 → ℚ` the evaluation `q ↦ 1` (`evalOne`).

The `j`-th copy of `g` acts through the divided powers `Eᵢ^{(N)}`, `Fᵢ^{(N)}` on the `j`-th
factor. These preserve `V_ℤ(λ)` (`dE_smul_mem_hwIntegral`, `dF_smul_mem_hwIntegral`, after
Kashiwara's (6.1.12)); the operators are their base changes. In the power datum
`CartanDatum.power` the pair `(j, i)` is the colour of these operators.

## Main definitions

* `evalOne`: the evaluation `ℤ[q, q⁻¹] → ℚ`, `q ↦ 1`.
* `FactorTensor wt`: the tensor product over `𝒜` of the lattices `V_ℤ(wt j)`.
* `classicalTensor wt`: its base change to `ℚ` along `evalOne`.
* `latticeDivE`, `latticeDivF`: `Eᵢ^{(N)}`, `Fᵢ^{(N)}` on `V_ℤ(λ)`.
* `atFactor wt j f`: an endomorphism `f` of `V_ℤ(wt j)` acting on the `j`-th tensor factor.
* `factorDivE`, `factorDivF`, `factorE`, `factorF`: the induced operators on
  `classicalTensor wt`.
* `factorWeightSpace wt μ`: the span of the pure tensors of weight vectors of weights `μ j`.

## Main results

* `factorDivE_comm_factorDivE`, `factorDivE_comm_factorDivF`, `factorDivF_comm_factorDivF`:
  operators on different factors commute.
* `factorDivE_mem_factorWeightSpace`, `factorDivF_mem_factorWeightSpace`: they shift the
  weight of their factor by `± N αᵢ`.
* `iSup_factorWeightSpace`: the weight spaces span `classicalTensor wt`.
-/

noncomputable section

namespace Categorification.Stendhal.ClassicalTensor

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop
open LusztigF PiTensorProduct
open scoped TensorProduct

local notation "𝕍" => (RatFunc.X : RatFunc ℚ)
local notation "𝕂" => RatFunc ℚ
local notation "LP" => LaurentPolynomial ℤ
local instance : NeZero 𝕍 := ⟨RatFunc.X_ne_zero⟩

/-- The evaluation `ℤ[q, q⁻¹] → ℚ` at `q = 1`. -/
def evalOne : LP →+* ℚ := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1

/-- `ℚ` as an `𝒜`-algebra through `q ↦ 1`. -/
local instance evalOneAlgebra : Algebra LP ℚ := evalOne.toAlgebra

variable {I Y : Type*} [Finite I] [DecidableEq I] [AddCommGroup Y]
    {D : LusztigCartanDatum I} {R : D.RootDatum Y}

local notation "V" => fun Λ : Dom R => IrreducibleModule R 𝕍 (Subtype.val Λ)

/-! ### Divided powers on `V_ℤ(λ)` -/

section Lattice

variable (Λ : Dom R)

/-- The `𝒜`-linear action of `u ∈ U_q` on `V_ℤ(λ)`, for `u` preserving `V_ℤ(λ)`. -/
def latticeAction (u : QuantumGroup R 𝕍) (hu : ∀ m ∈ hwIntegral Λ, u • m ∈ hwIntegral Λ) :
    Module.End LP (hwIntegral Λ) where
  toFun m := ⟨u • (m : V Λ), hu m m.2⟩
  map_add' m m' := Subtype.ext (smul_add u (m : V Λ) m')
  map_smul' c m := Subtype.ext <| by
    change u • (integralLaurentEval c • (m : V Λ)) = integralLaurentEval c • (u • (m : V Λ))
    exact smul_algebra_smul_comm _ _ _

@[simp] theorem latticeAction_apply (u : QuantumGroup R 𝕍)
    (hu : ∀ m ∈ hwIntegral Λ, u • m ∈ hwIntegral Λ) (m : hwIntegral Λ) :
    ((latticeAction Λ u hu m : hwIntegral Λ) : V Λ) = u • (m : V Λ) := rfl

/-- The divided power `Eᵢ^{(N)}` on `V_ℤ(λ)`. -/
def latticeDivE (hR : R.IsXRegular) (i : I) (N : ℕ) : Module.End LP (hwIntegral Λ) :=
  latticeAction Λ (qDivPow (𝕍 ^ D.d i) N (E R 𝕍 i))
    (fun _ hm => dE_smul_mem_hwIntegral hR Λ i N hm)

/-- The divided power `Fᵢ^{(N)}` on `V_ℤ(λ)`. -/
def latticeDivF (i : I) (N : ℕ) : Module.End LP (hwIntegral Λ) :=
  latticeAction Λ (qDivPow (𝕍 ^ D.d i) N (F R 𝕍 i))
    (fun _ hm => dF_smul_mem_hwIntegral Λ i N hm)

end Lattice

/-! ### The tensor product of the lattices and its specialization -/

variable {n : ℕ} (wt : Fin n → Dom R)

/-- The tensor product over `𝒜 = ℤ[q, q⁻¹]` of the lattices `V_ℤ(wt j)`. -/
abbrev FactorTensor := ⨂[LP] j, hwIntegral (wt j)

/-- The classical tensor product `V₁ ⊗ ⋯ ⊗ Vₙ`: the specialization `q = 1` of the tensor
product of the integral highest-weight lattices, `ℚ ⊗[𝒜] ⨂[𝒜] j, V_ℤ(wt j)`. -/
def classicalTensor : Type _ := ℚ ⊗[LP] FactorTensor wt

instance : AddCommGroup (classicalTensor wt) :=
  inferInstanceAs (AddCommGroup (ℚ ⊗[LP] FactorTensor wt))

instance : Module ℚ (classicalTensor wt) :=
  inferInstanceAs (Module ℚ (ℚ ⊗[LP] FactorTensor wt))

instance : Module LP (classicalTensor wt) :=
  inferInstanceAs (Module LP (ℚ ⊗[LP] FactorTensor wt))

instance : IsScalarTower LP ℚ (classicalTensor wt) :=
  inferInstanceAs (IsScalarTower LP ℚ (ℚ ⊗[LP] FactorTensor wt))

/-- The specialization `x ↦ 1 ⊗ x` of the integral tensor product. -/
def specialize : FactorTensor wt →ₗ[LP] classicalTensor wt :=
  TensorProduct.mk LP ℚ (FactorTensor wt) 1

/-- An endomorphism `f` of `V_ℤ(wt j)` acting on the `j`-th factor of `FactorTensor wt`. -/
def atFactor (j : Fin n) (f : Module.End LP (hwIntegral (wt j))) :
    Module.End LP (FactorTensor wt) :=
  PiTensorProduct.map (Function.update (fun _ => LinearMap.id) j f)

theorem atFactor_tprod (j : Fin n) (f : Module.End LP (hwIntegral (wt j)))
    (z : ∀ k, hwIntegral (wt k)) :
    atFactor wt j f (tprod LP z) = tprod LP (Function.update z j (f (z j))) := by
  rw [atFactor, map_tprod]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- Endomorphisms of different factors commute. -/
theorem atFactor_comm {j j' : Fin n} (h : j ≠ j') (f : Module.End LP (hwIntegral (wt j)))
    (g : Module.End LP (hwIntegral (wt j'))) :
    atFactor wt j f * atFactor wt j' g = atFactor wt j' g * atFactor wt j f := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, atFactor_tprod]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp [Function.update_of_ne h]
  · by_cases hk' : k = j'
    · subst hk'; simp [Function.update_of_ne (Ne.symm h)]
    · simp [Function.update_of_ne hk, Function.update_of_ne hk']

/-- Endomorphisms of the same factor compose. -/
theorem atFactor_mul (j : Fin n) (f g : Module.End LP (hwIntegral (wt j))) :
    atFactor wt j f * atFactor wt j g = atFactor wt j (f * g) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, atFactor_tprod]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- The base change to `classicalTensor wt` of an endomorphism of `FactorTensor wt`. -/
def specializeEnd (f : Module.End LP (FactorTensor wt)) : Module.End ℚ (classicalTensor wt) :=
  f.baseChange ℚ

theorem specializeEnd_specialize (f : Module.End LP (FactorTensor wt)) (x : FactorTensor wt) :
    specializeEnd wt f (specialize wt x) = specialize wt (f x) :=
  LinearMap.baseChange_tmul _ _ _

theorem specializeEnd_mul (f g : Module.End LP (FactorTensor wt)) :
    specializeEnd wt (f * g) = specializeEnd wt f * specializeEnd wt g :=
  LinearMap.baseChange_comp _ _

theorem specializeEnd_comm {f g : Module.End LP (FactorTensor wt)} (h : f * g = g * f) :
    specializeEnd wt f * specializeEnd wt g = specializeEnd wt g * specializeEnd wt f := by
  rw [← specializeEnd_mul, h, specializeEnd_mul]

/-! ### The operators of `g^{⊕n}` -/

/-- `Eᵢ^{(N)}` on the `j`-th factor of `V₁ ⊗ ⋯ ⊗ Vₙ` at `q = 1` (colour `(j, i)`). -/
def factorDivE (hR : R.IsXRegular) (j : Fin n) (i : I) (N : ℕ) :
    Module.End ℚ (classicalTensor wt) :=
  specializeEnd wt (atFactor wt j (latticeDivE (wt j) hR i N))

/-- `Fᵢ^{(N)}` on the `j`-th factor of `V₁ ⊗ ⋯ ⊗ Vₙ` at `q = 1` (colour `(j, i)`). -/
def factorDivF (j : Fin n) (i : I) (N : ℕ) : Module.End ℚ (classicalTensor wt) :=
  specializeEnd wt (atFactor wt j (latticeDivF (wt j) i N))

/-- `Eᵢ` on the `j`-th factor at `q = 1`. -/
abbrev factorE (hR : R.IsXRegular) (j : Fin n) (i : I) : Module.End ℚ (classicalTensor wt) :=
  factorDivE wt hR j i 1

/-- `Fᵢ` on the `j`-th factor at `q = 1`. -/
abbrev factorF (j : Fin n) (i : I) : Module.End ℚ (classicalTensor wt) :=
  factorDivF wt j i 1

theorem latticeDivE_one_apply (hR : R.IsXRegular) (j : Fin n) (i : I) (m : hwIntegral (wt j)) :
    ((latticeDivE (wt j) hR i 1 m : hwIntegral (wt j)) : V (wt j)) = E R 𝕍 i • (m : V (wt j)) := by
  rw [latticeDivE, latticeAction_apply]
  simp [qDivPow, qFactorial, qInt]

theorem latticeDivF_one_apply (j : Fin n) (i : I) (m : hwIntegral (wt j)) :
    ((latticeDivF (wt j) i 1 m : hwIntegral (wt j)) : V (wt j)) = F R 𝕍 i • (m : V (wt j)) := by
  rw [latticeDivF, latticeAction_apply]
  simp [qDivPow, qFactorial, qInt]

theorem factorDivE_specialize_tprod (hR : R.IsXRegular) (j : Fin n) (i : I) (N : ℕ)
    (z : ∀ k, hwIntegral (wt k)) :
    factorDivE wt hR j i N (specialize wt (tprod LP z)) =
      specialize wt (tprod LP (Function.update z j (latticeDivE (wt j) hR i N (z j)))) := by
  rw [factorDivE, specializeEnd_specialize, atFactor_tprod]

theorem factorDivF_specialize_tprod (j : Fin n) (i : I) (N : ℕ) (z : ∀ k, hwIntegral (wt k)) :
    factorDivF wt j i N (specialize wt (tprod LP z)) =
      specialize wt (tprod LP (Function.update z j (latticeDivF (wt j) i N (z j)))) := by
  rw [factorDivF, specializeEnd_specialize, atFactor_tprod]

/-- Divided powers `Eᵢ^{(N)}`, `E_{i'}^{(N')}` on different factors commute. -/
theorem factorDivE_comm_factorDivE (hR : R.IsXRegular) {j j' : Fin n} (h : j ≠ j')
    (i i' : I) (N N' : ℕ) :
    factorDivE wt hR j i N * factorDivE wt hR j' i' N' =
      factorDivE wt hR j' i' N' * factorDivE wt hR j i N :=
  specializeEnd_comm wt (atFactor_comm wt h _ _)

/-- Divided powers `Eᵢ^{(N)}`, `F_{i'}^{(N')}` on different factors commute. -/
theorem factorDivE_comm_factorDivF (hR : R.IsXRegular) {j j' : Fin n} (h : j ≠ j')
    (i i' : I) (N N' : ℕ) :
    factorDivE wt hR j i N * factorDivF wt j' i' N' =
      factorDivF wt j' i' N' * factorDivE wt hR j i N :=
  specializeEnd_comm wt (atFactor_comm wt h _ _)

/-- Divided powers `Fᵢ^{(N)}`, `F_{i'}^{(N')}` on different factors commute. -/
theorem factorDivF_comm_factorDivF {j j' : Fin n} (h : j ≠ j') (i i' : I) (N N' : ℕ) :
    factorDivF wt j i N * factorDivF wt j' i' N' =
      factorDivF wt j' i' N' * factorDivF wt j i N :=
  specializeEnd_comm wt (atFactor_comm wt h _ _)

/-! ### Weight spaces -/

local notation "W" => Y →+ ℤ

/-- The weight space of `V₁ ⊗ ⋯ ⊗ Vₙ` for the `g^{⊕n}`-weight `μ = (μ₁, …, μₙ)`: the span of
the specialized pure tensors of lattice vectors of weights `μ j`. -/
def factorWeightSpace (μ : Fin n → W) : Submodule ℚ (classicalTensor wt) :=
  Submodule.span ℚ {x | ∃ z : ∀ k, hwIntegral (wt k),
    (∀ k, (z k : V (wt k)) ∈ QuantumGroup.weightSpace R 𝕍 (V (wt k)) (μ k)) ∧
      x = specialize wt (tprod LP z)}

theorem specialize_tprod_mem_factorWeightSpace {μ : Fin n → W} (z : ∀ k, hwIntegral (wt k))
    (hz : ∀ k, (z k : V (wt k)) ∈ QuantumGroup.weightSpace R 𝕍 (V (wt k)) (μ k)) :
    specialize wt (tprod LP z) ∈ factorWeightSpace wt μ :=
  Submodule.subset_span ⟨z, hz, rfl⟩

/-- An operator acting on the `j`-th factor and shifting weights there by `δ` shifts
`factorWeightSpace` accordingly. -/
theorem specializeEnd_atFactor_mem (j : Fin n) (f : Module.End LP (hwIntegral (wt j))) (δ : W)
    (hf : ∀ (m : hwIntegral (wt j)) (ν : W),
      (m : V (wt j)) ∈ QuantumGroup.weightSpace R 𝕍 (V (wt j)) ν →
      (f m : V (wt j)) ∈ QuantumGroup.weightSpace R 𝕍 (V (wt j)) (ν + δ))
    {μ : Fin n → W} {x : classicalTensor wt} (hx : x ∈ factorWeightSpace wt μ) :
    specializeEnd wt (atFactor wt j f) x ∈
      factorWeightSpace wt (Function.update μ j (μ j + δ)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [specializeEnd_specialize, atFactor_tprod]
    refine specialize_tprod_mem_factorWeightSpace wt _ fun k => ?_
    by_cases hk : k = j
    · subst hk; simpa using hf _ _ (hz k)
    · simpa [Function.update_of_ne hk] using hz k
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- `Eᵢ^{(N)}` on factor `j` raises the `j`-th weight by `N αᵢ`. -/
theorem factorDivE_mem_factorWeightSpace (hR : R.IsXRegular) (j : Fin n) (i : I) (N : ℕ)
    {μ : Fin n → W} {x : classicalTensor wt} (hx : x ∈ factorWeightSpace wt μ) :
    factorDivE wt hR j i N x ∈
      factorWeightSpace wt (Function.update μ j (μ j + N • R.root i)) :=
  specializeEnd_atFactor_mem wt j _ _
    (fun _ _ hm => qDivPow_E_smul_mem_weightSpace hm i N) hx

/-- `Fᵢ^{(N)}` on factor `j` lowers the `j`-th weight by `N αᵢ`. -/
theorem factorDivF_mem_factorWeightSpace (j : Fin n) (i : I) (N : ℕ)
    {μ : Fin n → W} {x : classicalTensor wt} (hx : x ∈ factorWeightSpace wt μ) :
    factorDivF wt j i N x ∈
      factorWeightSpace wt (Function.update μ j (μ j + -(N • R.root i))) :=
  specializeEnd_atFactor_mem wt j _ _
    (fun _ _ hm => by
      rw [← sub_eq_add_neg]; exact qDivPow_F_smul_mem_weightSpace hm i N) hx

/-- The weight vectors of `V_ℤ(λ)`. -/
def latticeWeightVectors (Λ : Dom R) : Set (hwIntegral Λ) :=
  {m | ∃ ν : W, (m : V Λ) ∈ QuantumGroup.weightSpace R 𝕍 (V Λ) ν}

/-- `V_ℤ(λ)` is spanned over `𝒜` by its weight vectors (it is the `𝒜`-span of the
`F_w u_λ`, `evq_mem_hwLaurentLattice`). -/
theorem span_latticeWeightVectors (Λ : Dom R) :
    Submodule.span LP (latticeWeightVectors Λ) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  let φ : hwIntegral Λ →ₗ[ℤ] V Λ := (hwIntegral Λ).subtype.toAddMonoidHom.toIntLinearMap
  have hgen : {m | ∃ (k : ℤ), ∃ s ∈ {m | ∃ w : List (I × ℕ),
      m = Modified.fPow R w • IrreducibleModule.hwv R 𝕍 Λ.1}, m = (𝕍 ^ k) • s} ⊆
      φ '' latticeWeightVectors Λ := by
    rintro _ ⟨k, _, ⟨w, rfl⟩, rfl⟩
    have hmem : (𝕍 ^ k) • (Modified.fPow R w • IrreducibleModule.hwv R 𝕍 Λ.1) ∈
        hwIntegral Λ := by
      have := (hwIntegral Λ).smul_mem (LaurentPolynomial.T k : LP)
        (fPow_smul_hwv_mem_hwIntegral Λ w)
      rwa [hw_laurent_smul_eq, integralLaurentEval_T] at this
    refine ⟨⟨_, hmem⟩, ⟨_, Submodule.smul_mem _ _
      (Modified.smul_mem_weightSpace_of_mem_adWeightSpace (Modified.fPow_mem w)
        IrreducibleModule.hwv_mem_weightSpace)⟩, rfl⟩
  obtain ⟨x, hx, hxy⟩ := y.2
  have hy : (y : V Λ) ∈ (Submodule.span ℤ (latticeWeightVectors Λ)).map φ := by
    rw [Submodule.map_span, ← hxy]
    exact Submodule.span_mono hgen (evq_mem_hwLaurentLattice Λ hx)
  obtain ⟨y', hy', hφ⟩ := hy
  rw [← Subtype.ext hφ]
  exact Submodule.span_le_restrictScalars ℤ LP _ hy'

/-- The weight spaces `factorWeightSpace wt μ` span `V₁ ⊗ ⋯ ⊗ Vₙ`. -/
theorem iSup_factorWeightSpace : ⨆ μ : Fin n → W, factorWeightSpace wt μ = ⊤ := by
  set S := ⨆ μ : Fin n → W, factorWeightSpace wt μ
  have hspan : Submodule.span LP (Set.range fun z : ∀ k, latticeWeightVectors (wt k) =>
      tprod LP (fun k => (z k : hwIntegral (wt k)))) = ⊤ :=
    PiTensorProduct.submodule_span_eq_top (g := fun k (m : latticeWeightVectors (wt k)) =>
      (m : hwIntegral (wt k))) fun k => by
        rw [Subtype.range_coe]; exact span_latticeWeightVectors (wt k)
  have hspec : ∀ y : FactorTensor wt, specialize wt y ∈ S := by
    intro y
    have hle : Submodule.span LP (Set.range fun z : ∀ k, latticeWeightVectors (wt k) =>
        tprod LP (fun k => (z k : hwIntegral (wt k)))) ≤
        (S.restrictScalars LP).comap (specialize wt) := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      choose ν hν using fun k => (z k).2
      exact Submodule.mem_iSup_of_mem ν
        (specialize_tprod_mem_factorWeightSpace wt _ fun k => hν k)
    exact hle (hspan ▸ Submodule.mem_top)
  rw [eq_top_iff]
  rintro (x : ℚ ⊗[LP] FactorTensor wt) -
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    have : a ⊗ₜ[LP] y = a • specialize wt y := by
      change a ⊗ₜ[LP] y = a • ((1 : ℚ) ⊗ₜ[LP] y)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact S.smul_mem a (hspec y)
  | add x y hx hy => exact add_mem hx hy

end Categorification.Stendhal.ClassicalTensor
