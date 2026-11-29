/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.ClassicalHighestWeight
import Categorification.TensorProductCategorification.PowerXRegular
import LieLean.Algebra.QuantumGroup.ChangeOfRings.HighestWeightClassical

/-!
# The irreducible `g^{⊕ℓ}`-module of highest weight `(λ₁, …, λ_ℓ)`

Losev–Webster, arXiv:1303.1336v3, §3.2, condition (TPC2), and Webster, arXiv:1309.3796v3,
Corollary 5.27, identify the complexified Grothendieck group of the associated graded category
of a tensor product categorification with `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` as a module over `g^{⊕ℓ}`. On the
categorical side the action is the one of the power datum `CartanDatum.power`, whose cyclotomic
`K₀` is the irreducible module of highest weight `Λ = (λ₁, …, λ_ℓ)` (`projectiveClassicalEquiv`).
This file identifies that module with the tensor product.

The `j`-th copy of `U_q(g)` acts on the `j`-th factor of `V_q(λ₁) ⊗ ⋯ ⊗ V_q(λ_ℓ)`; these actions
satisfy the relations of `U_q(g^{⊕ℓ})` (`powerTensorRelations`), so the tensor product is a
`U_q(g^{⊕ℓ})`-module. The tensor product `u₁ ⊗ ⋯ ⊗ u_ℓ` of the highest weight vectors is
primitive of weight `Λ`, which gives a `U_q(g^{⊕ℓ})`-linear map `Φ : V_q(Λ) → ⊗ⱼ V_q(λⱼ)`
(`powerTensorMap`); it is injective since `V_q(Λ)` is simple. It maps the integral form
`V_𝒜(Λ)` onto the `𝒜`-span of the tensors of lattice vectors, which is the tensor product
`⊗_𝒜 V_𝒜(λⱼ)` of the free `𝒜`-modules `V_𝒜(λⱼ)`.

## Main definitions

* `factorEnd`: an endomorphism of one factor acting on a tensor product.
* `powerTensorAction`: the action of `U_q(g^{⊕ℓ})` on `⊗ⱼ V_q(λⱼ)`.
* `powerIntegralEquiv`: the `𝒜`-linear isomorphism `V_𝒜(Λ) ≅ ⊗_𝒜 V_𝒜(λⱼ)`.
* `powerClassicalEquiv`: its specialization at `q = 1`, `V₁(Λ) ≅ V₁(λ₁) ⊗ ⋯ ⊗ V₁(λ_ℓ)`.
* `powerDominantClassicalEquiv`: the same for the cyclotomic dominant weights
  (`KLR.CycKLR.dominantWeight`) of the power datum and of its factors.

## Main results

* `powerClassicalEquiv_hwv`: the highest weight vector goes to the tensor of highest weight
  vectors.
* `powerClassicalEquiv_divF`, `powerClassicalEquiv_divE`: the divided powers
  `F_{(j,i)}^{(N)}`, `E_{(j,i)}^{(N)}` of `g^{⊕ℓ}` correspond to `Fᵢ^{(N)}`, `Eᵢ^{(N)}` on the
  `j`-th factor.
-/

noncomputable section

namespace Categorification.Stendhal.ClassicalTensor

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF PiTensorProduct
open Categorification.TensorProductCategorification
open scoped TensorProduct

/-! ### Endomorphisms of one tensor factor -/

section Factor

variable {K : Type*} [Field K] {n : ℕ} (M : Fin n → Type*) [∀ j, AddCommGroup (M j)]
  [∀ j, Module K (M j)]

theorem update_one_mul_update_one (j : Fin n) (f g : Module.End K (M j)) :
    (fun k => Function.update (fun k => (1 : Module.End K (M k))) j f k *
      Function.update (fun k => (1 : Module.End K (M k))) j g k) =
      Function.update (fun k => (1 : Module.End K (M k))) j (f * g) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- An endomorphism of the `j`-th factor acting on `⨂ₖ M k`. -/
def factorEnd (j : Fin n) : Module.End K (M j) →ₐ[K] Module.End K (⨂[K] k, M k) where
  toFun f := PiTensorProduct.map (Function.update (fun k => (1 : Module.End K (M k))) j f)
  map_one' := by
    rw [Function.update_eq_self_iff.2 rfl]
    exact PiTensorProduct.map_one
  map_mul' f g := by
    rw [← PiTensorProduct.map_mul, update_one_mul_update_one]
  map_zero' := by
    have := (PiTensorProduct.mapMultilinear K M M).map_update_zero
      (fun k => (1 : Module.End K (M k))) j
    simp only [PiTensorProduct.mapMultilinear_apply] at this
    exact this
  map_add' f g := by
    have := (PiTensorProduct.mapMultilinear K M M).map_update_add
      (fun k => (1 : Module.End K (M k))) j f g
    simp only [PiTensorProduct.mapMultilinear_apply] at this
    exact this
  commutes' c := by
    have := (PiTensorProduct.mapMultilinear K M M).map_update_smul
      (fun k => (1 : Module.End K (M k))) j c 1
    simp only [PiTensorProduct.mapMultilinear_apply] at this
    rw [Function.update_eq_self_iff.2 rfl, PiTensorProduct.map_one] at this
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact this

theorem factorEnd_apply (j : Fin n) (f : Module.End K (M j)) :
    factorEnd M j f =
      PiTensorProduct.map (Function.update (fun k => (1 : Module.End K (M k))) j f) := rfl

theorem factorEnd_tprod (j : Fin n) (f : Module.End K (M j)) (z : ∀ k, M k) :
    factorEnd M j f (tprod K z) = tprod K (Function.update z j (f (z j))) := by
  rw [factorEnd_apply, map_tprod]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- Endomorphisms of different factors commute. -/
theorem factorEnd_comm {j j' : Fin n} (h : j ≠ j') (f : Module.End K (M j))
    (g : Module.End K (M j')) :
    factorEnd M j f * factorEnd M j' g = factorEnd M j' g * factorEnd M j f := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, factorEnd_tprod]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp [Function.update_of_ne h]
  · by_cases hk' : k = j'
    · subst hk'; simp [Function.update_of_ne (Ne.symm h)]
    · simp [Function.update_of_ne hk, Function.update_of_ne hk']

theorem map_mul_factorEnd (g : ∀ k, Module.End K (M k)) (j : Fin n) (f : Module.End K (M j)) :
    PiTensorProduct.map g * factorEnd M j f =
      PiTensorProduct.map (Function.update g j (g j * f)) := by
  rw [factorEnd_apply, ← PiTensorProduct.map_mul]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

theorem factorEnd_mul_map (g : ∀ k, Module.End K (M k)) (j : Fin n) (f : Module.End K (M j)) :
    factorEnd M j f * PiTensorProduct.map g =
      PiTensorProduct.map (Function.update g j (f * g j)) := by
  rw [factorEnd_apply, ← PiTensorProduct.map_mul]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

theorem map_update_smul_end (g : ∀ k, Module.End K (M k)) (j : Fin n) (c : K)
    (f : Module.End K (M j)) :
    PiTensorProduct.map (Function.update g j (c • f)) =
      c • PiTensorProduct.map (Function.update g j f) := by
  have := (PiTensorProduct.mapMultilinear K M M).map_update_smul g j c f
  simp only [PiTensorProduct.mapMultilinear_apply] at this
  exact this

end Factor

/-! ### The power datum -/

local notation "𝕍" => (RatFunc.X : RatFunc ℚ)
local notation "𝕂" => RatFunc ℚ
local notation "LP" => LaurentPolynomial ℤ
local instance : NeZero 𝕍 := ⟨RatFunc.X_ne_zero⟩

section PowerDatum

variable {I : Type*} {C : Categorification.QuantumGroup.CartanDatum I} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (RD : Categorification.QuantumGroup.UDot.WeightDatum C X Y)
  (ℓ : ℕ)

theorem toLusztig_power_d (a : Fin ℓ × I) : (C.power ℓ).toLusztig.d a = C.toLusztig.d a.2 := by
  simp [LusztigCartanDatum.d, Categorification.QuantumGroup.CartanDatum.toLusztig]

theorem toLusztig_power_cartanMatrix (a b : Fin ℓ × I) :
    (C.power ℓ).toLusztig.cartanMatrix a b =
      if a.1 = b.1 then C.toLusztig.cartanMatrix a.2 b.2 else 0 := by
  by_cases h : a.1 = b.1 <;>
    simp [LusztigCartanDatum.cartanMatrix, Categorification.QuantumGroup.CartanDatum.toLusztig, h]

theorem projectiveRootDatum_power_root (a : Fin ℓ × I) (μ : Fin ℓ → Y) :
    (KLR.CycKLR.projectiveRootDatum (RD.power ℓ)).root a μ =
      (KLR.CycKLR.projectiveRootDatum RD).root a.2 (μ a.1) := by
  change (∑ x, RD.pair (μ x) ((Pi.single a.1 (RD.iX a.2) : Fin ℓ → X) x)) =
    RD.pair (μ a.1) (RD.iX a.2)
  rw [Finset.sum_eq_single a.1 (fun x _ hx => by simp [hx]) (by simp)]
  simp

theorem projectiveRootDatum_power_ktilde (a : Fin ℓ × I) :
    ktilde (KLR.CycKLR.projectiveRootDatum (RD.power ℓ)) a =
      Pi.single a.1 (ktilde (KLR.CycKLR.projectiveRootDatum RD) a.2) := by
  rw [ktilde, ktilde, toLusztig_power_d]
  change C.toLusztig.d a.2 • (Pi.single a.1 (RD.iY a.2) : Fin ℓ → Y) =
    (Pi.single a.1 (C.toLusztig.d a.2 • RD.iY a.2) : Fin ℓ → Y)
  funext k
  by_cases hk : k = a.1
  · subst hk; simp
  · simp [Pi.single_eq_of_ne hk]

end PowerDatum

/-! ### The action of `U_q(g^{⊕ℓ})` on `⊗ⱼ V_q(λⱼ)` -/

section Action

variable {I : Type*} [DecidableEq I] {C : Categorification.QuantumGroup.CartanDatum I}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (RD : Categorification.QuantumGroup.UDot.WeightDatum C X Y) {ℓ : ℕ}
  (wt : Fin ℓ → Dom (KLR.CycKLR.projectiveRootDatum RD))

local notation "Rg" => KLR.CycKLR.projectiveRootDatum RD
local notation "Rp" => KLR.CycKLR.projectiveRootDatum (RD.power ℓ)
local notation "Vf" => fun j : Fin ℓ => IrreducibleModule (KLR.CycKLR.projectiveRootDatum RD) 𝕍
  (Subtype.val (wt j))
local notation "TS" => FirstWeight.TensorSpace wt

/-- `U_q(g)` acting on the `j`-th factor of `⊗ⱼ V_q(λⱼ)`. -/
def factorAction (j : Fin ℓ) : QuantumGroup Rg 𝕍 →ₐ[𝕂] Module.End 𝕂 TS :=
  (factorEnd Vf j).comp (Algebra.lsmul 𝕂 𝕂 (Vf j))

theorem factorAction_tprod (j : Fin ℓ) (u : QuantumGroup Rg 𝕍) (z : ∀ k, Vf k) :
    factorAction RD wt j u (tprod 𝕂 z) = tprod 𝕂 (Function.update z j (u • z j)) := by
  rw [factorAction, AlgHom.comp_apply, factorEnd_tprod]
  rfl

theorem factorAction_comm {j j' : Fin ℓ} (h : j ≠ j') (u u' : QuantumGroup Rg 𝕍) :
    factorAction RD wt j u * factorAction RD wt j' u' =
      factorAction RD wt j' u' * factorAction RD wt j u :=
  factorEnd_comm _ h _ _

/-- The torus `K_μ = K_{μ₁} ⊗ ⋯ ⊗ K_{μ_ℓ}` of `U_q(g^{⊕ℓ})` on `⊗ⱼ V_q(λⱼ)`. -/
def powerTorus : Multiplicative (Fin ℓ → Y) →* Module.End 𝕂 TS where
  toFun μ := PiTensorProduct.map fun j => Algebra.lsmul 𝕂 𝕂 (Vf j) (K Rg 𝕍 (μ.toAdd j))
  map_one' := by
    simp only [toAdd_one, Pi.zero_apply, K_zero, map_one]
    exact PiTensorProduct.map_one
  map_mul' μ ν := by
    rw [← PiTensorProduct.map_mul]
    congr 1
    funext j
    rw [toAdd_mul, Pi.add_apply, ← K_add, map_mul]

theorem powerTorus_apply (μ : Fin ℓ → Y) :
    powerTorus RD wt (.ofAdd μ) =
      PiTensorProduct.map fun j => Algebra.lsmul 𝕂 𝕂 (Vf j) (K Rg 𝕍 (μ j)) := rfl

theorem powerTorus_single (j : Fin ℓ) (ν : Y) :
    powerTorus RD wt (.ofAdd (Pi.single j ν)) = factorAction RD wt j (K Rg 𝕍 ν) := by
  rw [powerTorus_apply, factorAction, AlgHom.comp_apply, factorEnd_apply]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]

theorem qSerre_one {B : Type*} [Ring B] [Algebra 𝕂 B] (q : 𝕂) (x y : B) :
    qSerre q 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]

/-- **The factor actions satisfy the relations of `U_q(g^{⊕ℓ})`**: colour `(j, i)` acts by
`Eᵢ`, `Fᵢ` on the `j`-th factor, and `K_μ` by `K_{μ₁} ⊗ ⋯ ⊗ K_{μ_ℓ}`. Colours in different
copies commute, which is the Serre relation for `a_{(j,i),(j',i')} = 0`. -/
theorem powerTensorRelations :
    Relations Rp 𝕍 (fun a => factorAction RD wt a.1 (E Rg 𝕍 a.2))
      (fun a => factorAction RD wt a.1 (F Rg 𝕍 a.2)) (powerTorus RD wt) where
  K_mul_E μ a := by
    rw [powerTorus_apply, factorAction, AlgHom.comp_apply, map_mul_factorEnd, factorEnd_mul_map,
      ← map_mul, K_mul_E, map_smul, map_update_smul_end, map_mul,
      projectiveRootDatum_power_root]
  K_mul_F μ a := by
    rw [powerTorus_apply, factorAction, AlgHom.comp_apply, map_mul_factorEnd, factorEnd_mul_map,
      ← map_mul, K_mul_F, map_smul, map_update_smul_end, map_mul,
      projectiveRootDatum_power_root]
  E_mul_F a b := by
    obtain ⟨j, i⟩ := a
    obtain ⟨j', i'⟩ := b
    by_cases hj : j = j'
    · subst hj
      simp only
      rw [← map_mul, ← map_mul, ← map_sub (factorAction RD wt j), E_mul_F_sub]
      by_cases hi : i = i'
      · subst hi
        rw [ite_eq_left rfl, ite_eq_left rfl, projectiveRootDatum_power_ktilde, ← Pi.single_neg,
          powerTorus_single, powerTorus_single, toLusztig_power_d, map_smul, map_sub]
      · rw [ite_eq_right hi, ite_eq_right (fun h => hi (Prod.ext_iff.1 h).2), map_zero]
    · simp only
      rw [factorAction_comm RD wt hj, sub_self,
        ite_eq_right (fun h => hj (Prod.ext_iff.1 h).1)]
  serre_E a b hab := by
    obtain ⟨j, i⟩ := a
    obtain ⟨j', i'⟩ := b
    by_cases hj : j = j'
    · subst hj
      have hi : i ≠ i' := fun h => hab (by rw [h])
      simp only
      rw [toLusztig_power_d, toLusztig_power_cartanMatrix, ite_eq_left rfl, ← map_qSerre,
        serre_E _ _ hi, map_zero]
    · simp only
      rw [toLusztig_power_cartanMatrix, ite_eq_right hj, sub_zero, Int.toNat_one, qSerre_one,
        factorAction_comm RD wt hj, sub_self]
  serre_F a b hab := by
    obtain ⟨j, i⟩ := a
    obtain ⟨j', i'⟩ := b
    by_cases hj : j = j'
    · subst hj
      have hi : i ≠ i' := fun h => hab (by rw [h])
      simp only
      rw [toLusztig_power_d, toLusztig_power_cartanMatrix, ite_eq_left rfl, ← map_qSerre,
        serre_F _ _ hi, map_zero]
    · simp only
      rw [toLusztig_power_cartanMatrix, ite_eq_right hj, sub_zero, Int.toNat_one, qSerre_one,
        factorAction_comm RD wt hj, sub_self]

/-- The action of `U_q(g^{⊕ℓ})` on `⊗ⱼ V_q(λⱼ)`. -/
def powerTensorAction : QuantumGroup Rp 𝕍 →ₐ[𝕂] Module.End 𝕂 TS :=
  QuantumGroup.lift (powerTensorRelations RD wt)

end Action

/-! ### The integral form `V_𝒜(λ)` -/

section Lattice

variable {I' Y' : Type*} [Finite I'] [DecidableEq I'] [AddCommGroup Y'] {D : LusztigCartanDatum I'}
  {R : D.RootDatum Y'}

/-- `V_𝒜(λ)` lies in every `𝒜`-submodule of `V_q(λ)` that contains `u_λ` and is stable under
the divided powers `Fᵢ^{(n)}`. -/
theorem hwIntegral_le_of_stable (Λ : Dom R) (N : Submodule LP (IrreducibleModule R 𝕍 Λ.1))
    (h0 : IrreducibleModule.hwv R 𝕍 Λ.1 ∈ N)
    (hF : ∀ (i : I') (n : ℕ) (x : IrreducibleModule R 𝕍 Λ.1), x ∈ N →
      qDivPow (𝕍 ^ D.d i) n (F R 𝕍 i) • x ∈ N) :
    hwIntegral Λ ≤ N := by
  have hw : ∀ w : List (I' × ℕ), Modified.fPow R w • IrreducibleModule.hwv R 𝕍 Λ.1 ∈ N := by
    intro w
    induction w with
    | nil => rw [Modified.fPow_nil, one_smul]; exact h0
    | cons p w ih => rw [Modified.fPow_cons, mul_smul]; exact hF _ _ _ ih
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine (Submodule.span_le (p := N.restrictScalars ℤ)).2 ?_ (evq_mem_hwLaurentLattice Λ hy)
  rintro _ ⟨k, _, ⟨w, rfl⟩, rfl⟩
  have := N.smul_mem (LaurentPolynomial.T k : LP) (hw w)
  rwa [hw_laurent_smul_eq, LusztigF.integralLaurentEval_T] at this

theorem laurent_linearIndependent {M J : Type*} [AddCommGroup M] [Module 𝕂 M] [Module LP M]
    (h : ∀ (c : LP) (x : M), c • x = integralLaurentEval c • x) {b : J → M}
    (hb : LinearIndependent 𝕂 b) : LinearIndependent LP b := by
  rw [linearIndependent_iff'] at hb ⊢
  intro s c hs j hj
  apply integralLaurentEval_injective
  rw [map_zero]
  apply hb s (fun i => integralLaurentEval (c i)) _ j hj
  simpa only [← h] using hs

variable {n : ℕ} (wt : Fin n → Dom R)

/-- The tensor product of lattice vectors, as an `𝒜`-multilinear map into `⊗ⱼ V_q(λⱼ)`. -/
def latticeTprod :
    MultilinearMap LP (fun j => hwIntegral (wt j)) (FirstWeight.TensorSpace wt) where
  toFun z := tprod 𝕂 fun j => (z j : IrreducibleModule R 𝕍 (wt j).1)
  map_update_add' z j x y := by
    have h : ∀ w : hwIntegral (wt j), (fun k => ((Function.update z j w k : hwIntegral (wt k)) :
        IrreducibleModule R 𝕍 (wt k).1)) =
        Function.update (fun k => (z k : IrreducibleModule R 𝕍 (wt k).1)) j
          (w : IrreducibleModule R 𝕍 (wt j).1) := fun w => funext fun k =>
      Function.apply_update (fun k (m : hwIntegral (wt k)) => (m : IrreducibleModule R 𝕍 (wt k).1))
        z j w k
    simp only [h, Submodule.coe_add, MultilinearMap.map_update_add]
  map_update_smul' z j c x := by
    have h : ∀ w : hwIntegral (wt j), (fun k => ((Function.update z j w k : hwIntegral (wt k)) :
        IrreducibleModule R 𝕍 (wt k).1)) =
        Function.update (fun k => (z k : IrreducibleModule R 𝕍 (wt k).1)) j
          (w : IrreducibleModule R 𝕍 (wt j).1) := fun w => funext fun k =>
      Function.apply_update (fun k (m : hwIntegral (wt k)) => (m : IrreducibleModule R 𝕍 (wt k).1))
        z j w k
    simp only [h, Submodule.coe_smul, hw_laurent_smul_eq, MultilinearMap.map_update_smul]
    rfl

/-- The natural map `⊗_𝒜 V_𝒜(λⱼ) → ⊗_{𝕂} V_q(λⱼ)`. -/
def latticeTensorMap : FactorTensor wt →ₗ[LP] FirstWeight.TensorSpace wt :=
  PiTensorProduct.lift (latticeTprod wt)

theorem latticeTensorMap_tprod (z : ∀ j, hwIntegral (wt j)) :
    latticeTensorMap wt (tprod LP z) = tprod 𝕂 fun j => (z j : IrreducibleModule R 𝕍 (wt j).1) :=
  PiTensorProduct.lift.tprod z

/-- `⊗_𝒜 V_𝒜(λⱼ) → ⊗_{𝕂} V_q(λⱼ)` is injective: it sends the tensor products of the
`𝒜`-bases `hwIntegralBasis` to the tensor products of the `𝕂`-bases `canonicalBasisHWBasis`. -/
theorem latticeTensorMap_injective (hR : R.IsXRegular) :
    Function.Injective (latticeTensorMap wt) := by
  let bL := Basis.piTensorProduct fun j => hwIntegralBasis hR (wt j)
  let bK := Basis.piTensorProduct fun j => canonicalBasisHWBasis (wt j) hR
  have hθ : latticeTensorMap wt ∘ bL = bK := by
    funext p
    simp only [Function.comp_apply, bL, bK, Basis.piTensorProduct_apply, latticeTensorMap_tprod,
      coe_hwIntegralBasis, canonicalBasisHWBasis_apply]
  have hli : LinearIndependent LP (latticeTensorMap wt ∘ bL) := by
    rw [hθ]
    exact laurent_linearIndependent (fun _ _ => rfl) bK.linearIndependent
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  have h2 : Finsupp.linearCombination LP (latticeTensorMap wt ∘ bL) (bL.repr t) = 0 := by
    rw [← Finsupp.apply_linearCombination, bL.linearCombination_repr, ht]
  rw [← bL.linearCombination_repr t, linearIndependent_iff.1 hli _ h2, map_zero]

theorem range_latticeTensorMap :
    LinearMap.range (latticeTensorMap wt) = FirstWeight.integralTensor wt := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using PiTensorProduct.induction_on with
    | smul_tprod c z =>
      rw [map_smul, latticeTensorMap_tprod]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, fun j => (z j).2, rfl⟩)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨tprod LP fun j => ⟨z j, hz j⟩, latticeTensorMap_tprod wt _⟩

/-- **`⊗_𝒜 V_𝒜(λⱼ)` is the `𝒜`-span of the tensors of lattice vectors.** -/
def factorTensorEquiv (hR : R.IsXRegular) :
    FactorTensor wt ≃ₗ[LP] FirstWeight.integralTensor wt :=
  (LinearEquiv.ofInjective _ (latticeTensorMap_injective wt hR)).trans
    (LinearEquiv.ofEq _ _ (range_latticeTensorMap wt))

theorem factorTensorEquiv_apply (hR : R.IsXRegular) (t : FactorTensor wt) :
    (factorTensorEquiv wt hR t : FirstWeight.TensorSpace wt) = latticeTensorMap wt t := rfl

end Lattice

/-! ### The map `V_q(Λ) → ⊗ⱼ V_q(λⱼ)` -/

theorem prod_zpow_eq_zpow_sum {J : Type*} (s : Finset J) (f : J → ℤ) :
    ∏ j ∈ s, 𝕍 ^ f j = 𝕍 ^ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ RatFunc.X_ne_zero]

theorem tprod_ne_zero_of_ne_zero {J : Type*} [Fintype J] {M : J → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module 𝕂 (M j)] (x : ∀ j, M j)
    (hx : ∀ j, x j ≠ 0) : PiTensorProduct.tprod 𝕂 x ≠ 0 := by
  choose f hf using fun j => Module.Projective.exists_dual_eq_one 𝕂 (hx j)
  let Ψ := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra 𝕂 J 𝕂).compLinearMap f)
  intro h
  have he := congrArg Ψ h
  simp [Ψ, hf] at he

section Map

variable {I : Type*} [DecidableEq I] {C : Categorification.QuantumGroup.CartanDatum I}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (RD : Categorification.QuantumGroup.UDot.WeightDatum C X Y) {ℓ : ℕ}
  (wt : Fin ℓ → Dom (KLR.CycKLR.projectiveRootDatum RD))

local notation "Rg" => KLR.CycKLR.projectiveRootDatum RD
local notation "Rp" => KLR.CycKLR.projectiveRootDatum (RD.power ℓ)
local notation "Vf" => fun j : Fin ℓ => IrreducibleModule (KLR.CycKLR.projectiveRootDatum RD) 𝕍
  (Subtype.val (wt j))
local notation "TS" => FirstWeight.TensorSpace wt

/-- `⊗ⱼ V_q(λⱼ)` as a `U_q(g^{⊕ℓ})`-module. -/
abbrev powerTensorModule : Module (QuantumGroup Rp 𝕍) TS :=
  Module.compHom TS (powerTensorAction RD wt).toRingHom

attribute [local instance] powerTensorModule

theorem powerTensor_smul (u : QuantumGroup Rp 𝕍) (x : TS) :
    u • x = powerTensorAction RD wt u x := rfl

instance powerTensor_isScalarTower : IsScalarTower 𝕂 (QuantumGroup Rp 𝕍) TS where
  smul_assoc c u x := by
    rw [powerTensor_smul, powerTensor_smul, map_smul]
    rfl

theorem powerTensorAction_E (a : Fin ℓ × I) :
    powerTensorAction RD wt (E Rp 𝕍 a) = factorAction RD wt a.1 (E Rg 𝕍 a.2) :=
  lift_E _ a

theorem powerTensorAction_F (a : Fin ℓ × I) :
    powerTensorAction RD wt (F Rp 𝕍 a) = factorAction RD wt a.1 (F Rg 𝕍 a.2) :=
  lift_F _ a

theorem powerTensorAction_K (μ : Fin ℓ → Y) :
    powerTensorAction RD wt (K Rp 𝕍 μ) = powerTorus RD wt (.ofAdd μ) :=
  lift_K _ μ

/-- The divided powers `F_{(j,i)}^{(N)}` act by `Fᵢ^{(N)}` on the `j`-th factor. -/
theorem powerTensorAction_qDivPow_F (a : Fin ℓ × I) (N : ℕ) :
    powerTensorAction RD wt (qDivPow (𝕍 ^ (C.power ℓ).toLusztig.d a) N (F Rp 𝕍 a)) =
      factorAction RD wt a.1 (qDivPow (𝕍 ^ C.toLusztig.d a.2) N (F Rg 𝕍 a.2)) := by
  simp only [qDivPow, map_smul, map_pow, powerTensorAction_F, toLusztig_power_d]

/-- The divided powers `E_{(j,i)}^{(N)}` act by `Eᵢ^{(N)}` on the `j`-th factor. -/
theorem powerTensorAction_qDivPow_E (a : Fin ℓ × I) (N : ℕ) :
    powerTensorAction RD wt (qDivPow (𝕍 ^ (C.power ℓ).toLusztig.d a) N (E Rp 𝕍 a)) =
      factorAction RD wt a.1 (qDivPow (𝕍 ^ C.toLusztig.d a.2) N (E Rg 𝕍 a.2)) := by
  simp only [qDivPow, map_smul, map_pow, powerTensorAction_E, toLusztig_power_d]

/-- The tensor product `u₁ ⊗ ⋯ ⊗ u_ℓ` of the highest weight vectors. -/
def hwTensor : TS := tprod 𝕂 fun j => IrreducibleModule.hwv Rg 𝕍 (wt j).1

variable (Λ : Dom (KLR.CycKLR.projectiveRootDatum (RD.power ℓ)))
  (hΛ : ∀ μ : Fin ℓ → Y, Λ.1 μ = ∑ j, (wt j).1 (μ j))

include hΛ in
theorem hwTensor_mem_weightSpace : hwTensor RD wt ∈ weightSpace Rp 𝕍 TS Λ.1 := by
  refine mem_weightSpace.2 fun μ => ?_
  rw [powerTensor_smul, powerTensorAction_K, powerTorus_apply, hwTensor, map_tprod]
  have h : ∀ j, Algebra.lsmul 𝕂 𝕂 (Vf j) (K Rg 𝕍 (μ j)) (IrreducibleModule.hwv Rg 𝕍 (wt j).1) =
      𝕍 ^ (wt j).1 (μ j) • IrreducibleModule.hwv Rg 𝕍 (wt j).1 :=
    fun j => mem_weightSpace.1 IrreducibleModule.hwv_mem_weightSpace (μ j)
  simp only [h]
  rw [MultilinearMap.map_smul_univ, prod_zpow_eq_zpow_sum, hΛ]

theorem E_smul_hwTensor (a : Fin ℓ × I) : E Rp 𝕍 a • hwTensor RD wt = 0 := by
  rw [powerTensor_smul, powerTensorAction_E, hwTensor, factorAction_tprod,
    IrreducibleModule.E_smul_hwv]
  exact (PiTensorProduct.tprod 𝕂).map_update_zero _ _

include hΛ in
theorem F_pow_smul_hwTensor (hR : (KLR.CycKLR.projectiveRootDatum RD).IsXRegular) [Finite I]
    (a : Fin ℓ × I) :
    F Rp 𝕍 a ^ ((Λ.1 ((KLR.CycKLR.projectiveRootDatum (RD.power ℓ)).coroot a)).toNat + 1) •
      hwTensor RD wt = 0 := by
  have hc : Λ.1 ((KLR.CycKLR.projectiveRootDatum (RD.power ℓ)).coroot a) =
      (wt a.1).1 ((KLR.CycKLR.projectiveRootDatum RD).coroot a.2) := by
    rw [hΛ]
    change ∑ j, (wt j).1 ((Pi.single a.1 (RD.iY a.2) : Fin ℓ → Y) j) = _
    rw [Finset.sum_eq_single a.1 (fun x _ hx => by simp [hx]) (by simp)]
    simp only [Pi.single_eq_same]
    rfl
  rw [hc, powerTensor_smul, map_pow, powerTensorAction_F, ← map_pow, hwTensor,
    factorAction_tprod]
  rw [F_pow_smul_eq_zero_of_primitive hvn_ratFunc (isInt transcendental_ratFunc_X hR (wt a.1))
    IrreducibleModule.hwv_mem_weightSpace IrreducibleModule.E_smul_hwv a.2]
  exact (PiTensorProduct.tprod 𝕂).map_update_zero _ _

variable [Finite I] (hR : (KLR.CycKLR.projectiveRootDatum RD).IsXRegular)

/-- **The comparison map** `Φ : V_q(Λ) → V_q(λ₁) ⊗ ⋯ ⊗ V_q(λ_ℓ)` of `U_q(g^{⊕ℓ})`-modules,
`u_Λ ↦ u₁ ⊗ ⋯ ⊗ u_ℓ`, from the universal property of `V_q(Λ)`. -/
def powerTensorMap : IrreducibleModule Rp 𝕍 Λ.1 →ₗ[QuantumGroup Rp 𝕍] TS :=
  IrreducibleModule.liftOfFPow transcendental_ratFunc_X
    (isXRegular_projectiveRootDatum_power RD hR ℓ) hvn_ratFunc Λ.2 (hwTensor RD wt)
    (hwTensor_mem_weightSpace RD wt Λ hΛ) (E_smul_hwTensor RD wt)
    (F_pow_smul_hwTensor RD wt Λ hΛ hR)

theorem powerTensorMap_hwv :
    powerTensorMap RD wt Λ hΛ hR (IrreducibleModule.hwv Rp 𝕍 Λ.1) = hwTensor RD wt :=
  IrreducibleModule.liftOfFPow_hwv _ _ _ _ _ _ _ _

omit [Finite I] in
include hR in
theorem hwTensor_ne_zero : hwTensor RD wt ≠ 0 :=
  tprod_ne_zero_of_ne_zero _ fun j => hwv_ne_zero hR hvn_ratFunc (wt j).1

/-- `Φ` is injective, since `V_q(Λ)` is simple. -/
theorem powerTensorMap_injective : Function.Injective (powerTensorMap RD wt Λ hΛ hR) := by
  have := IrreducibleModule.isSimpleModule (isXRegular_projectiveRootDatum_power RD hR ℓ)
    hvn_ratFunc Λ.1
  refine (LinearMap.injective_or_eq_zero _).resolve_right fun h => hwTensor_ne_zero RD wt hR ?_
  rw [← powerTensorMap_hwv RD wt Λ hΛ hR, h, LinearMap.zero_apply]

/-- `Φ` as an `𝒜`-linear map. -/
def powerTensorMapLP : IrreducibleModule Rp 𝕍 Λ.1 →ₗ[LP] TS where
  toFun := powerTensorMap RD wt Λ hΛ hR
  map_add' := map_add _
  map_smul' c x := by
    rw [hw_laurent_smul_eq, RingHom.id_apply, FirstWeight.tensor_laurent_smul]
    exact (powerTensorMap RD wt Λ hΛ hR).map_smul_of_tower _ _

theorem powerTensorMapLP_apply (x : IrreducibleModule Rp 𝕍 Λ.1) :
    powerTensorMapLP RD wt Λ hΛ hR x = powerTensorMap RD wt Λ hΛ hR x := rfl

/-- An element of `U_q(g)` preserving `V_𝒜(λⱼ)` preserves the tensors of lattice vectors when
acting on the `j`-th factor. -/
theorem factorAction_mem_integralTensor (j : Fin ℓ) (u : QuantumGroup Rg 𝕍)
    (hu : ∀ m ∈ hwIntegral (wt j), u • m ∈ hwIntegral (wt j)) {x : TS}
    (hx : x ∈ FirstWeight.integralTensor wt) :
    factorAction RD wt j u x ∈ FirstWeight.integralTensor wt := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [factorAction_tprod]
    refine Submodule.subset_span ⟨_, fun k => ?_, rfl⟩
    by_cases hk : k = j
    · subst hk; simpa using hu _ (hz k)
    · simpa [Function.update_of_ne hk] using hz k
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [FirstWeight.tensor_laurent_smul, map_smul, ← FirstWeight.tensor_laurent_smul]
    exact Submodule.smul_mem _ c hx

theorem powerTensorMap_hwIntegral_le :
    hwIntegral Λ ≤ (FirstWeight.integralTensor wt).comap (powerTensorMapLP RD wt Λ hΛ hR) := by
  refine hwIntegral_le_of_stable Λ _ ?_ ?_
  · rw [Submodule.mem_comap, powerTensorMapLP_apply, powerTensorMap_hwv]
    exact Submodule.subset_span ⟨_, fun j => hwv_mem_hwIntegral (wt j), rfl⟩
  · intro a n x hx
    rw [Submodule.mem_comap, powerTensorMapLP_apply, map_smul, powerTensor_smul,
      powerTensorAction_qDivPow_F]
    exact factorAction_mem_integralTensor RD wt a.1 _
      (fun m hm => dF_smul_mem_hwIntegral (wt a.1) a.2 n hm) hx

theorem integralTensor_le_map_hwIntegral :
    FirstWeight.integralTensor wt ≤ (hwIntegral Λ).map (powerTensorMapLP RD wt Λ hΛ hR) := by
  set M := (hwIntegral Λ).map (powerTensorMapLP RD wt Λ hΛ hR)
  have hM : ∀ (j : Fin ℓ) (i : I) (n : ℕ) (y : TS), y ∈ M →
      factorAction RD wt j (qDivPow (𝕍 ^ C.toLusztig.d i) n (F Rg 𝕍 i)) y ∈ M := by
    rintro j i n _ ⟨x, hx, rfl⟩
    refine ⟨_, dF_smul_mem_hwIntegral Λ (j, i) n hx, ?_⟩
    rw [powerTensorMapLP_apply, map_smul, powerTensor_smul, powerTensorAction_qDivPow_F]
    rfl
  have key : ∀ s : Finset (Fin ℓ), ∀ z : ∀ j, Vf j, (∀ j, z j ∈ hwIntegral (wt j)) →
      (∀ j ∉ s, z j = IrreducibleModule.hwv Rg 𝕍 (wt j).1) → tprod 𝕂 z ∈ M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z _ hz
      have : z = fun j => IrreducibleModule.hwv Rg 𝕍 (wt j).1 :=
        funext fun j => hz j (Finset.notMem_empty j)
      subst this
      exact ⟨_, hwv_mem_hwIntegral Λ, powerTensorMap_hwv RD wt Λ hΛ hR⟩
    | insert a s ha ih =>
      intro z hz hzs
      let N : Submodule LP (Vf a) :=
        { carrier := {y | tprod 𝕂 (Function.update z a y) ∈ M}
          add_mem' := fun {x y} hx hy => by
            change PiTensorProduct.tprod 𝕂 _ ∈ M at hx hy ⊢
            rw [MultilinearMap.map_update_add]
            exact add_mem hx hy
          zero_mem' := by
            change PiTensorProduct.tprod 𝕂 _ ∈ M
            rw [MultilinearMap.map_update_zero]
            exact zero_mem _
          smul_mem' := fun c y hy => by
            change PiTensorProduct.tprod 𝕂 _ ∈ M at hy ⊢
            rw [hw_laurent_smul_eq, MultilinearMap.map_update_smul,
              ← FirstWeight.tensor_laurent_smul]
            exact M.smul_mem c hy }
      have hN : hwIntegral (wt a) ≤ N := by
        refine hwIntegral_le_of_stable (wt a) N ?_ ?_
        · refine ih _ (fun j => ?_) (fun j hj => ?_)
          · by_cases hja : j = a
            · subst hja; simpa using hwv_mem_hwIntegral (wt j)
            · simpa [Function.update_of_ne hja] using hz j
          · by_cases hja : j = a
            · subst hja; simp
            · rw [Function.update_of_ne hja]
              exact hzs j (by simp [hja, hj])
        · intro i n y hy
          have := hM a i n _ hy
          rw [factorAction_tprod, Function.update_idem, Function.update_self] at this
          exact this
      have := hN (hz a)
      change PiTensorProduct.tprod 𝕂 (Function.update z a (z a)) ∈ M at this
      rwa [Function.update_eq_self] at this
  refine Submodule.span_le.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact key Finset.univ z hz (fun j hj => absurd (Finset.mem_univ j) hj)

/-- **`V_𝒜(Λ) ≅` the `𝒜`-span of the tensors of lattice vectors**, through `Φ`. -/
def powerLatticeEquiv : hwIntegral Λ ≃ₗ[LP] FirstWeight.integralTensor wt :=
  LinearEquiv.ofBijective
    ((powerTensorMapLP RD wt Λ hΛ hR).restrict fun x hx =>
      powerTensorMap_hwIntegral_le RD wt Λ hΛ hR hx)
    ⟨fun x y h => Subtype.ext (powerTensorMap_injective RD wt Λ hΛ hR
        (congrArg Subtype.val h :)),
      fun y => by
        obtain ⟨x, hx, hxy⟩ := integralTensor_le_map_hwIntegral RD wt Λ hΛ hR y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

theorem powerLatticeEquiv_apply (x : hwIntegral Λ) :
    (powerLatticeEquiv RD wt Λ hΛ hR x : TS) = powerTensorMap RD wt Λ hΛ hR x := rfl

/-- **The integral comparison** `V_𝒜(Λ) ≅ V_𝒜(λ₁) ⊗_𝒜 ⋯ ⊗_𝒜 V_𝒜(λ_ℓ)` for `g^{⊕ℓ}`. -/
def powerIntegralEquiv : hwIntegral Λ ≃ₗ[LP] FactorTensor wt :=
  (powerLatticeEquiv RD wt Λ hΛ hR).trans (factorTensorEquiv wt hR).symm

theorem latticeTensorMap_powerIntegralEquiv (x : hwIntegral Λ) :
    latticeTensorMap wt (powerIntegralEquiv RD wt Λ hΛ hR x) =
      powerTensorMap RD wt Λ hΛ hR x := by
  rw [← factorTensorEquiv_apply wt hR, powerIntegralEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, powerLatticeEquiv_apply]

theorem latticeTensorMap_atFactor (j : Fin ℓ) (u : QuantumGroup Rg 𝕍)
    (hu : ∀ m ∈ hwIntegral (wt j), u • m ∈ hwIntegral (wt j)) (t : FactorTensor wt) :
    latticeTensorMap wt (atFactor wt j (latticeAction (wt j) u hu) t) =
      factorAction RD wt j u (latticeTensorMap wt t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c z =>
    simp only [map_smul]
    rw [atFactor_tprod, latticeTensorMap_tprod, latticeTensorMap_tprod,
      FirstWeight.tensor_laurent_smul, FirstWeight.tensor_laurent_smul, map_smul,
      factorAction_tprod]
    congr 2
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem powerIntegralEquiv_hwv :
    powerIntegralEquiv RD wt Λ hΛ hR ⟨IrreducibleModule.hwv Rp 𝕍 Λ.1, hwv_mem_hwIntegral Λ⟩ =
      tprod LP fun j => ⟨IrreducibleModule.hwv Rg 𝕍 (wt j).1, hwv_mem_hwIntegral (wt j)⟩ := by
  apply latticeTensorMap_injective wt hR
  rw [latticeTensorMap_powerIntegralEquiv, latticeTensorMap_tprod]
  exact powerTensorMap_hwv RD wt Λ hΛ hR

/-- `F_{(j,i)}^{(N)}` on `V_𝒜(Λ)` is `Fᵢ^{(N)}` on the `j`-th factor. -/
theorem powerIntegralEquiv_divF (a : Fin ℓ × I) (N : ℕ) (x : hwIntegral Λ) :
    powerIntegralEquiv RD wt Λ hΛ hR (latticeDivF Λ a N x) =
      atFactor wt a.1 (latticeDivF (wt a.1) a.2 N) (powerIntegralEquiv RD wt Λ hΛ hR x) := by
  apply latticeTensorMap_injective wt hR
  rw [latticeTensorMap_powerIntegralEquiv, latticeDivF, latticeDivF, latticeTensorMap_atFactor,
    latticeTensorMap_powerIntegralEquiv, latticeAction_apply, map_smul, powerTensor_smul,
    powerTensorAction_qDivPow_F]

/-- `E_{(j,i)}^{(N)}` on `V_𝒜(Λ)` is `Eᵢ^{(N)}` on the `j`-th factor. -/
theorem powerIntegralEquiv_divE (hRp : (KLR.CycKLR.projectiveRootDatum (RD.power ℓ)).IsXRegular)
    (a : Fin ℓ × I) (N : ℕ) (x : hwIntegral Λ) :
    powerIntegralEquiv RD wt Λ hΛ hR (latticeDivE Λ hRp a N x) =
      atFactor wt a.1 (latticeDivE (wt a.1) hR a.2 N) (powerIntegralEquiv RD wt Λ hΛ hR x) := by
  apply latticeTensorMap_injective wt hR
  rw [latticeTensorMap_powerIntegralEquiv, latticeDivE, latticeDivE, latticeTensorMap_atFactor,
    latticeTensorMap_powerIntegralEquiv, latticeAction_apply, map_smul, powerTensor_smul,
    powerTensorAction_qDivPow_E]

end Map

/-! ### Specialization at `q = 1` -/

section Classical

attribute [local instance] evalOneAlgebra

variable {I : Type*} [Finite I] [DecidableEq I] {C : Categorification.QuantumGroup.CartanDatum I}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (RD : Categorification.QuantumGroup.UDot.WeightDatum C X Y) {ℓ : ℕ}
  (wt : Fin ℓ → Dom (KLR.CycKLR.projectiveRootDatum RD))
  (Λ : Dom (KLR.CycKLR.projectiveRootDatum (RD.power ℓ)))
  (hΛ : ∀ μ : Fin ℓ → Y, Λ.1 μ = ∑ j, (wt j).1 (μ j))
  (hR : (KLR.CycKLR.projectiveRootDatum RD).IsXRegular)

/-- **The classical comparison for `g^{⊕ℓ}`** (Losev–Webster, arXiv:1303.1336v3, §3.2, (TPC2);
Webster, arXiv:1309.3796v3, Corollary 5.27): `V₁(Λ) ≅ V₁(λ₁) ⊗ ⋯ ⊗ V₁(λ_ℓ)` at `q = 1`, for
`Λ = (λ₁, …, λ_ℓ)`, the base change of `powerIntegralEquiv`. -/
def powerClassicalEquiv : hwClassical Λ ≃ₗ[ℚ] classicalTensor wt :=
  LinearEquiv.baseChange LP ℚ _ _ (powerIntegralEquiv RD wt Λ hΛ hR)

theorem powerClassicalEquiv_tmul (a : ℚ) (x : hwIntegral Λ) :
    powerClassicalEquiv RD wt Λ hΛ hR (a ⊗ₜ x) = a ⊗ₜ powerIntegralEquiv RD wt Λ hΛ hR x :=
  LinearEquiv.baseChange_tmul _ _ _ _ _ _

/-- The highest weight vector goes to the tensor product of the highest weight vectors. -/
theorem powerClassicalEquiv_hwv :
    powerClassicalEquiv RD wt Λ hΛ hR (hwClassicalHwv Λ) =
      specialize wt (tprod LP fun j =>
        ⟨IrreducibleModule.hwv (KLR.CycKLR.projectiveRootDatum RD) 𝕍 (wt j).1,
          hwv_mem_hwIntegral (wt j)⟩) := by
  rw [hwClassicalHwv, powerClassicalEquiv_tmul, powerIntegralEquiv_hwv]
  rfl

/-- `F_{(j,i)}^{(N)}` on `V₁(Λ)` corresponds to `Fᵢ^{(N)}` on the `j`-th factor. -/
theorem powerClassicalEquiv_divF (a : Fin ℓ × I) (N : ℕ) (x : hwClassical Λ) :
    powerClassicalEquiv RD wt Λ hΛ hR (hwClassicalF Λ a N x) =
      factorDivF wt a.1 a.2 N (powerClassicalEquiv RD wt Λ hΛ hR x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [hwClassicalF, LinearMap.baseChange_tmul, powerClassicalEquiv_tmul,
      powerClassicalEquiv_tmul, powerIntegralEquiv_divF]
    exact (LinearMap.baseChange_tmul _ _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `E_{(j,i)}^{(N)}` on `V₁(Λ)` corresponds to `Eᵢ^{(N)}` on the `j`-th factor. -/
theorem powerClassicalEquiv_divE (hRp : (KLR.CycKLR.projectiveRootDatum (RD.power ℓ)).IsXRegular)
    (a : Fin ℓ × I) (N : ℕ) (x : hwClassical Λ) :
    powerClassicalEquiv RD wt Λ hΛ hR (hwClassicalE hRp Λ a N x) =
      factorDivE wt hR a.1 a.2 N (powerClassicalEquiv RD wt Λ hΛ hR x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [hwClassicalE, LinearMap.baseChange_tmul, powerClassicalEquiv_tmul,
      powerClassicalEquiv_tmul, powerIntegralEquiv_divE]
    exact (LinearMap.baseChange_tmul _ _ _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `F_{(j,i)} = F_{(j,i)}^{(1)}` corresponds to `factorF j i`. -/
theorem powerClassicalEquiv_F (a : Fin ℓ × I) (x : hwClassical Λ) :
    powerClassicalEquiv RD wt Λ hΛ hR (hwClassicalF Λ a 1 x) =
      factorF wt a.1 a.2 (powerClassicalEquiv RD wt Λ hΛ hR x) :=
  powerClassicalEquiv_divF RD wt Λ hΛ hR a 1 x

/-- `E_{(j,i)} = E_{(j,i)}^{(1)}` corresponds to `factorE j i`. -/
theorem powerClassicalEquiv_E (hRp : (KLR.CycKLR.projectiveRootDatum (RD.power ℓ)).IsXRegular)
    (a : Fin ℓ × I) (x : hwClassical Λ) :
    powerClassicalEquiv RD wt Λ hΛ hR (hwClassicalE hRp Λ a 1 x) =
      factorE wt hR a.1 a.2 (powerClassicalEquiv RD wt Λ hΛ hR x) :=
  powerClassicalEquiv_divE RD wt Λ hΛ hR hRp a 1 x

end Classical

/-! ### The cyclotomic highest weights -/

section Dominant

variable {I : Type*} [Finite I] [DecidableEq I] {C : Categorification.QuantumGroup.CartanDatum I}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (RD : Categorification.QuantumGroup.UDot.WeightDatum C X Y) {ℓ : ℕ}
  (Λ₀ : Fin ℓ × I → ℕ) (Λw : Fin ℓ → X)
  (hΛ₀ : ∀ a, (Λ₀ a : ℤ) = (RD.power ℓ).pair ((RD.power ℓ).iY a) Λw)

omit [Finite I] [DecidableEq I] in
theorem power_pair_iY (a : Fin ℓ × I) :
    (RD.power ℓ).pair ((RD.power ℓ).iY a) Λw = RD.pair (RD.iY a.2) (Λw a.1) := by
  change ∑ x, RD.pair ((Pi.single a.1 (RD.iY a.2) : Fin ℓ → Y) x) (Λw x) = _
  rw [Finset.sum_eq_single a.1 (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- The highest weight `λⱼ = Λw j` of the `j`-th factor, as a cyclotomic dominant weight. -/
def powerFactorWeight (j : Fin ℓ) : Dom (KLR.CycKLR.projectiveRootDatum RD) :=
  KLR.CycKLR.dominantWeight (fun i => Λ₀ (j, i)) RD (Λw j)
    (fun i => (hΛ₀ (j, i)).trans (power_pair_iY RD Λw (j, i)))

/-- **TPC2 at `q = 1` for the power datum**: the irreducible module `V₁(Λ)` of `g^{⊕ℓ}` of the
cyclotomic highest weight `Λ = (Λw 0, …, Λw (ℓ-1))` is `V₁(Λw 0) ⊗ ⋯ ⊗ V₁(Λw (ℓ-1))`
(Losev–Webster, arXiv:1303.1336v3, §3.2, (TPC2); Webster, arXiv:1309.3796v3, Corollary 5.27).
It sends the highest weight vector to the tensor of highest weight vectors
(`powerClassicalEquiv_hwv`) and intertwines `F_{(j,i)}^{(N)}`, `E_{(j,i)}^{(N)}` with the
factor-`j` operators (`powerClassicalEquiv_divF`, `powerClassicalEquiv_divE`). -/
def powerDominantClassicalEquiv (hR : (KLR.CycKLR.projectiveRootDatum RD).IsXRegular) :
    hwClassical (KLR.CycKLR.dominantWeight Λ₀ (RD.power ℓ) Λw hΛ₀) ≃ₗ[ℚ]
      classicalTensor (powerFactorWeight RD Λ₀ Λw hΛ₀) :=
  powerClassicalEquiv RD _ _ (fun _ => rfl) hR

end Dominant

end Categorification.Stendhal.ClassicalTensor
