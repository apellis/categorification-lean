/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CyclotomicK0Injective

/-!
# The Grothendieck group of the cyclotomic categorification at `q = 1`

For the cyclotomic KLR algebras `R^Λ` of a dominant weight `Λ` with linearly independent simple
roots, the comparison map `cycToActionQ : ℚ ⊗_{q = 1} K₀(R^Λ) → ℚ ⊗ ⨁_μ G₀(A_μ)` is an
isomorphism (`cycToActionQEquiv`). Together with Kang–Kashiwara at `q = 1`
(`projectiveClassicalEquiv`), this identifies the rational Grothendieck group of the cyclotomic
categorical action with `V₁(Λ)` (Losev–Webster, arXiv:1303.1336v3, §3.2, (TPC2); Webster,
arXiv:1309.3796v3, Corollary 5.27).

## Proof

Injectivity is `cycToActionQ_injective`. On the block `ν`, the map is the specialization at
`q = 1` of the Cartan map `K₀(R^Λ(ν)) → G₀(R^Λ(ν))` (`cycCartanMapQ`), which is therefore
injective; since `G₀(R^Λ(ν))` embeds in the dual of the ungraded projective Grothendieck group
by the Cartan pairing (`cartanPairing_flip_injective`), its rank is at most the number of
indecomposable graded projectives up to shift, the rank of `K₀(R^Λ(ν))`. So the Cartan map is
bijective at `q = 1` on each block, and a weight without block has zero Grothendieck group.

## Main definitions and results

* `baseChangeShiftInvariant`: the base change at `q = 1` of a shift-invariant additive map.
* `cycCartanMapQ`, `cycCartanMapQ_injective`, `cycCartanMapQ_surjective`.
* `cycToActionQ_surjective`, `cycToActionQEquiv`.
-/

noncomputable section

universe u₁

namespace Categorification.TensorProductCategorification

open CategoryTheory CategoryTheory.Limits Categorification.Graded KLR KLR.CycKLR
  KLR.CyclotomicAction KLR.KLRAlgebra QuantumGroup QuantumGroup.UDot
open scoped Classical TensorProduct

local notation "LP" => LaurentPolynomial ℤ

attribute [local instance] Stendhal.ClassicalTensor.evalOneAlgebra

section ShiftInvariant

variable {M N : Type*} [AddCommGroup M] [Module LP M] [AddCommGroup N] (φ : M →+ N)
  (hφ : ∀ (n : ℤ) (x : M), φ ((LaurentPolynomial.T n : LP) • x) = φ x)

/-- **The base change at `q = 1` of a shift-invariant additive map**: `a ⊗ x ↦ a ⊗ φ x`. -/
def baseChangeShiftInvariant : ℚ ⊗[LP] M →ₗ[ℚ] ℚ ⊗[ℤ] N :=
  LinearMap.liftBaseChange ℚ
    { toFun := fun x => (1 : ℚ) ⊗ₜ φ x
      map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun p x => by
        rw [map_smul_of_T_invariant φ hφ, RingHom.id_apply, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        congr 1
        change _ = algebraMap LP ℚ p * 1
        rw [mul_one, zsmul_eq_mul, mul_one]
        exact (classicalEvalOne_eq_cast p).symm }

theorem baseChangeShiftInvariant_tmul (a : ℚ) (x : M) :
    baseChangeShiftInvariant φ hφ (a ⊗ₜ x) = a ⊗ₜ φ x := by
  rw [baseChangeShiftInvariant, LinearMap.liftBaseChange_tmul]
  change a • ((1 : ℚ) ⊗ₜ[ℤ] _) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end ShiftInvariant

section Pairing

variable (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsNoetherianRing A] [IsArtinianRing A]

/-- The Cartan pairing as a `ℤ`-linear map `G₀(A) → Hom(ProjK0 k A, ℤ)`. -/
def cartanPairingDual : AbelianK0 (FGModuleCat A) →ₗ[ℤ] _root_.Module.Dual ℤ (ProjK0 k A) where
  toFun x := ((cartanPairing k A).flip x).toIntLinearMap
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem cartanPairingDual_injective : Function.Injective (cartanPairingDual k A) :=
  (injective_iff_map_eq_zero _).2 fun x hx => cartanPairing_flip_injective (k := k) x fun P => by
    have := LinearMap.congr_fun hx (ProjK0.of P)
    simpa [cartanPairingDual] using this

end Pairing

section Cyclotomic

variable {J k : Type} [DecidableEq J] [Finite J] [Field k] {Q : J → J → MvPolynomial (Fin 2) k}
  {C : CartanDatum J} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : WeightDatum C X Y) (Λ : X) [Fact (LinearIndependent ℤ RD.iX)] (Λ₀ : J → ℕ)
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hΛ : ∀ i, (((Polynomial.X : Polynomial k) ^ Λ₀ i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  [∀ ν : Multiset J, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)]
  (G : GradingDatum Q)

local notation "aΛ" => (fun j => (Polynomial.X : Polynomial k) ^ Λ₀ j)
local notation "Act" => cyclotomicFiniteAction RD Λ hQ hlead
  (fun _ => Polynomial.monic_X_pow _) hΛ hdeg

/-- The cyclotomic Cartan map at `q = 1`, `ℚ ⊗_{q = 1} K₀(R^Λ(ν)) → ℚ ⊗ G₀(R^Λ(ν))`. -/
def cycCartanMapQ (ν : Multiset J) :
    ℚ ⊗[LP] K0 (grade G Λ₀ ν) →ₗ[ℚ] ℚ ⊗[ℤ] AbelianK0 (FGModuleCat (CycKLR k Q aΛ ν)) :=
  baseChangeShiftInvariant (cycCartanMap G Λ₀ ν) (cycCartanMap_T_smul G Λ₀ ν)

omit [Finite J] in
/-- On the block `ν`, `cycToActionQ` is the Cartan map followed by the inclusion of the block. -/
theorem cycToActionQ_lof (ν : Multiset J) (y : ℚ ⊗[LP] K0 (grade G Λ₀ ν)) :
    cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G ((DirectSum.lof LP _ _ ν).baseChange ℚ y) =
      (blockClass RD Λ Λ₀ hQ hlead hΛ hdeg (blockWeight RD Λ ν) ⟨ν, rfl⟩).toIntLinearMap.baseChange
        ℚ (cycCartanMapQ Λ₀ G ν y) := by
  induction y with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, cycToActionQ_tmul, cycCartanMapQ,
      baseChangeShiftInvariant_tmul, LinearMap.baseChange_tmul, cycToAction_lof]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable (hP : IsRouquierQ C Q) (hΛ' : ∀ i, (Λ₀ i : ℤ) = RD.pair (RD.iY i) Λ)
  (hR : (projectiveRootDatum RD).IsXRegular)

local notation "G" => hP.gradingDatum

include RD Λ hQ hlead hΛ hdeg hΛ' hR in
/-- **The Cartan map is injective at `q = 1`** on each block. -/
theorem cycCartanMapQ_injective (ν : Multiset J) : Function.Injective (cycCartanMapQ Λ₀ G ν) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h0 : (DirectSum.lof LP _ (fun ν => K0 (grade G Λ₀ ν)) ν).baseChange ℚ y = 0 :=
    (injective_iff_map_eq_zero _).1 (cycToActionQ_injective RD Λ Λ₀ hQ hlead hΛ hdeg hP hΛ' hR) _
      (by rw [cycToActionQ_lof, hy, map_zero])
  have hid : (DirectSum.component LP _ (fun ν => K0 (grade G Λ₀ ν)) ν).baseChange ℚ
      ((DirectSum.lof LP _ (fun ν => K0 (grade G Λ₀ ν)) ν).baseChange ℚ y) = y := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show DirectSum.component LP _ (fun ν => K0 (grade G Λ₀ ν)) ν ∘ₗ
        DirectSum.lof LP _ (fun ν => K0 (grade G Λ₀ ν)) ν = LinearMap.id from
        LinearMap.ext fun b => by simp, LinearMap.baseChange_id, LinearMap.id_apply]
  rw [← hid, h0, map_zero]

include RD Λ hQ hlead hΛ hdeg hΛ' hR in
/-- **The Cartan map is surjective at `q = 1`** on each block: it is injective, and
`G₀(R^Λ(ν))` has rank at most that of `K₀(R^Λ(ν))` (`cartanPairingDual_injective`). -/
theorem cycCartanMapQ_surjective (ν : Multiset J) :
    Function.Surjective (cycCartanMapQ Λ₀ G ν) := by
  let := HasGdim.of_finiteDimensional (grade G Λ₀ ν)
  have := Stendhal.finite_indec (grade G Λ₀ ν)
  have := Fintype.ofFinite (GProj.IndecClass (grade G Λ₀ ν))
  have := _root_.Module.finite_simpleClass (CycKLR k Q aΛ ν)
  have := Fintype.ofFinite (_root_.Module.SimpleClass.{0, 0} (CycKLR k Q aΛ ν))
  let b₁ := (K0.indecBasis (grade G Λ₀ ν)).baseChange ℚ
  let b₂ := (fgK0Basis (CycKLR k Q aΛ ν)).baseChange ℚ
  have := _root_.Module.Finite.of_basis b₁
  have := _root_.Module.Finite.of_basis b₂
  have hinj := cycCartanMapQ_injective RD Λ Λ₀ hQ hlead hΛ hdeg hP hΛ' hR ν
  have h₁ := LinearMap.finrank_le_finrank_of_injective hinj
  have hd := _root_.Module.Finite.of_basis (projK0Basis k (grade G Λ₀ ν)).dualBasis
  have h₂ := LinearMap.finrank_le_finrank_of_injective
    (cartanPairingDual_injective k (CycKLR k Q aΛ ν))
  rw [_root_.Module.finrank_eq_card_basis (fgK0Basis (CycKLR k Q aΛ ν)),
    _root_.Module.finrank_eq_card_basis (projK0Basis k (grade G Λ₀ ν)).dualBasis] at h₂
  rw [_root_.Module.finrank_eq_card_basis b₁, _root_.Module.finrank_eq_card_basis b₂] at h₁
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by
      rw [_root_.Module.finrank_eq_card_basis b₁, _root_.Module.finrank_eq_card_basis b₂]
      omega)).1 hinj

include hΛ' hR in
/-- **`cycToActionQ` is surjective**: every weight space with a block is reached through the
Cartan map of that block (`cycCartanMapQ_surjective`), and a weight space without block has zero
Grothendieck group (`eq_zero_of_isEmpty`). -/
theorem cycToActionQ_surjective :
    Function.Surjective (cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro w -
  have h1 : ∀ z : actionK0 (Act), (1 : ℚ) ⊗ₜ z ∈
      LinearMap.range (cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add z z' hz hz' => rw [TensorProduct.tmul_add]; exact add_mem hz hz'
    | of μ m =>
      by_cases hμ : Nonempty (WeightBlocks RD Λ μ)
      · obtain ⟨δ⟩ := hμ
        obtain ⟨ν, rfl⟩ := δ
        let _ := ((Act).isAbelian (blockWeight RD Λ ν)).abelian
        obtain ⟨y, hy⟩ := cycCartanMapQ_surjective RD Λ Λ₀ hQ hlead hΛ hdeg hP hΛ' hR ν
          ((1 : ℚ) ⊗ₜ AbelianK0.mapEquivOfEquivalence
            (blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg _ ⟨ν, rfl⟩) m)
        refine ⟨(DirectSum.lof LP _ _ ν).baseChange ℚ y, ?_⟩
        rw [cycToActionQ_lof, hy, LinearMap.baseChange_tmul]
        congr 1
        simp [blockClass]
      · rw [eq_zero_of_isEmpty RD Λ Λ₀ hQ hlead hΛ hdeg (not_nonempty_iff.1 hμ) m, map_zero,
          TensorProduct.tmul_zero]
        exact zero_mem _
  induction w with
  | tmul a z =>
    rw [show a ⊗ₜ[ℤ] z = a • ((1 : ℚ) ⊗ₜ z) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ a (h1 z)
  | add x y hx hy => exact add_mem hx hy

/-- **The Grothendieck group of the cyclotomic categorification at `q = 1`** (Losev–Webster,
arXiv:1303.1336v3, §3.2, (TPC2); Webster, arXiv:1309.3796v3, Corollary 5.27):
`ℚ ⊗_{q = 1} K₀(R^Λ) ≅ ℚ ⊗ ⨁_μ G₀(A_μ)`, `[P] ↦ [P]`. -/
def cycToActionQEquiv : ℚ ⊗[LP] projectiveK0 G Λ₀ ≃ₗ[ℚ] ℚ ⊗[ℤ] actionK0 (Act) :=
  LinearEquiv.ofBijective (cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G)
    ⟨cycToActionQ_injective RD Λ Λ₀ hQ hlead hΛ hdeg hP hΛ' hR,
      cycToActionQ_surjective RD Λ Λ₀ hQ hlead hΛ hdeg hP hΛ' hR⟩

theorem cycToActionQEquiv_apply (y : ℚ ⊗[LP] projectiveK0 G Λ₀) :
    cycToActionQEquiv RD Λ Λ₀ hQ hlead hΛ hdeg hP hΛ' hR y =
      cycToActionQ RD Λ Λ₀ hQ hlead hΛ hdeg G y := rfl

end Cyclotomic

end Categorification.TensorProductCategorification
