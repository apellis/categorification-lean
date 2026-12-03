/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackLeftOrderedQuotient
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyWindowCompression
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyWindowWords

/-!
# The coefficient quotient of an ordered Mackey window

For Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, a nested window with an
all-black first inducing factor is induced from a coefficient quotient. The
kernel on the coefficient is read off on the identity shuffle, and its
induced kernel agrees with that of the map into partial standardization.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

section Images

variable {k X Y Z : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  (p : X →ₗ[k] Y) (f : X →ₗ[k] Z)
  (hp : Function.Surjective p) (hk : LinearMap.ker p = LinearMap.ker f)

private def rangeEquivOfSurjective : Y ≃ₗ[k] LinearMap.range f :=
  (p.quotKerEquivOfSurjective hp).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans f.quotKerEquivRange)

private theorem rangeEquivOfSurjective_apply (x : X) :
    rangeEquivOfSurjective p f hp hk (p x) = f.rangeRestrict x := by
  have h := LinearMap.quotKerEquivOfSurjective_apply_mk p hp x
  rw [← h]
  simp only [rangeEquivOfSurjective, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Submodule.quotEquivOfEq_mk]
  rfl

end Images

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I k : Type} [DecidableEq I] [Field k] {a b : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + b) → I →₀ ℕ) (θ β : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd b)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight b β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "N₀" => CutInput Q Λ θ β N

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν')

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)

variable (hQ : KLRSymm Q)

variable {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W) (c : ℕ)

variable (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
  (s : Seq (r.val.α + r.val.β)) (u : Shuffle (Seq.card_add' r.val.α r.val.β))

set_option hygiene false in
local notation "C" => ↥(MackeyWindowFixedCoef (Q := S) r.val F s u)
set_option hygiene false in
local notation "J" => Ind S r.val.γ r.val.δ C

set_option hygiene false in
local notation "Tw" => cutInputOrderedWindowLoadings θ β q t h h₁ r s

set_option hygiene false in
local notation "D" => TensorKLR S r.val.γ r.val.δ
set_option hygiene false in
local notation "A" => KLRAlgebra k S (r.val.γ + r.val.δ)
set_option hygiene false in
local notation "U" => indShuffleUnit (Q := S) (ν := r.val.γ) (ν' := r.val.δ) C
set_option hygiene false in
local notation "P" => DistribSMul.toLinearMap k J (eSum S Tw)

/-- The kernel of the window projector pulled back to the coefficient along the
identity shuffle. Juxtaposition makes this a submodule for the inducing algebra. -/
def cutInputOrderedWindowCoefKernel : Submodule D C where
  carrier := {n | P (U n) = 0}
  zero_mem' := by
    change P (indShuffleUnitLinear (Q := S) (ν := r.val.γ) (ν' := r.val.δ) C 0) = 0
    rw [map_zero, map_zero]
  add_mem' := by
    let f := (P).comp (indShuffleUnitLinear (Q := S) (ν := r.val.γ) (ν' := r.val.δ) C)
    intro x y hx hy
    change f x = 0 at hx
    change f y = 0 at hy
    change f (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  smul_mem' := by
    intro d x hx
    change eSum S Tw • U x = 0 at hx
    change eSum S Tw • U (d • x) = 0
    rw [← concat_smul_indShuffleUnit]
    exact cutInputOrderedWindow_ker_smul Q Λ θ β N q t h hQ h₁ c r s u _ _ hx

set_option hygiene false in
local notation "K" => cutInputOrderedWindowCoefKernel Q Λ θ β N q t h hQ h₁ c r s u

set_option hygiene false in
local notation "hsym" => cutStendhalQ_symm Q Λ hQ

open Classical in
/-- For a compatible exterior pair, the coefficient kernel is the kernel of the
red-ordered projector in the right inducing factor. -/
theorem mem_cutInputOrderedWindowCoefKernel_iff (hw : (Tw).Nonempty)
    (hγ : ∀ x ∈ r.val.γ, x.isLeft) (n : C) :
    n ∈ K ↔ ((1 : KLRAlgebra k S r.val.γ) ⊗ₜ
      eSum S (Finset.univ.filter (IsRedOrdered (μ := r.val.δ))) : D) • n = 0 := by
  change eSum S Tw • U n = 0 ↔ _
  rw [cutInputOrderedWindowLoadings_eq_redOrdered θ β q t h h₁ r s hw,
    redOrdered_smul_indShuffleUnit (ν := r.val.γ) (ν' := r.val.δ) hsym C hγ]
  have hz : U 0 = 0 := map_zero (indShuffleUnitLinear (Q := S) (ν := r.val.γ) (ν' := r.val.δ) C)
  rw [← hz]
  constructor
  · intro he
    exact indShuffleUnit_injective (ν := r.val.γ) (ν' := r.val.δ) hsym C he
  · exact congrArg U

/-- The coefficient quotient is killed by out-of-order idempotents of the right factor. -/
theorem cutInputOrderedWindowCoef_e_smul (hw : (Tw).Nonempty)
    (hγ : ∀ x ∈ r.val.γ, x.isLeft) (i : Seq r.val.γ) (w : Seq r.val.δ)
    (hw' : ¬ IsRedOrdered w) (n : C ⧸ K) :
    (e i ⊗ₜ e w : D) • n = 0 := by
  classical
  obtain ⟨x, rfl⟩ := (K).mkQ_surjective n
  change (K).mkQ ((e i ⊗ₜ e w : D) • x) = 0
  apply (Submodule.Quotient.mk_eq_zero K).2
  apply (mem_cutInputOrderedWindowCoefKernel_iff Q Λ θ β N q t h hQ h₁ c r s u hw hγ _).2
  rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, eSum_mul_e]
  have hn : w ∉ Finset.univ.filter IsRedOrdered := by simp [hw']
  rw [ite_eq_right hn, TensorProduct.tmul_zero, zero_smul]

set_option hygiene false in
local notation "Jbar" => Ind S r.val.γ r.val.δ (C ⧸ K)

/-- The window induction map obtained by quotienting the coefficient. -/
def cutInputOrderedWindowCoefMap : J →ₗ[A] Jbar :=
  BalancedTensor.mapRight (k := k) (B := A) (M := IndBimod S r.val.γ r.val.δ) (K).mkQ

set_option hygiene false in
local notation "π" => cutInputOrderedWindowCoefMap Q Λ θ β N q t h hQ h₁ c r s u

private theorem cutInputOrderedWindowCoefMap_surjective : Function.Surjective π :=
  BalancedTensor.mapRight_surjective (k := k) (B := A) (M := IndBimod S r.val.γ r.val.δ) (K).mkQ_surjective

set_option hygiene false in
local notation "hπ" => cutInputOrderedWindowCoefMap_surjective Q Λ θ β N q t h hQ h₁ c r s u
set_option hygiene false in
local notation "f" =>
  (cutInputOrderedNestedMap Q Λ θ β N q t h p.card c).comp
    (cutInputWindowLayerMap Q Λ θ β N q t h₁ r s u)

/-- Induction of the coefficient quotient has exactly the kernel of the
window's map into the nested Mackey layer of partial standardization. -/
theorem cutInputOrderedWindowCoefMap_eq_zero_iff (hw : (Tw).Nonempty)
    (hγ : ∀ x ∈ r.val.γ, x.isLeft) (v : J) : π v = 0 ↔ f v = 0 := by
  have hk := indMapRight_mkQ_eq_zero_iff_redOrdered (ν := r.val.γ) (ν' := r.val.δ) hsym C hγ K
    (mem_cutInputOrderedWindowCoefKernel_iff Q Λ θ β N q t h hQ h₁ c r s u hw hγ) v
  rw [← cutInputOrderedWindowLoadings_eq_redOrdered θ β q t h h₁ r s hw] at hk
  exact hk.trans ((cutInputOrderedWindow_eq_zero_iff Q Λ θ β N q t h h₁ r s u hQ v).symm)

set_option hygiene false in
local notation "πk" => (π).restrictScalars k

private theorem ker_cutInputOrderedWindowCoefMap (hw : (Tw).Nonempty)
    (hγ : ∀ x ∈ r.val.γ, x.isLeft) : LinearMap.ker πk = LinearMap.ker f := by
  ext v
  exact cutInputOrderedWindowCoefMap_eq_zero_iff Q Λ θ β N q t h hQ h₁ c r s u hw hγ v

/-- The window summand of the nested Mackey quotient is induced from the coefficient
quotient, via the two maps out of the affine window induction (Webster,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half). -/
def cutInputOrderedWindowCoefEquiv (hw : (Tw).Nonempty)
    (hγ : ∀ x ∈ r.val.γ, x.isLeft) :
    Jbar ≃ₗ[k] LinearMap.range f :=
  rangeEquivOfSurjective πk f hπ (ker_cutInputOrderedWindowCoefMap Q Λ θ β N q t h hQ h₁ c r s u hw hγ)

/-- The equivalence sends induced representatives to their classes in the nested layer. -/
theorem cutInputOrderedWindowCoefEquiv_apply (hw : (Tw).Nonempty)
    (hγ : ∀ x ∈ r.val.γ, x.isLeft) (v : J) :
    cutInputOrderedWindowCoefEquiv Q Λ θ β N q t h hQ h₁ c r s u hw hγ (π v) =
      (f).rangeRestrict v :=
  rangeEquivOfSurjective_apply πk f hπ
    (ker_cutInputOrderedWindowCoefMap Q Λ θ β N q t h hQ h₁ c r s u hw hγ) v

set_option hygiene false in
local notation "E" => cutInputOrderedWindowCoefEquiv Q Λ θ β N q t h hQ h₁ c r s u

/-- The induced coefficient quotient carries the window diagram action on the
range in the nested Mackey layer. -/
theorem cutInputOrderedWindowCoefEquiv_smul (hw : (Tw).Nonempty)
    (hγ : ∀ x ∈ r.val.γ, x.isLeft) (d : A) (y : Jbar) :
    (E hw hγ (d • y)).val =
      cutInputOrderedNestedAct Q Λ θ β N q t h hQ h₁ c
        (castAlg S r.val.h₁ (e s) ⊗ₜ castAlg S r.val.h₂ d) (E hw hγ y).val := by
  obtain ⟨v, rfl⟩ := hπ y
  rw [← (π).map_smul, cutInputOrderedWindowCoefEquiv_apply, cutInputOrderedWindowCoefEquiv_apply]
  exact cutInputOrderedWindowMap_smul Q Λ θ β N q t h hQ h₁ c r s u d v

end Categorification.Stendhal.CupCap
