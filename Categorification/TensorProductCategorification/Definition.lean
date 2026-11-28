/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StandardlyStratified
import Categorification.TensorProductCategorification.CategoricalAction
import Categorification.TensorProductCategorification.PowerDatum
import Categorification.TensorProductCategorification.AbelianK0
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor product categorifications (Losev–Webster §3.2)

I. Losev, B. Webster, *On uniqueness of tensor products of irreducible categorifications*,
arXiv:1303.1336v3, §3.2: a tensor product categorification of `V₁ ⊗ ⋯ ⊗ Vₙ` is a categorical
`g`-action with exact `E_i`, `F_i` and locally nilpotent `y`, together with a standardly
stratified structure (Definition 2.1) satisfying

* (TPC1) the poset is that of `n`-tuples of weights `μ_j` of `V_j` in the inverse dominance
  order;
* (TPC2) the associated graded category carries a categorical `g^{⊕n}`-action whose weight-`μ`
  part is the stratum `C_μ`, with `K⁰` isomorphic to `V₁ ⊗ ⋯ ⊗ Vₙ` as a `g^{⊕n}`-module, and
  the stratum of the highest weight is equivalent to finite-dimensional vector spaces;
* (TPC3) `E_i Δ_μ(M)` and `F_i Δ_μ(M)` have filtrations with subquotients `Δ(ⱼE_i M)`,
  `Δ(ⱼF_i M)`, `j = 1, …, n`.

## Readings

* **Weights.** The library's weight convention is the negative of Losev–Webster's (see
  `CategoricalAction`): weights are written `ν_j + Σ α_j(i) i_X` with `ν_j` the highest weight of
  `V_j` and `α_j ∈ ℕ[I]`. The poset of TPC1 is indexed by the tuples `α = (α_j)` (`RootTuple`);
  `α ≤ β` iff every partial sum `α_1 + ⋯ + α_j` is `≤ β_1 + ⋯ + β_j` and the totals agree. This
  is Losev–Webster's inverse dominance order on `μ_j = ν_j - α_j` when the simple roots are
  linearly independent; tuples whose `μ_j` is not a weight of `V_j` carry empty strata.
* **`K⁰`.** TPC2 is read with rational coefficients (Losev–Webster's Proposition 3.2(1), which
  TPC2 invokes, states `ℚ ⊗ K⁰`). The module `V₁ ⊗ ⋯ ⊗ Vₙ` and its `g^{⊕n}`-operators are
  parameters `V`, `EV`, `FV`.
* **TPC3.** Losev–Webster do not fix the order of the subquotients; the filtration may list
  them in any order.

## Main definitions

* `RootTuple I n` with its partial order (TPC1), `RootTuple.weight`, `RootTuple.bump`.
* `HasFiltrationList`: a filtration with prescribed subquotients.
* `TPCData`: a categorical action, standardly stratified structures on its weight spaces with
  poset `RootTuple I n`, a categorical `g^{⊕n}`-action, and the identifications of strata with
  its weight spaces.
* `TPCData.IsTensorProductCategorification`: the remaining conditions of §3.2.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits QuantumGroup TwoRep

universe w v u u' v'

noncomputable section

/-- `n`-tuples `α = (α_j)` of elements of `ℕ[I]`, indexing the tuples of weights
`μ_j = ν_j - α_j` of Losev–Webster's axiom TPC1. -/
def RootTuple (I : Type*) (n : ℕ) : Type _ := Fin n → (I →₀ ℕ)

namespace RootTuple

variable {I : Type*} {n : ℕ}

/-- The partial sums `α_1 + ⋯ + α_j`, `j = 0, …, n`. -/
def partialSums (α : Fin n → I →₀ ℕ) : Fin (n + 1) → (I →₀ ℕ) := Fin.partialSum α

theorem partialSums_injective : Function.Injective (partialSums (I := I) (n := n)) := by
  intro α β h
  funext j
  have hj := congrFun h j.succ
  have hc := congrFun h j.castSucc
  simp only [partialSums, Fin.partialSum_succ] at hj hc
  rw [hc] at hj
  exact add_left_cancel hj

/-- **The inverse dominance order** (Losev–Webster, TPC1): `α ≤ β` iff every partial sum of `α`
is at most the corresponding partial sum of `β` and the totals agree. -/
instance : PartialOrder (RootTuple I n) where
  le α β := (∀ j, partialSums α j ≤ partialSums β j) ∧
    partialSums α (Fin.last n) = partialSums β (Fin.last n)
  le_refl _ := ⟨fun _ => le_rfl, rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun j => (h₁.1 j).trans (h₂.1 j), h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := partialSums_injective (funext fun j => le_antisymm (h₁.1 j) (h₂.1 j))

theorem le_iff {α β : RootTuple I n} : α ≤ β ↔ (∀ j, partialSums α j ≤ partialSums β j) ∧
    partialSums α (Fin.last n) = partialSums β (Fin.last n) := Iff.rfl

variable {Cd : CartanDatum I} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The tuple of weights `ν_j + Σ_i α_j(i) i_X` in the library's convention. -/
def weight (RD : UDot.WeightDatum Cd X Y) (ν : Fin n → X) (α : Fin n → I →₀ ℕ) : Fin n → X :=
  fun j => ν j + (α j).sum fun i m => m • RD.iX i

/-- The total weight `Σ_j (ν_j + Σ_i α_j(i) i_X)`. -/
def totalWeight (RD : UDot.WeightDatum Cd X Y) (ν : Fin n → X) (α : Fin n → I →₀ ℕ) : X :=
  ∑ j, weight RD ν α j

/-- Add the simple root `i` in the `j`-th factor. -/
def bump (α : Fin n → I →₀ ℕ) (j : Fin n) (i : I) : RootTuple I n :=
  Function.update α j (α j + Finsupp.single i 1)

/-- Remove the simple root `i` from the `j`-th factor. -/
def unbump (α : Fin n → I →₀ ℕ) (j : Fin n) (i : I) : RootTuple I n :=
  Function.update α j (α j - Finsupp.single i 1)

theorem weight_bump (RD : UDot.WeightDatum Cd X Y) (ν : Fin n → X) (α : Fin n → I →₀ ℕ)
    (j : Fin n) (i : I) :
    weight RD ν (bump α j i) = weight RD ν α + (RD.power n).iX (j, i) := by
  funext j'
  simp only [weight, bump, Pi.add_apply, UDot.WeightDatum.power_iX]
  by_cases h : j' = j
  · subst h
    rw [Function.update_self, Pi.single_eq_same,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul]),
      Finsupp.sum_single_index (by simp), one_smul, add_assoc]
  · rw [Function.update_of_ne h, Pi.single_eq_of_ne h, add_zero]

theorem totalWeight_bump (RD : UDot.WeightDatum Cd X Y) (ν : Fin n → X) (α : Fin n → I →₀ ℕ)
    (j : Fin n) (i : I) :
    totalWeight RD ν (bump α j i) = totalWeight RD ν α + RD.iX i := by
  simp only [totalWeight, weight_bump, Pi.add_apply, Finset.sum_add_distrib,
    UDot.WeightDatum.power_iX, Finset.sum_pi_single', Finset.mem_univ, ite_true]

theorem bump_unbump {α : Fin n → I →₀ ℕ} {j : Fin n} {i : I} (h : 0 < α j i) :
    bump (unbump α j i) j i = α := by
  funext j'
  by_cases hj : j' = j
  · subst hj
    simp only [bump, unbump, Function.update_self]
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)
  · simp only [bump, unbump, Function.update_of_ne hj]

end RootTuple

section Filtration

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `X` has a finite filtration whose successive subquotients, from the top down, are
isomorphic to the entries of the list. -/
inductive HasFiltrationList : List C → C → Prop
  | nil {X : C} : IsZero X → HasFiltrationList [] X
  | cons {X Y : C} {l : List C} (T : ShortComplex C) : T.ShortExact →
      HasFiltrationList l T.X₁ → Nonempty (T.X₃ ≅ Y) → Nonempty (T.X₂ ≅ X) →
      HasFiltrationList (Y :: l) X

end Filtration

universe u₁

variable {I : Type*} {Cd : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]

/-- The abelian structure of a weight space of a categorical action. -/
abbrev CategoricalAction.abelianObj {k : Type w} [Field k] {RD : UDot.WeightDatum Cd X Y}
    {Q : I → I → MvPolynomial (Fin 2) k} (A : CategoricalAction.{w, v, u} k RD Q) (x : X) :
    Abelian (A.fam.obj x) :=
  (A.isAbelian x).abelian

attribute [local instance] CategoricalAction.abelianObj

/-- **The data of a tensor product categorification** (Losev–Webster, arXiv:1303.1336v3, §3.2)
of `V₁ ⊗ ⋯ ⊗ Vₙ` with highest weights `ν` (library convention): a categorical `g`-action,
standardly stratified structures on its weight spaces with poset `RootTuple I n` (TPC1), a
categorical `g^{⊕n}`-action and equivalences of the strata `C_ξ` with its weight spaces of
weight `RootTuple.weight RD ν ξ` (the first part of TPC2). -/
structure TPCData (k : Type w) [Field k] (RD : UDot.WeightDatum Cd X Y)
    (Q : I → I → MvPolynomial (Fin 2) k) (n : ℕ) (ν : Fin n → X) where
  /-- The categorical `g`-action. -/
  action : CategoricalAction.{w, v, u} k RD Q
  /-- The labelling of the simple objects of each weight space by `RootTuple I n`. -/
  labelling : ∀ x, SimpleLabelling (action.fam.obj x) (RootTuple I n)
  isSerreClass_le : ∀ x ξ, ((labelling x).le ξ).IsSerreClass
  isSerreClass_ltIn : ∀ x ξ, haveI := isSerreClass_le x
    ((labelling x).ltIn ξ).IsSerreClass
  /-- The standardly stratified structures (Definition 2.1). -/
  stratification : ∀ x, @StandardStratification.{_, _, _, v', u'} _ _ _ _ _ (labelling x)
    (isSerreClass_le x) (isSerreClass_ltIn x)
  /-- The categorical `g^{⊕n}`-action on the associated graded category. -/
  grAction : CategoricalAction.{w, v, u} k (RD.power n) (powerQ Q n)
  /-- The stratum `C_ξ` of weight `x` is the weight space of weight `weight ν ξ` of the
  `g^{⊕n}`-action. -/
  grEquiv : ∀ x ξ, RootTuple.totalWeight RD ν ξ = x →
    @Equivalence ((stratification x).Sub ξ) (grAction.fam.obj (RootTuple.weight RD ν ξ))
      ((stratification x).cat ξ) _

namespace TPCData

open scoped Classical

variable {k : Type w} [Field k] {RD : UDot.WeightDatum Cd X Y}
  {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ} {ν : Fin n → X}
  (D : TPCData.{w, v, u, u', v'} k RD Q n ν)

instance instIsSerreClassLe (x : X) (ξ : RootTuple I n) : ((D.labelling x).le ξ).IsSerreClass :=
  D.isSerreClass_le x ξ

instance instIsSerreClassLtIn (x : X) (ξ : RootTuple I n) :
    ((D.labelling x).ltIn ξ).IsSerreClass :=
  D.isSerreClass_ltIn x ξ

/-- The standardization `Δ_ξ : C_ξ → C`, valued in the weight space `x`. -/
def standardize (x : X) (ξ : RootTuple I n) : (D.stratification x).Sub ξ → D.action.fam.obj x :=
  fun M => (((D.stratification x).Δ ξ).obj M).obj

/-- `ⱼE_i` on strata: `C_ξ → C_{bump ξ j i}`, through the `g^{⊕n}`-action. -/
def grE (x : X) (ξ : RootTuple I n) (hξ : RootTuple.totalWeight RD ν ξ = x) (j : Fin n) (i : I)
    (M : (D.stratification x).Sub ξ) :
    (D.stratification (x + RD.iX i)).Sub (RootTuple.bump ξ j i) :=
  (D.grEquiv (x + RD.iX i) (RootTuple.bump ξ j i)
      ((RootTuple.totalWeight_bump RD ν ξ j i).trans (by rw [hξ]))).inverse.obj
    ((D.grAction.fam.E (j, i) (RootTuple.weight_bump RD ν ξ j i).symm).obj.obj
      ((D.grEquiv x ξ hξ).functor.obj M))

theorem totalWeight_unbump {x : X} {ξ : Fin n → I →₀ ℕ} {i : I}
    (hξ : RootTuple.totalWeight RD ν ξ = x + RD.iX i) {j : Fin n} (h : 0 < ξ j i) :
    RootTuple.totalWeight RD ν (RootTuple.unbump ξ j i) = x := by
  have := RootTuple.totalWeight_bump RD ν (RootTuple.unbump ξ j i) j i
  rw [RootTuple.bump_unbump h, hξ] at this
  exact (add_right_cancel this).symm

/-- `ⱼF_i` on strata: `C_ξ → C_{unbump ξ j i}` when `α_j(i) > 0`. -/
def grF (x : X) (ξ : RootTuple I n) (j : Fin n) (i : I)
    (hξ : RootTuple.totalWeight RD ν ξ = x + RD.iX i) (h : 0 < ξ j i)
    (M : (D.stratification (x + RD.iX i)).Sub ξ) :
    (D.stratification x).Sub (RootTuple.unbump ξ j i) :=
  (D.grEquiv x (RootTuple.unbump ξ j i) (totalWeight_unbump hξ h)).inverse.obj
    ((D.grAction.fam.F (j, i)
        ((RootTuple.weight_bump RD ν _ j i).symm.trans
          (congrArg (RootTuple.weight RD ν) (RootTuple.bump_unbump h)))).obj.obj
      ((D.grEquiv (x + RD.iX i) ξ hξ).functor.obj M))

/-- The rational Grothendieck group `ℚ ⊗ K⁰(gr C)` of the associated graded category, as the
direct sum of the `K⁰` of the weight spaces of the `g^{⊕n}`-action. -/
abbrev GrK0 : Type _ :=
  DirectSum (Fin n → X) fun μ =>
    letI := (D.grAction.isAbelian μ).abelian
    AbelianK0 (D.grAction.fam.obj μ)

/-- The class of `ⱼE_i` (colour `a = (j, i)`) on `K⁰(gr C)`. -/
def grK0E (a : Fin n × I) : D.GrK0 →+ D.GrK0 :=
  DirectSum.toAddMonoid fun μ =>
    letI := (D.grAction.isAbelian μ).abelian
    letI := (D.grAction.isAbelian (μ + (RD.power n).iX a)).abelian
    haveI := D.grAction.preservesFiniteLimits_E a (rfl : μ + (RD.power n).iX a = _)
    haveI := D.grAction.preservesFiniteColimits_E a (rfl : μ + (RD.power n).iX a = _)
    (DirectSum.of (fun μ => letI := (D.grAction.isAbelian μ).abelian
      AbelianK0 (D.grAction.fam.obj μ)) (μ + (RD.power n).iX a)).comp
      (AbelianK0.map (D.grAction.fam.E a rfl).obj)

/-- The class of `ⱼF_i` (colour `a = (j, i)`) on `K⁰(gr C)`. -/
def grK0F (a : Fin n × I) : D.GrK0 →+ D.GrK0 :=
  DirectSum.toAddMonoid fun μ =>
    letI := (D.grAction.isAbelian μ).abelian
    letI := (D.grAction.isAbelian (μ - (RD.power n).iX a)).abelian
    haveI := D.grAction.preservesFiniteLimits_F a (sub_add_cancel μ ((RD.power n).iX a))
    haveI := D.grAction.preservesFiniteColimits_F a (sub_add_cancel μ ((RD.power n).iX a))
    (DirectSum.of (fun μ => letI := (D.grAction.isAbelian μ).abelian
      AbelianK0 (D.grAction.fam.obj μ)) (μ - (RD.power n).iX a)).comp
      (AbelianK0.map (D.grAction.fam.F a (sub_add_cancel μ ((RD.power n).iX a))).obj)

/-- **Tensor product categorification** (Losev–Webster, arXiv:1303.1336v3, §3.2), for the
`g^{⊕n}`-module `V` with operators `EV a`, `FV a`, `a = (j, i)` (in the intended application,
`V₁ ⊗ ⋯ ⊗ Vₙ` with `g` acting on the `j`-th factor). -/
structure IsTensorProductCategorification (V : Type*) [AddCommGroup V] [Module ℚ V]
    (EV FV : Fin n × I → Module.End ℚ V) : Prop where
  /-- `y` acts locally nilpotently on `F_i`. -/
  dotLocallyNilpotent : D.action.DotLocallyNilpotent
  /-- Each weight space is artinian with blocks equivalent to modules over
  finite-dimensional algebras. -/
  finiteBlocks : ∀ x, IsFiniteBlockCategory k (D.action.fam.obj x)
  /-- The simples of weight `x` have labels of total weight `x`. -/
  totalWeight_label : ∀ x (l : (D.labelling x).Λ),
    RootTuple.totalWeight RD ν ((D.labelling x).ρ l) = x
  /-- Weight spaces of the `g^{⊕n}`-action at weights not of the form `weight ν ξ` vanish. -/
  isZero_grAction : ∀ μ, (∀ ξ, RootTuple.weight RD ν ξ ≠ μ) →
    ∀ M : D.grAction.fam.obj μ, IsZero M
  /-- TPC2: the highest-weight stratum is finite-dimensional vector spaces. -/
  vacuum : Nonempty (D.grAction.fam.obj (RootTuple.weight RD ν 0) ≌ FGModuleCat.{w} k)
  /-- TPC2: `ℚ ⊗ K⁰(gr C) ≅ V` as `g^{⊕n}`-modules. -/
  k0 : ∃ e : TensorProduct ℤ ℚ D.GrK0 ≃ₗ[ℚ] V, ∀ a,
    e.toLinearMap ∘ₗ LinearMap.baseChange ℚ (D.grK0E a).toIntLinearMap =
        EV a ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ LinearMap.baseChange ℚ (D.grK0F a).toIntLinearMap =
        FV a ∘ₗ e.toLinearMap
  /-- TPC3 for `E_i`. -/
  filtration_E : ∀ x ξ (hξ : RootTuple.totalWeight RD ν ξ = x) (i : I)
    (M : (D.stratification x).Sub ξ),
    ∃ l : List (D.action.fam.obj (x + RD.iX i)),
      l.Perm (List.ofFn fun j =>
        D.standardize (x + RD.iX i) (RootTuple.bump ξ j i) (D.grE x ξ hξ j i M)) ∧
      HasFiltrationList l ((D.action.fam.E i rfl).obj.obj (D.standardize x ξ M))
  /-- TPC3 for `F_i`. -/
  filtration_F : ∀ x ξ (i : I) (hξ : RootTuple.totalWeight RD ν ξ = x + RD.iX i)
    (M : (D.stratification (x + RD.iX i)).Sub ξ),
    ∃ l : List (D.action.fam.obj x),
      l.Perm (List.ofFn fun j => if h : 0 < ξ j i then
          some (D.standardize x (RootTuple.unbump ξ j i) (D.grF x ξ j i hξ h M))
        else none).reduceOption ∧
      HasFiltrationList l ((D.action.fam.F i rfl).obj.obj (D.standardize (x + RD.iX i) ξ M))

end TPCData

end

end Categorification.TensorProductCategorification
