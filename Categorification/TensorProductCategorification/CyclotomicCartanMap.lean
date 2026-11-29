/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CartanMap
import Categorification.TensorProductCategorification.UngradedProjK0
import Categorification.KLR.CyclotomicGradedRestriction
import Categorification.KLR.CyclotomicAction.Comparison

/-!
# The Cartan map of the cyclotomic KLR algebras and induction and restriction

For the cyclotomic KLR algebra `R^Λ(β)` with its grading, the composite of forgetting the
grading and the Cartan map is a map `K₀(R^Λ(β)) → G₀(R^Λ(β))` from the graded projective
Grothendieck group to the Grothendieck group of finitely generated modules (`cycCartanMap`),
`[P] ↦ [P]`. Under it the graded induction `indK0` and the normalized graded restriction
`raiseK0` of Kang–Kashiwara (arXiv:1102.4677v4, §4.2 and §6) become the ungraded functors
`ind` and `res` of the cyclotomic categorical action (`ind_obj_iso`, `res_obj_iso`): the
grading shift in `raiseK0` disappears once the grading is forgotten
(`cycCartanMap_raiseK0_of`).
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Categorification.Graded KLR KLR.CycKLR KLR.CyclotomicAction
open scoped ModuleCat.Algebra

variable {k I : Type} [Field k] [DecidableEq I] {Q : I → I → MvPolynomial (Fin 2) k}
  (G : GradingDatum Q) (Λ : I → ℕ)

local notation "aΛ" => (fun j => (Polynomial.X : Polynomial k) ^ Λ j)
local notation "LP" => LaurentPolynomial ℤ

instance cycKLR_isArtinianRing {a : I → Polynomial k}
    [∀ ν : Multiset I, Module.Finite k (CycKLR k Q a ν)]
    (ν : Multiset I) : IsArtinianRing (CycKLR k Q a ν) :=
  IsArtinianRing.of_finite k _

instance cycKLR_isNoetherianRing {a : I → Polynomial k}
    [∀ ν : Multiset I, Module.Finite k (CycKLR k Q a ν)] (ν : Multiset I) :
    IsNoetherianRing (CycKLR k Q a ν) :=
  IsNoetherianRing.of_finite k _

/-- A finitely generated module as an object of `FGModuleCat`. -/
abbrev fgOf (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    FGModuleCat A :=
  ⟨ModuleCat.of A M, inferInstanceAs (Module.Finite A M)⟩

variable [∀ ν : Multiset I, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ j) ν)]

/-- **The cyclotomic Cartan map** `K₀(R^Λ(ν)) → G₀(R^Λ(ν))`: forget the grading of a graded
projective module and take its class among finitely generated modules. -/
def cycCartanMap (ν : Multiset I) :
    K0 (grade G Λ ν) →+ AbelianK0 (FGModuleCat (CycKLR k Q aΛ ν)) :=
  (cartanMap k (CycKLR k Q aΛ ν)).comp (forgetGrading k)

@[simp] theorem cycCartanMap_of (ν : Multiset I) (P : GProj (grade G Λ ν)) :
    cycCartanMap G Λ ν (K0.of P) = AbelianK0.of (fgOf (CycKLR k Q aΛ ν) P.carrier) := by
  rw [cycCartanMap, AddMonoidHom.comp_apply, forgetGrading_of, cartanMap_of]
  rfl

theorem cycCartanMap_T_smul (ν : Multiset I) (a : ℤ) (x : K0 (grade G Λ ν)) :
    cycCartanMap G Λ ν ((LaurentPolynomial.T a : LP) • x) = cycCartanMap G Λ ν x := by
  rw [cycCartanMap, AddMonoidHom.comp_apply, forgetGrading_T_smul]
  rfl

variable (i : I) (β : Multiset I)

local notation "Si" => (Singleton.singleton i : Multiset I)

/-- Graded induction sends `[P]` to the class of `Ind P`. -/
theorem cycCartanMap_indK0_of (P : GProj (grade G Λ β)) :
    cycCartanMap G Λ (Si + β) (indK0 G Λ i β (K0.of P)) =
      AbelianK0.of (fgOf (CycKLR k Q aΛ (Si + β)) (gradedIndProj G Λ i β P).carrier) := by
  rw [indK0_of, cycCartanMap_of]

omit [∀ ν : Multiset I, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ j) ν)] in
/-- The `k`-module structure of `ModuleCat.of A M` through `algebraMap k A` is the given one. -/
theorem moduleCat_moduleK_eq {A : Type} [Ring A] [Algebra k A] (M : Type) [AddCommGroup M]
    [Module A M] [m : Module k M] (t : IsScalarTower k A M) :
    (ModuleCat.Algebra.instModuleCarrier : Module k (ModuleCat.of A M)) = m :=
  Module.ext' _ _ fun c n => algebraMap_smul A c n

omit [∀ ν : Multiset I, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ j) ν)] in
/-- Cyclotomic induction does not depend on the choice of equal `k`-module structures. -/
def indModuleEquiv (N : Type) [AddCommGroup N] [Module (CycKLR k Q aΛ β) N]
    {m₁ m₂ : Module k N} (h : m₁ = m₂) :
    @KLRAlgebra.AbsentColour.Ind I _ k _ Q i aΛ β N _ m₁ _ ≃ₗ[CycKLR k Q aΛ (Si + β)]
      @KLRAlgebra.AbsentColour.Ind I _ k _ Q i aΛ β N _ m₂ _ := by
  subst h
  exact LinearEquiv.refl _ _

/-- **Graded induction is cyclotomic induction** once the grading is forgotten:
`F_i^Λ P ≅ Ind P` (`KLR.CyclotomicAction.Comparison.equiv`). -/
def ind_obj_iso (P : GProj (grade G Λ β)) :
    (ind.{0, 0, 0} Q aΛ i (rfl : Si + β = Si + β)).obj
        (ModuleCat.of (CycKLR k Q aΛ β) P.carrier) ≅
      ModuleCat.of (CycKLR k Q aΛ (Si + β)) (gradedIndProj G Λ i β P).carrier :=
  ((Comparison.equiv.{0, 0, 0} Q aΛ i β (ModuleCat.of (CycKLR k Q aΛ β) P.carrier)).trans
    (indModuleEquiv Λ i β P.carrier (moduleCat_moduleK_eq P.carrier P.isScalarTower))).toModuleIso

variable (hsym : KLRSymm Q)
  (hQ : ∀ s t : I, s ≠ t → ∃ c : k, IsUnit c ∧ (polyInY (Q s t)).leadingCoeff = Polynomial.C c)
  (C : QuantumGroup.CartanDatum I)

/-- Normalized graded restriction sends `[P]` to the class of `Res P`: its grading shift is
invisible after forgetting the grading. -/
theorem cycCartanMap_raiseK0_of (P : GProj (grade G Λ (Si + β))) :
    cycCartanMap G Λ β (raiseK0 G Λ i β hsym hQ C (K0.of P)) =
      AbelianK0.of
        (fgOf (CycKLR k Q aΛ β) (gradedResProj G Λ i β hsym hQ P).carrier) := by
  rw [raiseK0, LinearMap.smul_apply, cycCartanMap_T_smul, resK0_of, cycCartanMap_of]

omit [∀ ν : Multiset I, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ j) ν)] in
/-- Cyclotomic restriction does not depend on the choice of equal `k`-module structures. -/
def resModuleEquiv (M : Type) [AddCommGroup M] [Module (CycKLR k Q aΛ (Si + β)) M]
    {m₁ m₂ : Module k M} (h : m₁ = m₂)
    (t₂ : @IsScalarTower k (CycKLR k Q aΛ (Si + β)) M _ _ m₂.toSMul) :
    @KLRAlgebra.AbsentColour.Res I _ k _ Q i aΛ β M _ m₁ _ (h ▸ t₂) ≃ₗ[CycKLR k Q aΛ β]
      @KLRAlgebra.AbsentColour.Res I _ k _ Q i aΛ β M _ m₂ _ t₂ := by
  subst h
  exact LinearEquiv.refl _ _

/-- **Graded restriction is cyclotomic restriction** once the grading is forgotten:
`E_i^Λ P ≅ e(β, i) P` (`KLR.CyclotomicAction.Comparison.resEquiv`). -/
def res_obj_iso (P : GProj (grade G Λ (Si + β))) :
    (res.{0, 0, 0} Q aΛ i (rfl : Si + β = Si + β)).obj
        (ModuleCat.of (CycKLR k Q aΛ (Si + β)) P.carrier) ≅
      ModuleCat.of (CycKLR k Q aΛ β) (gradedResProj G Λ i β hsym hQ P).carrier :=
  ((Comparison.resEquiv.{0, 0, 0} Q aΛ i β
      (ModuleCat.of (CycKLR k Q aΛ (Si + β)) P.carrier)).trans
    (resModuleEquiv Λ i β P.carrier (moduleCat_moduleK_eq P.carrier P.isScalarTower)
      P.isScalarTower)).toModuleIso

end Categorification.TensorProductCategorification
