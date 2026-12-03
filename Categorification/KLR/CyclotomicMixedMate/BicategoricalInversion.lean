/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.KLR.CyclotomicMixedMate.BicategoricalComparison

/-!
# BicategoricalInversion

Invertibility of the actual four-object cyclotomic bicategorical mate on
input {i} + γ for distinct colours. Comparison holds over any commutative ring;
inversion assumes `KLRSymm Q`.
This does not construct a global RouqFamily, all-multiset mixed inversion,
graded action, or nondegeneracy theorem.
-/

noncomputable section
open CategoryTheory
namespace Categorification.KLR.KLRAlgebra.AbsentColour.BicategoricalMixedMate
open MixedMate Categorification.TwoRep
open scoped ModuleCat.Algebra
universe u v w
variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
  (γ : Multiset I) (i j : I)
local notation "C" => CycKLR k Q a ((Singleton.singleton i : Multiset I) + γ)

/-- Equality of the actual bicategorical mate and the accepted original natural mate. -/
theorem bicatMate_hom :
    bicatMateNat.{u,v,w} Q a γ i j = MixedNatIso.mateTrans Q a γ i j := by
  apply NatTrans.ext
  funext M
  apply ModuleCat.hom_ext
  have h₁ := bicatMateNat_app Q a γ i j M
  have h₂ := MixedNatIso.mateTrans_app Q a γ i j M
  exact h₁.trans h₂.symm

/-- The actual component is the original upper Hom equivalence after scalar rebundling. -/
theorem bicatMate_app_homToRes (M : ModuleCat.{max u v w} C) :
    (((bicatMateNat Q a γ i j).app M).hom).comp
        (MixedNatIso.sourceEquiv Q a γ i j M).symm.toLinearMap =
      homToRes Q i a ({j} + γ)
        ((liftedCounit Q a γ i j M).comp
          (crossingLinear Q a γ i j (Res Q i a γ M))) := by
  rw [bicatMate_hom]
  exact MixedNatIso.mateTrans_app_homToRes Q a γ i j M

variable (hij : i ≠ j) (hsym : KLRSymm Q)

/-- The accepted inverse on the original four-object square. -/
def bicatMateIso : ConcreteAdjunction.res.{u,v,w} Q i a γ ≫
    ConcreteAdjunction.ind Q j a γ ≅
      upperInd Q a γ i j ≫ ConcreteAdjunction.res Q i a ({j} + γ) :=
  ObjectProperty.isoMk _ (MixedNatIso.mixedNatIso Q a γ i j hij hsym)

theorem bicatMateIso_hom :
    (bicatMateIso.{u,v,w} Q a γ i j hij hsym).hom = bicatMate Q a γ i j := by
  apply ObjectProperty.hom_ext
  exact (bicatMate_hom Q a γ i j).symm

include hij hsym in
/-- Invertibility of the actual mate, not of a substituted crossing or replacement model. -/
theorem bicatMate_isIso : IsIso (bicatMate.{u,v,w} Q a γ i j) := by
  rw [← bicatMateIso_hom Q a γ i j hij hsym]
  infer_instance

theorem bicatMate_forward_inverse :
    bicatMate.{u,v,w} Q a γ i j ≫ (bicatMateIso Q a γ i j hij hsym).inv = 𝟙 _ := by
  rw [← bicatMateIso_hom Q a γ i j hij hsym]
  exact (bicatMateIso Q a γ i j hij hsym).hom_inv_id

theorem bicatMate_inverse_forward :
    (bicatMateIso.{u,v,w} Q a γ i j hij hsym).inv ≫ bicatMate Q a γ i j = 𝟙 _ := by
  rw [← bicatMateIso_hom Q a γ i j hij hsym]
  exact (bicatMateIso Q a γ i j hij hsym).inv_hom_id

end Categorification.KLR.KLRAlgebra.AbsentColour.BicategoricalMixedMate
