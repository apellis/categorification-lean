/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedTensorCoefficientConcentratedCover

/-!
# The derived triangle of a short exact coefficient sequence

For the ambient Tor calculation in Webster, arXiv:1309.3796v3, §8.2, proof of Proposition
8.4, the connecting sequence must use the maps induced by the two coefficient maps.
Naturality of the projective-resolution comparison identifies these maps.
-/

open CategoryTheory CategoryTheory.Pretriangulated DG DG.DerivedCategory MulOpposite
open scoped DG.DegreeZero

namespace Categorification

universe w

/-- A short exact sequence in the coefficient gives a distinguished triangle with the
induced coefficient maps after derived tensor with an ordinary module. -/
theorem exists_distinguished_derivedTensorCoefficient {k B : Type} [CommRing k] [Ring B]
    [HasDerivedCategory.{w,0} k] [HasDerivedCategory.{w,0} B]
    {M N V : Type} [AddCommGroup M] [Module k M] [Module Bᵐᵒᵖ M] [SMulCommClass k Bᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [SMulCommClass k Bᵐᵒᵖ N]
    [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [SMulCommClass k Bᵐᵒᵖ V]
    (X : ModuleCat.{0} B)
    (f : M →ₗ[k] N) (hf : ∀ (b : B) (m : M), f (op b • m) = op b • f m)
    (g : N →ₗ[k] V) (hg : ∀ (b : B) (n : N), g (op b • n) = op b • g n)
    (hex : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g) :
    ∃ δ, Triangle.mk
      ((derivedTensorCoefficientMap f hf).app (Q.obj ((degreeZeroModuleFunctor B).obj X)))
      ((derivedTensorCoefficientMap g hg).app (Q.obj ((degreeZeroModuleFunctor B).obj X))) δ ∈
        distTriang (DerivedCategory.{w,0} k) := by
  let P := projectiveResolutionDGModel (projectiveResolution X)
  have hfg : g.comp f = 0 := LinearMap.ext fun x => hex.apply_apply_eq_zero x
  let S := coefficientTensorComplex f hf g hg hfg P
  have hS : S.ShortExact := coefficientTensor_shortExact f hf g hg hfg hi hex hs P
  obtain ⟨δ, hD⟩ := exists_distinguished_of_shortExact _ hS
  let D := Triangle.mk (Q.map S.f) (Q.map S.g) δ
  let eM := coefficientResolutionComparison.{w} (⟨M⟩ : CoefficientModule k B) X
  let eN := coefficientResolutionComparison.{w} (⟨N⟩ : CoefficientModule k B) X
  let eV := coefficientResolutionComparison.{w} (⟨V⟩ : CoefficientModule k B) X
  let δ' := eV.inv ≫ δ ≫ (shiftFunctor _ (1 : ℤ)).map eM.hom
  let D' := Triangle.mk
    ((derivedTensorCoefficientMap f hf).app (Q.obj ((degreeZeroModuleFunctor B).obj X)))
    ((derivedTensorCoefficientMap g hg).app (Q.obj ((degreeZeroModuleFunctor B).obj X))) δ'
  have e : D ≅ D' := Triangle.isoMk _ _ eM eN eV
    (coefficientResolutionComparison_naturality.{w} (N := ⟨M⟩) (N' := ⟨N⟩) f hf X)
    (coefficientResolutionComparison_naturality.{w} (N := ⟨N⟩) (N' := ⟨V⟩) g hg X)
    (by
      change δ ≫ (shiftFunctor _ (1 : ℤ)).map eM.hom = eV.hom ≫ δ'
      exact (eV.hom_inv_id_assoc (δ ≫ (shiftFunctor _ (1 : ℤ)).map eM.hom)).symm)
  exact ⟨δ', isomorphic_distinguished _ hD _ e.symm⟩

end Categorification
