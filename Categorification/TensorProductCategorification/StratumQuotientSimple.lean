/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.IdempotentStandardStratification

/-!
# The quotient functor `π_ξ` takes `L(λ)` to a simple module

I. Losev, B. Webster, arXiv:1303.1336v3, Definition 2.1 asks for a projective cover of
`π_{ρ(λ)} L(λ)` in `C_{ρ(λ)}`; this file shows that `π_{ρ(λ)} L(λ)` is simple, for the idempotent
stratification of `IdempotentStandardStratification.lean`.

* `isSimpleModule_res`: for a corner inclusion `φ : B → R` (every `φ(1) r φ(1)` lies in the
  image), the restriction `φ(1) M` of a simple `R`-module `M` is simple over `B` when nonzero
  (the classical statement that `e L` is simple over `e A e`).
* `simple_labelStratumQuotient`: `π_{ρ(λ)} L(λ)` is a simple module over the corner
  `ē_ξ (A ⧸ I_ξ) ē_ξ`, `ξ = ρ(λ)`; it is nonzero because `ρ(λ)` is a label of `L(λ)`.
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe u

noncomputable section

section Res

variable {B R : Type*} [Ring B] [Ring R] (φ : B →ₙ+* R)

/-- **`e L` is simple over `e A e`**: for a corner inclusion `φ : B → R`, the restriction
`φ(1) M` of a simple `R`-module `M` is a simple `B`-module when it is nonzero. -/
theorem isSimpleModule_res (hφ : ∀ z : R, ∃ b : B, φ b = φ 1 * z * φ 1) (M : Type*)
    [AddCommGroup M] [Module R M] [IsSimpleModule R M] [Nontrivial (InductionAlong.Res φ M)] :
    IsSimpleModule B (InductionAlong.Res φ M) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun x hx y => ?_⟩
  have hx' : x.val ≠ 0 := fun h => hx (InductionAlong.Res.ext h)
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hx' y.val
  obtain ⟨b, hb⟩ := hφ r
  refine ⟨b, InductionAlong.Res.ext ?_⟩
  change φ b • x.val = y.val
  change r • x.val = y.val at hr
  rw [hb, mul_smul, mul_smul, x.prop, hr, y.prop]

end Res

section Strata

variable {A : Type u} [Ring A] {T : Type*} [Fintype T] {e : T → A} {Ξ₀ : Type u}
  [PartialOrder Ξ₀] {β : T → Ξ₀} {S : T → ModuleCat.{u} A} (hsum : ∑ t, e t = 1)
  (hK : HasStandardQuotients e β S) (hfin : Finite (SimpleLabel A))
  (he : OrthogonalIdempotents e)

/-- **`π_{ρ(λ)} L(λ)` is simple** (Losev–Webster, arXiv:1303.1336v3, Definition 2.1): the
restriction of `L(λ)` to the corner of the stratum `ρ(λ)` is a simple module. -/
theorem simple_labelStratumQuotient (l : SimpleLabel A) :
    Simple ((labelStratumQuotient hsum hK hfin he (greatestLabel hsum hK l)).obj
      ⟨l.simple, (simpleLabelling hsum hK hfin).le_simple l⟩) := by
  set ξ := greatestLabel hsum hK l
  set X : (supportedIn.{u, u} e β (Set.Iic ξ.1)).FullSubcategory :=
    (labelStratumEquiv hsum hK hfin he ξ).functor.obj
      ⟨l.simple, (simpleLabelling hsum hK hfin).le_simple l⟩
  set N := (stratumEquivalence e β ξ.1).inverse.obj X
  let j : (ModuleCat.restrictScalars (Ideal.Quotient.mk (stratumIdeal e β ξ.1))).obj N ≃ₗ[A]
      l.simple :=
    ((supportedIn e β (Set.Iic ξ.1)).ι.mapIso
      ((stratumEquivalence e β ξ.1).counitIso.app X)).toLinearEquiv
  have hL : IsSimpleModule A
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (stratumIdeal e β ξ.1))).obj N) :=
    IsSimpleModule.congr j
  let id' : (ModuleCat.restrictScalars (Ideal.Quotient.mk (stratumIdeal e β ξ.1))).obj N →ₛₗ[
      Ideal.Quotient.mk (stratumIdeal e β ξ.1)] N :=
    { toFun := fun n => n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hN : IsSimpleModule (StratumRing e β ξ.1) N :=
    (LinearMap.isSimpleModule_iff_of_bijective id' Function.bijective_id).1 hL
  have hnz : ¬ IsZero ((InductionAlong.resFunctor.{u, u} (stratumCornerIncl β ξ.1 he)).obj N) := by
    rw [isZero_resFunctor_iff]
    intro h
    obtain ⟨⟨t, ht, m, hm⟩, -⟩ := isGreatest_greatestLabel hsum hK l
    apply hm
    have h1 : stratumIdempotent e β ξ.1 • j.symm m = 0 := h (j.symm m)
    have h2 : stratumIdempotent e β ξ.1 • m = 0 := by
      rw [← j.apply_symm_apply m, ← map_smul, h1, map_zero]
    rw [← mul_stratumIdempotent_of_eq β ξ.1 he ht, mul_smul, h2, smul_zero]
  have : Nontrivial (InductionAlong.Res (stratumCornerIncl β ξ.1 he) N) := by
    rw [ModuleCat.isZero_iff_subsingleton] at hnz
    exact not_subsingleton_iff_nontrivial.1 hnz
  have := isSimpleModule_res (stratumCornerIncl β ξ.1 he)
    (fun z => stratumCornerIncl_corner β ξ.1 he z) N
  exact (simple_iff_isSimpleModule' _).2 this

end Strata

end

end Categorification.TensorProductCategorification
