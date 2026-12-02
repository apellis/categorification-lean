/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.ExtTorDualityModule
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Ext detects Tor over a field

A field-linear functional on a dg module that annihilates boundaries can detect any nonzero
homology class. For a right `R`-module `L` over a field and a left `R`-module `X`, it follows
that `Torₙ(L, X)` vanishes exactly when derived maps from `X` to `Hom_k(L, k)⟦n⟧` vanish.
This is the converse comparison needed for the trace half of Webster, arXiv:1309.3796v3,
§7.3, Lemma 7.19.
-/

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Limits DG DG.DegreeZero DG.DerivedCategory

universe u

section FieldDual

variable {k : Type u} [Field k] {Y : Type u} [AddCommGroup Y] [DGAddCommGroup Y] [Module k Y]
  [DGModule k Y]

/-- Over a field, vanishing of the dual cohomology detects vanishing of cohomology. -/
theorem subsingleton_cohomology_of_HOM_field {n : ℤ}
    [Subsingleton (cohomology (DGModule.HOM k Y k) n)] :
    Subsingleton (cohomology Y (-n)) := by
  refine ⟨fun a b => ?_⟩
  suffices ∀ a : cohomology Y (-n), a = 0 by rw [this a, this b]
  intro a
  induction a using cohomology.induction_on with
  | h y =>
    apply (cohomology.mk_eq_zero_iff y).2
    let B := LinearMap.range (DGModule.dLinear k k Y)
    have hs : (Submodule.mkQ B) (y : Y) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff k _).1
      intro f
      let g : Y →ₗ[k] k := f ∘ₗ Submodule.mkQ B ∘ₗ gradeProj k Y (-n)
      have hg (x : Y) : g (d x) = 0 := by
        change f (B.mkQ (gradeProj k Y (-n) (d x))) = 0
        rw [show -n = (-n - 1) + 1 by omega, gradeProj_d]
        have hB : B.mkQ (d (gradeProj k Y (-n - 1) x)) = 0 :=
          (Submodule.Quotient.mk_eq_zero B).2
            (LinearMap.mem_range_self (DGModule.dLinear k k Y) _)
        rw [hB, map_zero]
      let z : Cochain k Y k n :=
        { toFun := g
          map_zero' := map_zero g
          map_add' := map_add g
          map_mem' := fun i x hx => by
            by_cases hi : i = -n
            · exact (mem_grading_iff (R := k)).2 (Or.inl (by omega))
            · change f (B.mkQ (gradeProj k Y (-n) x)) ∈ grading (i + n)
              rw [gradeProj_of_mem_ne hx hi, map_zero, map_zero]
              exact zero_mem _
          map_smul' := fun {i c} hc x => by
            rcases (mem_grading_iff (R := k)).1 hc with rfl | rfl
            · simp only [mul_zero, koszulSign, Int.negOnePow_zero, one_smul]
              exact g.map_smul c x
            · simp }
      have hz : δ n (n + 1) z = 0 := Cochain.ext fun x => by
        rw [δ_apply n (n + 1) rfl, DG.DegreeZero.d_apply]
        change 0 - koszulSign n • g (d x) = 0
        rw [hg, smul_zero, sub_zero]
      let c : cocycles (DGModule.HOM k Y k) n :=
        ⟨DirectSum.of _ n z, of_mem_summand _ _, by
          change d (DirectSum.of _ n z : DGModule.HOM k Y k) = 0
          rw [DGModule.HOM.d_of, hz, map_zero]⟩
      have hc : cohomology.mk (DGModule.HOM k Y k) n c = 0 := Subsingleton.elim _ _
      obtain ⟨w, ⟨w₀, rfl⟩, hw⟩ := (cohomology.mk_eq_zero_iff c).1 hc
      have hn : n - 1 + 1 = n := by omega
      change d (DirectSum.of _ (n - 1) w₀) = DirectSum.of _ n z at hw
      have hδ : (DirectSum.of _ n (δ (n - 1) n w₀) : DGModule.HOM k Y k) =
          d (DirectSum.of _ (n - 1) w₀) := by
        rw [DGModule.HOM.d_of]
        exact DGModule.HOM.of_congr hn.symm fun x => by rw [δ_apply _ _ hn, δ_apply _ _ rfl]
      have hw' : δ (n - 1) n w₀ = z :=
        DirectSum.of_injective (β := fun i => Cochain k Y k i) n (hδ.trans hw)
      have hv := congrArg (fun h : Cochain k Y k n => h (y : Y)) hw'
      rw [δ_apply (n - 1) n hn, DG.DegreeZero.d_apply, y.2.2,
        map_zero, smul_zero, sub_zero] at hv
      change 0 = f (B.mkQ (gradeProj k Y (-n) y)) at hv
      rw [gradeProj_of_mem y.2.1] at hv
      exact hv.symm
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero B).1 hs
    change d x = (y : Y) at hx
    refine ⟨gradeProj k Y (-n - 1) x, gradeProj_mem _ _, ?_⟩
    rw [← gradeProj_d, show -n - 1 + 1 = -n by omega, hx, gradeProj_of_mem y.2.1]

end FieldDual

open scoped DG.DGModule.HOM.LeftAction

section Ordinary

variable {k R : Type} [Field k] [Ring R] (L : Type) [AddCommGroup L] [Module k L]
  [Module Rᵐᵒᵖ L] [SMulCommClass k Rᵐᵒᵖ L] [DG.HasDerivedCategory.{0, 0} R]
  [DG.HasDerivedCategory.{0, 0} ℤ]

/-- **Ext detects Tor** (Webster v3, §7.3, Lemma 7.19): if all degree-`n` derived maps
`X → Hom_k(L, k)⟦n⟧` vanish, then the degree-`-n` homology of `L ⊗ᴸ_R X` vanishes. -/
theorem isZero_derivedTensorHomology_of_subsingleton_hom_rightDual_shift
    (X : ModuleCat.{0} R) (n : ℤ)
    (h : Subsingleton (Q.obj ((degreeZeroModuleFunctor R).obj X) ⟶
      (Q.obj ((degreeZeroModuleFunctor R).obj (ModuleCat.of R (RightDual k L))))⟦n⟧)) :
    IsZero ((homologyFunctor ℤ (-n)).obj ((derivedTensor.{0} ℤ R
      (ModuleCat.of Rᵐᵒᵖ L)).obj (Q.obj ((degreeZeroModuleFunctor R).obj X)))) := by
  let P := projectiveResolution X
  have hP := projectiveResolutionDGModel_kProjective (R := R) P
  have : IsIso (Q.map (projectiveResolutionDGAugToOrdinary P)) :=
    (isIso_Q_map_iff _).mpr (projectiveResolutionDGAugToOrdinary_quasiIso P)
  let I₀ := asIso (Q.map (projectiveResolutionDGAugToOrdinary P))
  let I : Q.obj (projectiveResolutionDGModel P) ≅ Q.obj ((degreeZeroModuleFunctor R).obj X) := I₀
  let e : (degreeZeroModuleFunctor R).obj (ModuleCat.of R (RightDual k L)) ≅
      dualModule (k := k) L := DGModuleCat.isoOfDGModuleEquiv (rightDualDGEquiv L)
  have hHom := (Iso.homCongr I ((shiftFunctor _ n).mapIso (Q.mapIso e.symm))).subsingleton_congr.2 h
  have hCoh := (homShiftAddEquivOfIsKProjective hP (dualModule (k := k) L) n).subsingleton_congr.1 hHom
  have := ((TensorProductOver.curryEquiv k R (InDegreeZero L)
    (projectiveResolutionDGModel P) k).cohomologyAddEquiv n).subsingleton_congr.2 hCoh
  have hTensor := subsingleton_cohomology_of_HOM_field (k := k)
    (Y := TensorProductOver R (InDegreeZero L) (projectiveResolutionDGModel P)) (n := n)
  refine IsZero.of_iso ?_ ((homologyFunctor ℤ (-n)).mapIso
    ((derivedTensor.{0} ℤ R (ModuleCat.of Rᵐᵒᵖ L)).mapIso I.symm ≪≫ derivedTensorObjIso hP))
  exact ModuleCat.isZero_iff_subsingleton.2
    ((DG.DerivedCategory.cohomologyAddEquiv ℤ _ (-n)).subsingleton_congr.1 hTensor)

end Ordinary

end Categorification
