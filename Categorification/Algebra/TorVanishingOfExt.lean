/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedRightTensorMateAssembly
import Categorification.Algebra.DerivedTensorAcyclicCover
import Categorification.Algebra.ExtTorVanishing

/-!
# The derived tensor acyclicity condition from Ext vanishing

For an ordinary `(A, R)`-bimodule `M` with a field action commuting with its right
`R`-action, positive Ext into its field dual implies that `M ⊗ᴸ_R N` has homology only
in degree zero. Computing the derived tensor over the same projective resolution identifies
the underlying integral homology for target rings `A` and `ℤ`. This is the Ext reduction
used in the trace half of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19.
-/

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Limits DG DG.DerivedCategory
open scoped DG.DegreeZero

variable {k A R : Type} [Field k] [Ring A] [Ring R]
  [DG.HasDerivedCategory.{0, 0} A] [DG.HasDerivedCategory.{0, 0} R]
  [DG.HasDerivedCategory.{0, 0} ℤ]
  (M N : Type) [AddCommGroup M] [Module A M] [Module Rᵐᵒᵖ M] [SMulCommClass A Rᵐᵒᵖ M]
  [Module k M] [SMulCommClass k Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]

/-- **The Ext reduction for the Webster trace exchange** (v3, §7.3, Lemma 7.19):
positive Ext vanishing into the field dual gives the off-zero Tor vanishing condition.
The hypothesis `hExt` is the remaining vanishing input. -/
theorem torVanishesOffZero_of_subsingleton_ext_rightDual
    (hExt : ∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext.{0} (ModuleCat.of R N) (ModuleCat.of R (RightDual k M)) n)) :
    TorVanishesOffZero A R M N := by
  intro i hi
  let X := ModuleCat.of R N
  let P := projectiveResolution X
  have hP := projectiveResolutionDGModel_kProjective (R := R) P
  have : IsIso (Q.map (projectiveResolutionDGAugToOrdinary P)) :=
    (isIso_Q_map_iff _).mpr (projectiveResolutionDGAugToOrdinary_quasiIso P)
  let augment := asIso (Q.map (projectiveResolutionDGAugToOrdinary P))
  let Fℤ := derivedTensor.{0} ℤ R (ModuleCat.of Rᵐᵒᵖ M)
  let FA := derivedTensor.{0} A R M
  let eℤ := Fℤ.mapIso augment.symm ≪≫ derivedTensorObjIso hP
  let eA := FA.mapIso augment.symm ≪≫ derivedTensorObjIso hP
  have hℤ : IsZero ((homologyFunctor ℤ i).obj (Fℤ.obj (Q.obj ((degreeZeroModuleFunctor R).obj X)))) := by
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · let n := (-i).toNat
      have hn : (n : ℤ) = -i := Int.toNat_of_nonneg (by omega)
      rw [show i = -(n : ℤ) by omega]
      exact (isZero_derivedTensorHomology_iff_subsingleton_ext_rightDual (k := k) M X n).2
        (hExt n (by omega))
    · exact isZero_derivedTensorHomology_module_of_pos (ModuleCat.of Rᵐᵒᵖ M) X hpos
  have hQℤ := hℤ.of_iso ((homologyFunctor ℤ i).mapIso eℤ.symm)
  have hCoh := (DG.DerivedCategory.cohomologyAddEquiv ℤ _ i).subsingleton_congr.2
    (ModuleCat.subsingleton_of_isZero hQℤ)
  refine IsZero.of_iso ?_ ((homologyFunctor ℤ i).mapIso eA)
  exact ModuleCat.isZero_iff_subsingleton.2
    ((DG.DerivedCategory.cohomologyAddEquiv ℤ _ i).subsingleton_congr.1 hCoh)

end Categorification
