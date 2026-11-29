/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.InductionAlongTransportAdjunction
import Categorification.Algebra.InductionAlongTransportEquiv

/-!
# The unit of a transported restriction–induction adjunction

For ring isomorphisms `a : A ≃+* A'`, `c : B ≃+* B'` intertwining `φ` and `φ'`, the unit of the
transported adjunction `Res_φ ⊣ Ind_φ` (`resIndAdjunctionTransport`) at a `B`-module `M` is the
unit of `Res_{φ'} ⊣ Ind_{φ'}` at `M` with scalars restricted along `c⁻¹`, read through the
transport `Ind_φ Res_φ M ≃ Ind_{φ'} Res_{φ'} M` (`indResTransport`).

This identifies the unit of the adjunction `Eᵢ ⊣ Fᵢ` on modules over the tensor product algebras
(Webster, arXiv:1309.3796v3, Theorem 4.31, moved along the ring isomorphisms of Lemma 4.29)
with the unit on the matrix rings of the categorical action.
-/

noncomputable section

namespace Categorification.InductionAlong

open CategoryTheory

universe u w

variable {A B A' B' : Type u} [Ring A] [Ring B] [Ring A'] [Ring B'] {φ : A →ₙ+* B}
  {φ' : A' →ₙ+* B'} (a : A ≃+* A') (c : B ≃+* B') (h : ∀ t, φ' (a t) = c (φ t))

/-- A `B`-module `M` is `M` with scalars restricted along `c⁻¹`, as additive groups. -/
def restrictScalarsSymmAddEquiv (M : ModuleCat.{max u w} B) :
    M ≃+ (ModuleCat.restrictScalars.{max u w} c.symm.toRingHom).obj M :=
  AddEquiv.refl M

theorem restrictScalarsSymmAddEquiv_smul (M : ModuleCat.{max u w} B) (t : B) (m : M) :
    restrictScalarsSymmAddEquiv.{u, w} c M (t • m) = c t • restrictScalarsSymmAddEquiv c M m := by
  change t • m = c.symm (c t) • m
  rw [RingEquiv.symm_apply_apply]

/-- **The unit of the transported adjunction** `Res_φ ⊣ Ind_φ` is the unit of
`Res_{φ'} ⊣ Ind_{φ'}`, read through `indResTransport`. -/
theorem indResTransport_resIndAdjunctionTransport_unit
    (adj' : resFunctor.{u, w} φ' ⊣ functor.{u, w} φ') (M : ModuleCat.{max u w} B) (x : M) :
    indResTransport a c h (restrictScalarsSymmAddEquiv c M) (restrictScalarsSymmAddEquiv_smul c M)
        (((resIndAdjunctionTransport a c h adj').unit.app M).hom x) =
      (adj'.unit.app ((ModuleCat.restrictScalars.{max u w} c.symm.toRingHom).obj M)).hom
        (restrictScalarsSymmAddEquiv c M x) := by
  change indResTransport a c h (restrictScalarsSymmAddEquiv c M)
      (restrictScalarsSymmAddEquiv_smul c M)
      (((functorTransportIso a c h).hom.app ((resFunctor φ).obj M)).hom
        (Ind.map ((ModuleCat.restrictScalars a.symm.toRingHom).map
            ((resFunctorTransportIso a c h).hom.app M)).hom
          (Ind.map ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv a).toAdjunction.unit.app
              ((resFunctor φ').obj ((ModuleCat.restrictScalars c.symm.toRingHom).obj M))).hom
            ((adj'.unit.app ((ModuleCat.restrictScalars c.symm.toRingHom).obj M)).hom
              (restrictScalarsSymmAddEquiv c M x))))) = _
  generalize (adj'.unit.app ((ModuleCat.restrictScalars c.symm.toRingHom).obj M)).hom
    (restrictScalarsSymmAddEquiv c M x) = w
  induction w using Ind.induction_on with
  | zero => erw [map_zero]; rfl
  | tmul z n =>
    have hz : (⟨c (c.symm z.1), by rw [c.apply_symm_apply]; exact z.2⟩ : Corner φ') = z :=
      Subtype.ext (c.apply_symm_apply z.1)
    exact congrArg (fun z' => Ind.tmul z' n) hz
  | add s t hs ht => erw [map_add, map_add, map_add, map_add] at ⊢; erw [hs, ht]; rfl

end Categorification.InductionAlong
