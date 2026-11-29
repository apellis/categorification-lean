/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Objects of the derived category with homology in one degree

An object `X` of the derived category of an abelian category whose homology vanishes outside
degree `m` lies in the heart of the canonical t-structure shifted by `m`, so it is the single
complex on `Hᵐ(X)` in degree `m` (`Categorification.isoSingleOfHomology`), i.e. the shift by
`-m` of the single complex in degree `0` (`Categorification.isoShiftSingleOfHomology`).

This is the step "`X` has cohomology `k` in one degree, so `X ≅ k[n]`" used to compare the
S-move of the vacuum with `T^λ_∅` in B. Webster, *Knot invariants and higher representation
theory*, arXiv:1309.3796v3, proof of Proposition 7.22 (c).

## Main definitions

* `Categorification.isoSingleOfHomology`: `X ≅ Hᵐ(X)` in degree `m`.
* `Categorification.isoShiftSingleOfHomology`: `X ≅ (M in degree 0)⟦-m⟧` for `Hᵐ(X) ≅ M`.
* `Categorification.shiftIsoSingleOfHomology`: `X⟦m⟧ ≅ M` in degree `0`.
-/

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **An object with homology in one degree is a single complex**: if the homology of `X`
vanishes outside degree `m`, then `X` is isomorphic to `Hᵐ(X)` placed in degree `m` (the heart
of the canonical t-structure,
`DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE`). -/
def isoSingleOfHomology (X : DerivedCategory C) (m : ℤ)
    (hX : ∀ i, i ≠ m → IsZero ((homologyFunctor C i).obj X)) :
    X ≅ (singleFunctor C m).obj ((homologyFunctor C m).obj X) :=
  haveI : X.IsGE m := (X.isGE_iff m).2 fun i hi => hX i hi.ne
  haveI : X.IsLE m := (X.isLE_iff m).2 fun i hi => hX i hi.ne'
  let h := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE m
  let e : X ≅ (singleFunctor C m).obj h.choose := h.choose_spec.some
  e ≪≫ (singleFunctor C m).mapIso
    ((singleFunctorCompHomologyFunctorIso C m).symm.app h.choose ≪≫
      (homologyFunctor C m).mapIso e.symm)

/-- **An object with homology `M` in degree `m` only is `M[-m]`**: if the homology of `X`
vanishes outside degree `m` and `Hᵐ(X) ≅ M`, then `X ≅ (M in degree 0)⟦-m⟧`. -/
def isoShiftSingleOfHomology (X : DerivedCategory C) (m : ℤ)
    (hX : ∀ i, i ≠ m → IsZero ((homologyFunctor C i).obj X)) {M : C}
    (e : (homologyFunctor C m).obj X ≅ M) :
    X ≅ ((singleFunctor C 0).obj M)⟦-m⟧ :=
  isoSingleOfHomology X m hX ≪≫ (singleFunctor C m).mapIso e ≪≫
    ((singleFunctors C).shiftIso (-m) m 0 (by omega)).symm.app M

/-- **Shifting an object with homology `M` in degree `m` only by `m` gives `M` in degree `0`.** -/
def shiftIsoSingleOfHomology (X : DerivedCategory C) (m : ℤ)
    (hX : ∀ i, i ≠ m → IsZero ((homologyFunctor C i).obj X)) {M : C}
    (e : (homologyFunctor C m).obj X ≅ M) :
    X⟦m⟧ ≅ (singleFunctor C 0).obj M :=
  (shiftFunctor (DerivedCategory C) m).mapIso (isoSingleOfHomology X m hX ≪≫
      (singleFunctor C m).mapIso e) ≪≫
    ((singleFunctors C).shiftIso m 0 m (by omega)).app M

end Categorification
