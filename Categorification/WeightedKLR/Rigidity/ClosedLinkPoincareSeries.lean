/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DiagramWeightScalarHom
import DG.Homotopy.HomologyFunctor
import Mathlib

/-!
# The signed Poincaré series of a complex at the empty sequence

Webster, arXiv:1309.3796v3, Definition 4.8 and proof of Theorem 8.2 in §8.1.
At the empty sequence, write a graded complex as its internal-degree slices. It has
finite-dimensional terms, vanishes in sufficiently high cohomological degrees, and
has a uniform lower bound on the sum of the internal and cohomological degrees.
Its cohomology has finite total dimension along each row and each column. The signed
Poincaré series is a Laurent series in the negative cohomological degree with Laurent
polynomial coefficients in the internal degree.

For a dg module over the scalar weight category, the slice is the underlying
cochain complex of its value at the given weight. The signed series is invariant
under quasi-isomorphisms between representatives satisfying these bounds.
-/

noncomputable section

namespace Categorification.Stendhal
open CategoryTheory CategoryTheory.Limits DirectSum Function
open scoped DirectSum

universe u

variable {k : Type u} [Field k]

/-- A complex of graded vector spaces, specified by its internal-degree slices. -/
abbrev GradedCochainComplex (k : Type u) [Field k] :=
  ℤ → CochainComplex (ModuleCat.{u} k) ℤ

namespace GradedCochainComplex

/-- Sufficient bounds for the empty-sequence finiteness argument. For internal degrees measured
in units of `1/D`, use `IsUpwardBounded.ofScaledDiagonal` to pass from Webster's bounds. -/
structure IsUpwardBounded (C : GradedCochainComplex k) : Prop where
  finitePiece : ∀ i j, Module.Finite k ((C j).X i)
  finiteWeights : ∀ i, {j | ¬ IsZero ((C j).X i)}.Finite
  upperBound : ∃ b : ℤ, ∀ i j, b < i → IsZero ((C j).X i)
  diagonalBound : ∃ c : ℤ, ∀ i j, j + i < c → IsZero ((C j).X i)

variable {C : GradedCochainComplex k}

/-- Webster's lower bound on `i + j/D` gives the integral diagonal bound used for
Theorem 8.2 (arXiv:1309.3796v3, Definition 4.8 and §8.1). -/
theorem IsUpwardBounded.ofScaledDiagonal (D : ℤ) (hD : 1 ≤ D)
    (finitePiece : ∀ i j, Module.Finite k ((C j).X i))
    (finiteWeights : ∀ i, {j | ¬ IsZero ((C j).X i)}.Finite)
    (upperBound : ∃ b : ℤ, ∀ i j, b < i → IsZero ((C j).X i))
    (diagonalBound : ∃ c : ℤ, ∀ i j, D * i + j < c → IsZero ((C j).X i)) :
    IsUpwardBounded C := by
  obtain ⟨b, hb⟩ := upperBound
  obtain ⟨c, hc⟩ := diagonalBound
  refine ⟨finitePiece, finiteWeights, ⟨b, hb⟩, ⟨c - (D - 1) * b, ?_⟩⟩
  intro i j hij
  by_cases hi : b < i
  · exact hb i j hi
  · apply hc i j
    calc
      D * i + j = (D - 1) * i + (j + i) := by ring
      _ ≤ (D - 1) * b + (j + i) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (le_of_not_gt hi) (sub_nonneg.mpr hD)) _
      _ < c := by omega

private theorem homologyIsZero (i j : ℤ) (h : IsZero ((C j).X i)) :
    IsZero ((C j).homology i) :=
  ((C j).sc i).isZero_homology_of_isZero_X₂ h

private theorem IsUpwardBounded.finiteHomologyPiece (h : IsUpwardBounded C) (i j : ℤ) :
    Module.Finite k ((C j).homology i) := by
  let S := (C j).sc i
  change Module.Finite k S.homology
  have : Module.Finite k S.X₂ := h.finitePiece i j
  have : Module.Finite k S.moduleCatLeftHomologyData.H := by
    change Module.Finite k (S.g.hom.ker ⧸ S.moduleCatToCycles.range)
    infer_instance
  exact Module.Finite.of_surjective S.moduleCatHomologyIso.inv.hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

private theorem finite_directSum_of_finite_nontrivial {V : ℤ → Type u}
    [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)] [∀ a, Module.Finite k (V a)]
    (hs : {a | Nontrivial (V a)}.Finite) : Module.Finite k (⨁ a, V a) := by
  classical
  let s : Set ℤ := {a | Nontrivial (V a)}
  let : Finite s := hs
  let f : (⨁ a : s, V a) →ₗ[k] (⨁ a, V a) :=
    DirectSum.toModule k s _ (fun a => DirectSum.lof k ℤ V a)
  apply Module.Finite.of_surjective f
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | of a v =>
    by_cases ha : a ∈ s
    · exact ⟨DirectSum.lof k s (fun p => V p) ⟨a, ha⟩ v, DirectSum.toModule_lof ..⟩
    · have : Subsingleton (V a) := not_nontrivial_iff_subsingleton.1 ha
      rw [Subsingleton.elim v 0, map_zero]
      exact ⟨0, map_zero _⟩

/-- **Webster, Theorem 8.2, finiteness from the bounds at the empty sequence**
(arXiv:1309.3796v3). The first direct sum is over internal degrees at fixed cohomological
degree. The second is over cohomological degrees at fixed internal degree. -/
theorem IsUpwardBounded.finiteHomology (h : IsUpwardBounded C) :
    (∀ i, Module.Finite k (⨁ j, (C j).homology i)) ∧
      (∀ j, Module.Finite k (⨁ i, (C j).homology i)) := by
  have (i j : ℤ) := h.finiteHomologyPiece i j
  constructor
  · intro i
    refine finite_directSum_of_finite_nontrivial ((h.finiteWeights i).subset ?_)
    intro j hj hjz
    exact (not_nontrivial_iff_subsingleton.2
      (ModuleCat.subsingleton_of_isZero (homologyIsZero i j hjz))) hj
  · intro j
    obtain ⟨b, hb⟩ := h.upperBound
    obtain ⟨c, hc⟩ := h.diagonalBound
    refine finite_directSum_of_finite_nontrivial ((Set.finite_Icc (a := c - j) (b := b)).subset ?_)
    intro i hi
    have hnz (hz : IsZero ((C j).X i)) : False :=
      (not_nontrivial_iff_subsingleton.2
        (ModuleCat.subsingleton_of_isZero (homologyIsZero i j hz))) hi
    exact ⟨by by_contra! hij; exact hnz (hc i j (by omega)),
      by by_contra! hib; exact hnz (hb i j hib)⟩

/-- The graded dimension of the cohomology in degree `i`, as a Laurent polynomial
in the internal degree. -/
def IsUpwardBounded.homologyDimension (h : IsUpwardBounded C) (i : ℤ) : LaurentPolynomial ℤ :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite (fun j => (Module.finrank k ((C j).homology i) : ℤ)) <|
    (h.finiteWeights i).subset fun j hj hjz => hj <| by
      have := ModuleCat.subsingleton_of_isZero (homologyIsZero i j hjz)
      change (Module.finrank k ((C j).homology i) : ℤ) = 0
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

@[simp] theorem IsUpwardBounded.homologyDimension_coeff (h : IsUpwardBounded C) (i j : ℤ) :
    (h.homologyDimension i).coeff j = Module.finrank k ((C j).homology i) := rfl

/-- **Webster, Theorem 8.2, signed Poincaré series** (arXiv:1309.3796v3).
The coefficient of `t^n` is the graded dimension of `H⁻ⁿ`, multiplied by `(-1)^n`.
The upper cohomological bound gives lower-bounded Laurent support. -/
def IsUpwardBounded.signedPoincareSeries (h : IsUpwardBounded C) :
    LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => ((-1 : ℤˣ) ^ n : ℤˣ).val • h.homologyDimension (-n)) <| by
    obtain ⟨b, hb⟩ := h.upperBound
    refine ⟨-b, fun n hn => ?_⟩
    by_contra! hnb
    have hz (j : ℤ) := homologyIsZero (-n) j (hb (-n) j (by omega))
    have hp : h.homologyDimension (-n) = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
      have := ModuleCat.subsingleton_of_isZero (hz j)
      change (h.homologyDimension (-n)).coeff j = 0
      rw [IsUpwardBounded.homologyDimension_coeff, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    exact hn (by simp [hp])

@[simp] theorem IsUpwardBounded.signedPoincareSeries_coeff
    (h : IsUpwardBounded C) (n : ℤ) :
    h.signedPoincareSeries.coeff n = ((-1 : ℤˣ) ^ n : ℤˣ).val • h.homologyDimension (-n) := rfl

open DG
open scoped DG.DegreeZero

local instance : InternalGrading k := scalarInternalGrading k
local instance : BigradedDGRing k := scalarBigradedDGRing k

/-- The underlying cochain complex of the scalar weight module in internal degree `j`. -/
def scalarWeightComplex (j : ℤ) :
    CatModule.{u} (WeightCategory k) ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  scalarWeightEval k ⟨j⟩ ⋙ DGModuleCat.forget k k

/-- The graded cochain complex of a dg representative at the empty sequence, obtained by
evaluating its scalar weight module at each internal degree. -/
abbrev ofScalarWeightModule (M : CatModule.{u} (WeightCategory k)) : GradedCochainComplex k :=
  fun j => (scalarWeightComplex j).obj M

/-- At internal degree `j`, the homology of the slice is naturally the `k`-linear dg
cohomology at weight `j`. -/
def scalarWeightComplexCohomologyIso (i j : ℤ) :
    scalarWeightComplex (k := k) j ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) i ≅
      scalarWeightEval k ⟨j⟩ ⋙ DGModuleCat.cohomologyFunctor k k i :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DGModuleCat.forgetCompHomologyFunctorIso k k i)

/-- A quasi-isomorphism of scalar weight modules induces a quasi-isomorphism on each
internal-degree slice. -/
theorem scalarWeightComplex_map_quasiIso {M N : CatModule.{u} (WeightCategory k)}
    (f : M ⟶ N) (hf : CatModule.IsQuasiIso f) (j : ℤ) :
    QuasiIso ((scalarWeightComplex j).map f) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((scalarWeightComplex j ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) i).map f)
  apply (NatIso.isIso_map_iff (scalarWeightComplexCohomologyIso i j) f).2
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hf ⟨j⟩ i

/-- The signed Poincaré series of Theorem 8.2 (Webster, arXiv:1309.3796v3) agrees for two
upward-bounded scalar weight modules connected by a quasi-isomorphism. -/
theorem signedPoincareSeries_eq_of_quasiIso {M N : CatModule.{u} (WeightCategory k)}
    (hM : IsUpwardBounded (ofScalarWeightModule M)) (hN : IsUpwardBounded (ofScalarWeightModule N))
    (f : M ⟶ N) (hf : CatModule.IsQuasiIso f) :
    hM.signedPoincareSeries = hN.signedPoincareSeries := by
  apply HahnSeries.ext
  funext n
  rw [hM.signedPoincareSeries_coeff, hN.signedPoincareSeries_coeff]
  congr 1
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [hM.homologyDimension_coeff, hN.homologyDimension_coeff]
  have : QuasiIso ((scalarWeightComplex j).map f) := scalarWeightComplex_map_quasiIso f hf j
  exact congrArg (fun m : ℕ => (m : ℤ)) (LinearEquiv.finrank_eq
    (isoOfQuasiIsoAt ((scalarWeightComplex j).map f) (-n)).toLinearEquiv)

end GradedCochainComplex
end Categorification.Stendhal
