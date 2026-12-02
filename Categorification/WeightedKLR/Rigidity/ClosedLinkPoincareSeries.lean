/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# The signed Poincaré series of a complex at the empty sequence

Webster, arXiv:1309.3796v3, Definition 4.8 and proof of Theorem 8.2, p. 84.
At the empty sequence, write a graded complex as its internal-degree slices. It has
finite-dimensional terms, vanishes in sufficiently high cohomological degrees, and
has a uniform lower bound on the sum of the internal and cohomological degrees.
Its cohomology has finite total dimension along each row and each column. The signed
Poincaré series is a Laurent series in the negative cohomological degree with Laurent
polynomial coefficients in the internal degree.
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

/-- The bounds for Webster's category at the empty sequence. The degrees of the second
condition are integer units of `1/D`. -/
structure IsUpwardBounded (C : GradedCochainComplex k) : Prop where
  finitePiece : ∀ i j, Module.Finite k ((C j).X i)
  finiteWeights : ∀ i, {j | ¬ IsZero ((C j).X i)}.Finite
  upperBound : ∃ b : ℤ, ∀ i j, b < i → IsZero ((C j).X i)
  diagonalBound : ∃ c : ℤ, ∀ i j, j + i < c → IsZero ((C j).X i)

variable {C : GradedCochainComplex k}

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

end GradedCochainComplex
end Categorification.Stendhal
