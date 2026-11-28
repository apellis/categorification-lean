/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.GradedBraidRowClass
import Categorification.WeightedKLR.RedStrands.RouquierDeltaInjective

set_option backward.isDefEq.respectTransparency false

/-!
# Classes of standard modules in the Grothendieck group

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Definition 5.1 and Proposition 5.6: `η([S^κ_i]) = s^κ_i`.

Here `K₀(T^λ)` is the Grothendieck group of finitely generated graded projective right
`T^λ`-modules (Webster's convention, §1), and `η : K₀(T^λ) → V^ℤ_λ` is the isomorphism of
Theorem 4.38 (`rightTensorModuleEquiv`). A standard module `S^κ_i` with `κ(1) = 0` is the right
standard module at the row loading of the words `u_1, …, u_ℓ`, where `u_j` lists the black strands
between the `j`-th and the `(j+1)`-st red strand (`rightRowStandard`), and
`s^κ_i = F_{u_1} v_{λ_1} ⊗ ⋯ ⊗ F_{u_ℓ} v_{λ_ℓ}` (`wordTensor`). For Rouquier parameters over a
field, `S^κ_i` has a finite graded projective resolution `P_•` (Corollary 5.24), so its class
`[S^κ_i] = Σ (-1)^j [P_j]` is defined, and it does not depend on the resolution.

## Main results

* `Stendhal.FirstWeight.exists_resolution_rightRowStandard_of_rouquier` : every standard module
  has a finite graded projective resolution.
* `Stendhal.FirstWeight.eta_standardClass` : **Proposition 5.6**, for every finite graded
  projective resolution `P_•` of `S^κ_i`, `η(Σ (-1)^j [P_j]) = s^κ_i`.
* `Stendhal.FirstWeight.standardClass_eq_of_resolution` : the class is independent of the
  resolution.

When `κ(1) > 0` (black strands left of every red strand) the module is zero in `T^λ`; Webster
works with `κ(1) = 0` when he regards `S^κ_i` as a `T^λ`-module (after Definition 5.1).
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open KLR KLRAlgebra KLGamma Categorification.Graded QuantumGroup QuantumGroup.UDot
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open scoped RatFunc

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
local notation "LP" => LaurentPolynomial ℤ

variable {I : Type} {k : Type} {Y : Type*} [DecidableEq I] [Field k] [AddCommGroup Y] [Finite I]
    {Q : I → I → MvPolynomial (Fin 2) k} (C : CartanDatum I) (hQ : IsRouquierQ C Q)
    {R : C.toLusztig.RootDatum Y} (hR : R.IsXRegular) {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ)
    (wt : Fin ℓ → Dom R) (hwt : ∀ r i, (Λ r i : ℤ) = (wt r).1 (R.coroot i))

local notation "G" => stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2)
  (dotDegree C hQ)
local notation "Kr" => rightTensorProjectiveGroup C hQ Λ
local notation "η'" => rightTensorModuleEquiv C hQ hR Λ wt hwt

/- Finiteness of `T^λ` in each red order and black content is an instance argument, as in
`GradedBraidClassMap`: it holds for every Rouquier `Q` over a field (`tensorProductAlgebra_finite`),
so it is not a hypothesis on the data (see the non-vacuity examples). -/
variable [∀ (Ω : Fin ℓ → I →₀ ℕ) (ν : Multiset I), Module.Finite k (TensorProductAlgebra k Q Ω ν)]

/-- The class in `K₀` of a list of graded projectives, alternating in sign. -/
abbrev resolutionClass (ν : Multiset I) (Ps : List (GProj (oppositeGrade (tensorProductGrade G ν)))) :
    DirectSum (Multiset I) Kr :=
  altSum (Ps.map fun P => DirectSum.lof LP _ Kr ν (K0.of P))

omit [Finite I] in
/-- **Corollary 5.24 for right standard modules** (Webster, arXiv:1309.3796v3): for Rouquier
parameters over a field, the standard module at the row loading of `u` has a finite graded
projective resolution. -/
theorem exists_resolution_rightRowStandard_of_rouquier (u : Fin ℓ → List I) :
    ∃ Ps : List (GProj (oppositeGrade (tensorProductGrade G (blockContent u)))),
      Nonempty (GFin.Resolution (rightRowStandard C hQ Λ u) (Ps.map GProj.toGFin)) :=
  exists_resolution_rightRowStandard C hQ Λ
    (fun _ Λ' => allFiniteDeltaInjective_of_isRouquierQ hQ hQ.klrSymm Λ') u

/-- **Proposition 5.6** (Webster, arXiv:1309.3796v3): `η([S^κ_i]) = s^κ_i`. For every finite graded
projective resolution `P_•` of the standard module at the row loading of `u`,
`η(Σ (-1)^j [P_j]) = F_{u_1} v_{λ_1} ⊗ ⋯ ⊗ F_{u_ℓ} v_{λ_ℓ}`. Rouquier parameters over a field;
such resolutions exist by `exists_resolution_rightRowStandard_of_rouquier`. -/
theorem eta_standardClass (u : Fin ℓ → List I)
    {Ps : List (GProj (oppositeGrade (tensorProductGrade G (blockContent u))))}
    (r : GFin.Resolution (rightRowStandard C hQ Λ u) (Ps.map GProj.toGFin)) :
    (η' (resolutionClass C hQ Λ (blockContent u) Ps) : TensorSpace wt) = wordTensor C wt u :=
  eta_altSum_rightRowStandard C hQ hR Λ wt hwt u r

include hR wt hwt in
/-- The class of a standard module in `K₀` does not depend on the resolution used to define it. -/
theorem standardClass_eq_of_resolution (u : Fin ℓ → List I)
    {Ps Ps' : List (GProj (oppositeGrade (tensorProductGrade G (blockContent u))))}
    (r : GFin.Resolution (rightRowStandard C hQ Λ u) (Ps.map GProj.toGFin))
    (r' : GFin.Resolution (rightRowStandard C hQ Λ u) (Ps'.map GProj.toGFin)) :
    resolutionClass C hQ Λ (blockContent u) Ps = resolutionClass C hQ Λ (blockContent u) Ps' := by
  apply (η').injective
  apply Subtype.ext
  rw [eta_standardClass C hQ hR Λ wt hwt u r, eta_standardClass C hQ hR Λ wt hwt u r']

end Categorification.Stendhal.FirstWeight
