/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.CategoryTheory.PiAbelian
import Categorification.KLR.CyclotomicAction.GlobalFamily
import Categorification.KLR.CyclotomicAction.GlobalMixed
import Categorification.TensorProductCategorification.CategoricalAction
import Categorification.TensorProductCategorification.PowerDatum
import Categorification.TwoRep.LinFunBiproduct

/-!
# The cyclotomic categorical action of `g^{⊕n}`

Losev–Webster (arXiv:1303.1336v3, §3.2, axiom TPC2) ask for a categorical action of `g^{⊕n}` on
the associated graded category of a tensor product categorification; for Webster's `T^λ`
(arXiv:1309.3796v3, Corollary 5.27) it is the cyclotomic action of the factors
`R^{λ_1} ⊗ ⋯ ⊗ R^{λ_n}` of the strata (Proposition 5.26).

This file constructs a categorical action of `g^{⊕n}` in the sense of `CategoricalAction`
(`powerCyclotomicAction`): the cyclotomic categorical action of the Cartan datum of `g^{⊕n}`
(`CartanDatum.power`), with the KLR polynomials `powerQ Q n` (so strands of different copies
cross freely), the cyclotomic polynomials `a_j` of copy `j` on the colours `(j, i)`, and the
highest weight `(Λ_j)_j`.

Its block of a multiset `β` of colours `Fin n × I` is the cyclotomic KLR algebra `R^Λ(β)` of
`g^{⊕n}`. Writing `β_j` for the part of `β` in copy `j`, this algebra is Morita equivalent to
`R^{Λ_1}(β_1) ⊗ ⋯ ⊗ R^{Λ_n}(β_n)` through the idempotent of the sequences listing the colours
of copy `1` first, then copy `2`, and so on; under this equivalence induction and restriction
along a colour `(j, i)` are those of the factor `j`. The Morita equivalence is not part of this
file.

The construction is generic:

* `RouqFamily.preservesFiniteLimits_E` and its variants: in any Rouquier family in
  `LinearCat k`, `E_i` and `F_i` are exact, since `E_i ⊣ F_i` and Brundan's left adjunction
  `F_i ⊣ E_i` (`RouqFamily.adjL`) make each of them a left and a right adjoint.
* `CategoricalAction.ofRouqFamily`: a Rouquier family with abelian weight spaces, the mixed
  KLR relations and Brundan's mixed inversion is a categorical action.
* `CyclotomicAction.cyclotomicCategoricalAction`: the weight-indexed cyclotomic Rouquier family
  (Kang–Kashiwara, arXiv:1102.4677v4, §4.2 and Theorem 5.2) over a field is a categorical
  action.
* `powerCyclotomicAction`: its instance for `g^{⊕n}`; the Kang–Kashiwara hypotheses for the
  power datum follow from those for `g` (`klrSymm_powerQ`, `powerQ_lead`, `powerQ_deg`,
  `powerCyc_natDegree`).

## Main definitions

* `CategoricalAction.ofRouqFamily`
* `KLR.CyclotomicAction.cyclotomicCategoricalAction`
* `powerCyc`, `powerCyclotomicAction`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Categorification.TwoRep

open QuantumGroup UDot

universe w v u u₁

variable {k : Type w} [CommRing k] {I : Type*} {C : CartanDatum I} {X Y : Type u₁}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  (S : RouqFamily (B := LinearCat.{w, v, u} k) RD)

namespace RouqFamily

/-- `E_i` is left exact: it is right adjoint to `F_i` (Brundan's left adjunction). -/
theorem preservesFiniteLimits_E (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteLimits (S.E i h).obj :=
  have : PreservesLimitsOfSize.{0, 0} (S.E i h).obj :=
    (LinearCat.toAdjunction (S.adjL i h)).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- `E_i` is right exact: it is left adjoint to `F_i`. -/
theorem preservesFiniteColimits_E (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteColimits (S.E i h).obj :=
  have : PreservesColimitsOfSize.{0, 0} (S.E i h).obj :=
    (LinearCat.toAdjunction (S.adj i h)).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- `F_i` is left exact: it is right adjoint to `E_i`. -/
theorem preservesFiniteLimits_F (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteLimits (S.F i h).obj :=
  have : PreservesLimitsOfSize.{0, 0} (S.F i h).obj :=
    (LinearCat.toAdjunction (S.adj i h)).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- `F_i` is right exact: it is left adjoint to `E_i` (Brundan's left adjunction). -/
theorem preservesFiniteColimits_F (i : I) {x y : X} (h : x + RD.iX i = y) :
    PreservesFiniteColimits (S.F i h).obj :=
  have : PreservesColimitsOfSize.{0, 0} (S.F i h).obj :=
    (LinearCat.toAdjunction (S.adjL i h)).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

end RouqFamily

end Categorification.TwoRep

namespace Categorification.TensorProductCategorification

open QuantumGroup UDot TwoRep

universe w v u u₁

variable {k : Type w} [Field k] {I : Type*} {C : CartanDatum I} {X Y : Type u₁}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}

/-- **A Rouquier family is a categorical action** (Losev–Webster, arXiv:1303.1336v3, §3.1) once
its weight spaces are abelian and it satisfies the mixed KLR relations for `Q` and Brundan's
mixed inversion: exactness of `E_i` and `F_i` is automatic
(`TwoRep.RouqFamily.preservesFiniteLimits_E` and its variants). -/
def CategoricalAction.ofRouqFamily {Q : I → I → MvPolynomial (Fin 2) k}
    (S : RouqFamily (B := LinearCat.{w, v, u} k) RD) (hab : ∀ x, IsAbelianCat (S.obj x))
    (hup : RouqUpKLR S Q) (hmix : BrundanMixedInversion S) :
    CategoricalAction.{w, v, u} k RD Q where
  fam := S
  isAbelian := hab
  upKLR := hup
  mixedInversion := hmix
  preservesFiniteLimits_E i _ _ h := S.preservesFiniteLimits_E i h
  preservesFiniteColimits_E i _ _ h := S.preservesFiniteColimits_E i h
  preservesFiniteLimits_F i _ _ h := S.preservesFiniteLimits_F i h
  preservesFiniteColimits_F i _ _ h := S.preservesFiniteColimits_F i h

@[simp] theorem CategoricalAction.ofRouqFamily_fam {Q : I → I → MvPolynomial (Fin 2) k}
    (S : RouqFamily (B := LinearCat.{w, v, u} k) RD) (hab : ∀ x, IsAbelianCat (S.obj x))
    (hup : RouqUpKLR S Q) (hmix : BrundanMixedInversion S) :
    (CategoricalAction.ofRouqFamily S hab hup hmix).fam = S :=
  rfl

end Categorification.TensorProductCategorification

namespace Categorification.KLR.CyclotomicAction

open QuantumGroup UDot TwoRep TensorProductCategorification

universe u v w u₁

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]

/-- The cyclotomic weight spaces are abelian for their given preadditive structure: a product
of module categories is abelian. -/
theorem weightSpace_isAbelianCat (RD : WeightDatum C X Y) (Λ : X) (x : X) :
    IsAbelianCat (weightSpace.{u, v, w} Q a RD Λ x) where
  hasFiniteProducts := CategoryTheory.Pi.hasFiniteProducts
  hasKernels := CategoryTheory.Pi.hasKernels
  hasCokernels := CategoryTheory.Pi.hasCokernels
  isIso_coimageImageComparison f := CategoryTheory.Pi.isIso_coimageImageComparison f

variable (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  (RD : WeightDatum C X Y) (Λ : X)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

/-- **The cyclotomic categorical action** (Kang–Kashiwara, arXiv:1102.4677v4, §4.2 and
Theorem 5.2; Losev–Webster, arXiv:1303.1336v3, §3.1): the weight-indexed cyclotomic Rouquier
family `cyclotomicFamily` over a field, with its mixed KLR relations for `Q` and Brundan's mixed
inversion. The hypotheses are those of `cyclotomicFamily`. -/
def cyclotomicCategoricalAction :
    CategoricalAction.{v, max (max u v) w, max (max u v) w + 1} k RD Q :=
  CategoricalAction.ofRouqFamily (cyclotomicFamily.{u, v, w} hQ hlead ha RD Λ hΛ hdeg)
    (weightSpace_isAbelianCat RD Λ) (cyclotomicFamily_upKLR hQ hlead ha RD Λ hΛ hdeg)
    (cyclotomicFamily_mixedInversion RD Λ hQ hlead ha hΛ hdeg)

theorem cyclotomicCategoricalAction_fam :
    (cyclotomicCategoricalAction.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).fam =
      cyclotomicFamily hQ hlead ha RD Λ hΛ hdeg :=
  rfl

end Categorification.KLR.CyclotomicAction

namespace Categorification.TensorProductCategorification

open QuantumGroup UDot TwoRep KLR KLR.CyclotomicAction

universe u v w u₁

variable {I : Type u} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {C : CartanDatum I} {X Y : Type u₁}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y} {n : ℕ}

/-! ### The Kang–Kashiwara hypotheses for `g^{⊕n}` -/

/-- The pairing of `g^{⊕n}` with a coweight supported in copy `j`. -/
theorem power_pair_single (RD : WeightDatum C X Y) (n : ℕ) (j : Fin n) (y : Y) (x : Fin n → X) :
    (RD.power n).pair (Pi.single j y : Fin n → Y) x = RD.pair y (x j) := by
  change ∑ m, RD.pair ((Pi.single j y : Fin n → Y) m) (x m) = _
  rw [Finset.sum_eq_single j (fun m _ hm => by rw [Pi.single_eq_of_ne hm, map_zero,
    AddMonoidHom.zero_apply]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]

/-- The simple coroot `(j, i)` of `g^{⊕n}` is `i_Y` in the `j`-th factor. -/
@[simp] theorem power_iY (RD : WeightDatum C X Y) (n : ℕ) (c : Fin n × I) :
    (RD.power n).iY c = Pi.single c.1 (RD.iY c.2) :=
  rfl

/-- The Cartan pairing of `g^{⊕n}`: that of `g` within a copy, `0` across copies. -/
theorem power_pair_iY_iX (RD : WeightDatum C X Y) (n : ℕ) (c d : Fin n × I) :
    (RD.power n).pair ((RD.power n).iY c) ((RD.power n).iX d) =
      if c.1 = d.1 then RD.pair (RD.iY c.2) (RD.iX d.2) else 0 := by
  rw [power_iY, power_pair_single, UDot.WeightDatum.power_iX]
  by_cases h : c.1 = d.1
  · rw [ite_eq_left h, h, Pi.single_eq_same]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h, map_zero]

/-- Within a copy the KLR polynomials of `g^{⊕n}` are those of `g`. -/
theorem powerQ_of_eq (Q : I → I → MvPolynomial (Fin 2) k) {c d : Fin n × I} (h : c.1 = d.1) :
    powerQ Q n c d = Q c.2 d.2 :=
  ite_eq_left h

/-- Across copies the KLR polynomials of `g^{⊕n}` are `1`. -/
theorem powerQ_of_ne (Q : I → I → MvPolynomial (Fin 2) k) {c d : Fin n × I} (h : c.1 ≠ d.1) :
    powerQ Q n c d = 1 :=
  ite_eq_right h

/-- The KLR polynomials of `g^{⊕n}` are symmetric when those of `g` are. -/
theorem klrSymm_powerQ (hQ : KLRSymm Q) : KLRSymm (powerQ Q n) := by
  intro c d hcd
  by_cases h : c.1 = d.1
  · rw [powerQ_of_eq Q h.symm, powerQ_of_eq Q h]
    exact hQ _ _ fun h2 => hcd (Prod.ext h h2)
  · rw [powerQ_of_ne Q (Ne.symm h), powerQ_of_ne Q h, map_one]

/-- The leading coefficients of the KLR polynomials of `g^{⊕n}` in the second variable are unit
constants when those of `g` are. -/
theorem powerQ_lead
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c) :
    ∀ c d : Fin n × I, c ≠ d →
      ∃ e : k, IsUnit e ∧ (polyInY (powerQ Q n c d)).leadingCoeff = Polynomial.C e := by
  intro c d hcd
  by_cases h : c.1 = d.1
  · rw [powerQ_of_eq Q h]
    exact hlead _ _ fun h2 => hcd (Prod.ext h h2)
  · refine ⟨1, isUnit_one, ?_⟩
    rw [powerQ_of_ne Q h, polyInY, map_one, Polynomial.leadingCoeff_one, map_one]

/-- The degrees of the KLR polynomials of `g^{⊕n}` in the second variable are
`-⟨h_c, α_d⟩` when those of `g` are: across copies both sides vanish. -/
theorem powerQ_deg
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j)) :
    ∀ c d : Fin n × I, d ≠ c → ((polyInY (powerQ Q n d c)).natDegree : ℤ) =
      -(RD.power n).pair ((RD.power n).iY c) ((RD.power n).iX d) := by
  intro c d hdc
  rw [power_pair_iY_iX]
  by_cases h : c.1 = d.1
  · rw [ite_eq_left h, powerQ_of_eq Q h.symm]
    exact hdeg _ _ fun h2 => hdc (Prod.ext h.symm h2)
  · rw [ite_eq_right h, powerQ_of_ne Q (Ne.symm h), polyInY, map_one, Polynomial.natDegree_one]
    rfl

/-- The cyclotomic polynomials of `g^{⊕n}`: those of copy `j` on the colours `(j, i)`. -/
def powerCyc (a : Fin n → I → Polynomial k) : Fin n × I → Polynomial k := fun c => a c.1 c.2

/-- The degrees of the cyclotomic polynomials of `g^{⊕n}` are the pairings with the highest
weight `(Λ_j)_j` when those of each copy are. -/
theorem powerCyc_natDegree {a : Fin n → I → Polynomial k} {Λ : Fin n → X}
    (hΛ : ∀ j i, ((a j i).natDegree : ℤ) = RD.pair (RD.iY i) (Λ j)) (c : Fin n × I) :
    ((powerCyc a c).natDegree : ℤ) = (RD.power n).pair ((RD.power n).iY c) Λ := by
  rw [power_iY, power_pair_single]
  exact hΛ c.1 c.2

variable [DecidableEq I] (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  {a : Fin n → I → Polynomial k} (ha : ∀ j i, (a j i).Monic) (Λ : Fin n → X)
  (hΛ : ∀ j i, ((a j i).natDegree : ℤ) = RD.pair (RD.iY i) (Λ j))

/-- **The cyclotomic categorical action of `g^{⊕n}`** (Losev–Webster, arXiv:1303.1336v3, §3.2,
TPC2; Webster, arXiv:1309.3796v3, Corollary 5.27): the cyclotomic categorical action of the
Cartan datum `C.power n` for the KLR polynomials `powerQ Q n`, the cyclotomic polynomials
`powerCyc a` and the highest weight `Λ`. Its block of a multiset `β` of colours is the
cyclotomic KLR algebra `R^Λ(β)` of `g^{⊕n}`, Morita equivalent to the tensor product of the
cyclotomic KLR algebras `R^{Λ_j}(β_j)` of the copies (see the module docstring). The
hypotheses are those of `cyclotomicFamily` for each copy. -/
def powerCyclotomicAction :
    CategoricalAction.{v, max (max u v) w, max (max u v) w + 1} k (RD.power n) (powerQ Q n) :=
  cyclotomicCategoricalAction.{u, v, w} (klrSymm_powerQ hQ) (powerQ_lead hlead)
    (fun c => ha c.1 c.2) (RD.power n) Λ (powerCyc_natDegree hΛ) (powerQ_deg hdeg)

theorem powerCyclotomicAction_fam :
    (powerCyclotomicAction.{u, v, w} hQ hlead hdeg ha Λ hΛ).fam =
      cyclotomicFamily (klrSymm_powerQ hQ) (powerQ_lead hlead) (fun c => ha c.1 c.2)
        (RD.power n) Λ (powerCyc_natDegree hΛ) (powerQ_deg hdeg) :=
  rfl

/-- The weight space of `powerCyclotomicAction` at `μ` is the product, over the multisets `β`
of colours of `g^{⊕n}` of weight `μ`, of the module categories of the cyclotomic KLR algebras
`R^Λ(β)` of `g^{⊕n}`. -/
theorem powerCyclotomicAction_obj (μ : Fin n → X) :
    (powerCyclotomicAction.{u, v, w} hQ hlead hdeg ha Λ hΛ).fam.obj μ =
      weightSpace.{u, v, w} (powerQ Q n) (powerCyc a) (RD.power n) Λ μ :=
  rfl

end Categorification.TensorProductCategorification
