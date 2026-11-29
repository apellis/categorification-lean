/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721CapMateEFBrundan
import Categorification.WeightedKLR.Rigidity.CupCapProp721PackagedAdjunctionEF
import Categorification.WeightedKLR.Rigidity.CupCapMidKLRAll

/-!
# Proposition 7.21 for `𝔈_i ⊣ 𝔉_i` without the module-level compatibility hypothesis

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Proposition 7.21 and Definition 7.18, with the adjunction `𝔈_i ⊣ 𝔉_i` of Theorem 4.31;
J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, Definition 1.2,
(1.14) and (1.18).

The compatibility `CupCap.CapEFMateCompatibleCases` of `K ∘ 𝔈_i ≅ 𝔈_i ∘ K` and
`K ∘ 𝔉_i ≅ 𝔉_i ∘ K` with the cups and caps of `𝔈_i ⊣ 𝔉_i` holds for both positions of the cap
(`CupCap.capEFMateCompatibleCases`): both units of `𝔈_i ⊣ 𝔉_i` are Brundan's leftward cups,
and the isomorphisms carry the units, counits, dots and crossings of `𝔉_i ⊣ 𝔈_i`
(`CupCap.capEFMateCompatible_of_brundan`). Hence the statements that took it as a hypothesis
hold without it.

## Main results

* `CupCap.capEFMateCompatibleCases`.
* `CupCap.capEDerivedIso_hom_mateEF_brundan`, `CupCap.capFRightAdjointIso_inv_eq_mate_brundan`,
  `CupCap.capFQuantumTraceShiftIso_inv_eq_mate_brundan`, `CupCap.prop721_adjunctionEF_brundan`:
  `CupCap.capEDerivedIso_hom_mateEF`, `CupCap.capFRightAdjointIso_inv_eq_mate`,
  `CupCap.capFQuantumTraceShiftIso_inv_eq_mate`, `CupCap.prop721_adjunctionEF` without `hEF`.

Route hypotheses (tracked): `hL`, `hQ`, `hκ`, `hP`, `hPL`, `hfin`, `hproj`, as for
`CupCap.capFDerivedIso`; `C`, `hRq : IsRouquierQ C Q` is Webster's setting for Theorem 4.31.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra MulOpposite InductionAlong DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]

variable (ν : Multiset I) (i : I)

set_option hygiene false in
local notation "νᵢ" => ((Singleton.singleton i : Multiset I) + ν)
set_option hygiene false in
local notation "TA" => TensorProductAlgebra k Q Λ ν
set_option hygiene false in
local notation "TAᵢ" => TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + ν)
set_option hygiene false in
local notation "TPp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀)
set_option hygiene false in
local notation "TPpᵢ" =>
  TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (((Singleton.singleton i : Multiset I) + ν) + ν₀)

variable (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hP : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q) (shift : ℤ)

/-- **`K ∘ 𝔈_i ≅ 𝔈_i ∘ K` and `K ∘ 𝔉_i ≅ 𝔉_i ∘ K` are compatible with the cups and caps of
`𝔈_i ⊣ 𝔉_i`, for both positions of the cap** (Webster, arXiv:1309.3796v3, §7.3, proof of
Proposition 7.21, with Theorem 4.31; Brundan, arXiv:1501.00350v1, Definition 1.2, (1.14),
(1.18)). Route hypotheses (tracked): `hL`, `hQ`, `hκ`, `hP`, `hPL`, `hfin`; `C`, `hRq`. -/
theorem capEFMateCompatibleCases :
    CapEFMateCompatibleCases (Λ := Λ) (hj := hj) ν i hL hQ hκ hP hPL hfin C hRq :=
  ⟨fun h => capEFMateCompatible_of_brundan C hRq hQ
      (D₁ := capAppendDataMid (hL := hL) νᵢ i (midKLRRel hκ hP hPL) (midKLRRel hκ hP hPL) hP
        hPL hκ hQ hfin h)
      (D₁' := capFDataMid (hL := hL) (ν := νᵢ) (i := i) (midKLRRel hκ hP hPL)
        (midKLRRel hκ hP hPL) hP hPL hκ h)
      (capFImageEquivMid_unitGen _ _ hP hPL hκ h) (capFImageEquivMid_unitGen _ _ hP hPL hκ h)
      (capFOrdIsoOfEqMid_dot _ _ hP hPL hκ h) (capFOrdIsoOfEqMid_dot _ _ hP hPL hκ h)
      (capFCompIsoOfEqMid_cross _ _ (midKLRRel hκ hP hPL) hP hPL hκ hQ h),
    fun h => capEFMateCompatible_of_brundan C hRq hQ
      (D₁ := capAppendDataTop (hL := hL) νᵢ i (midKLRRel hκ hP hPL) (midKLRRel hκ hP hPL) hP
        hPL hκ hQ hfin h)
      (D₁' := capFDataTop (hL := hL) (ν := νᵢ) (i := i) (midKLRRel hκ hP hPL)
        (midKLRRel hκ hP hPL) hP hPL hκ h)
      (capFImageEquivTop_unitGen _ _ hP hPL hκ h) (capFImageEquivTop_unitGen _ _ hP hPL hκ h)
      (capFOrdIsoOfEqTop_dot _ _ hP hPL hκ h) (capFOrdIsoOfEqTop_dot _ _ hP hPL hκ h)
      (capFCompIsoOfEqTop_cross _ _ (midKLRRel hκ hP hPL) hP hPL hκ hQ h)⟩

variable [DG.HasDerivedCategory.{0, 0} TAᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} TAᵢᵐᵒᵖ]
  [DG.HasDerivedCategory.{0, 0} TPpᵐᵒᵖ] [DG.HasDerivedCategory.{0, 0} TPpᵢᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} TAᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} TAᵢᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} TPpᵐᵒᵖ)]
  [HasDerivedCategory.{0} (ModuleCat.{0} TPpᵢᵐᵒᵖ)]

/-- **The mate of `𝕂 ⋙ 𝔈⁺_i ≅ 𝔈_i ⋙ 𝕂` along `𝔈_i ⊣ 𝔉_i` is the inverse of
`𝕂 ⋙ 𝔉⁺_i ≅ 𝔉_i ⋙ 𝕂`** (Webster, arXiv:1309.3796v3, §7.3, proof of Proposition 7.21, with
Theorem 4.31), for every `j ≤ ℓ`, on derived categories of dg modules.
Route hypotheses (tracked): `hL`, `hQ`, `hκ`, `hP`, `hPL`, `hfin`, `hproj`; `C`, `hRq`. -/
theorem capEDerivedIso_hom_mateEF_brundan :
    (mateEquiv (derivedBlackEFAdjunction (Λ := Λ) ν i C hRq)
      (derivedPlusEFAdjunction (Λc := Λc) (hj := hj) (ν₀ := ν₀) ν i C hRq)
      (TwoSquare.mk _ _ _ _
        (capEDerivedIso ν i hL hQ hκ hP hPL hfin hproj).hom)).natTrans =
      (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv :=
  capEDerivedIso_hom_mateEF hproj (capEFMateCompatibleCases ν i hL hQ hκ hP hPL hfin C hRq)

/-- **`𝔉⁺_i ⋙ RHom(K, -) ≅ RHom(K, -) ⋙ 𝔉_i` is the mate of `𝕂 ⋙ 𝔉⁺_i ≅ 𝔉_i ⋙ 𝕂`**
(Webster, arXiv:1309.3796v3, §7.3, proof of Proposition 7.21), for every `j ≤ ℓ`: the inverse
of `CupCap.capFRightAdjointIso` is the mate of the inverse of `CupCap.capFDerivedIso` along the
coevaluation adjunctions `𝕂 ⊣ RHom(K, -)`.
Route hypotheses (tracked): `hL`, `hQ`, `hκ`, `hP`, `hPL`, `hfin`, `hproj`; `C`, `hRq`. -/
theorem capFRightAdjointIso_inv_eq_mate_brundan :
    (capFRightAdjointIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv =
      (mateEquiv (coevaluationAdjunction k Q Λ Λc j hj ν ν₀ L)
        (coevaluationAdjunction k Q Λ Λc j hj νᵢ ν₀ L)
        (TwoSquare.mk _ _ _ _
          (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv)).natTrans :=
  capFRightAdjointIso_inv_eq_mate hproj
    (capEFMateCompatibleCases ν i hL hQ hκ hP hPL hfin C hRq)

/-- **`𝔉⁺_i ⋙ 𝕋 ≅ 𝕋 ⋙ 𝔉_i` through the mate of `𝕂 ⋙ 𝔉⁺_i ≅ 𝔉_i ⋙ 𝕂`** (Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.21 and Definition 7.18), for every `j ≤ ℓ` and
the quantum trace with homological shift `shift`.
Route hypotheses (tracked): `hL`, `hQ`, `hκ`, `hP`, `hPL`, `hfin`, `hproj`; `C`, `hRq`. -/
theorem capFQuantumTraceShiftIso_inv_eq_mate_brundan :
    letI := derivedBlackFAdjointCommShift (Λ := Λ) ν i C hRq
    (capFQuantumTraceShiftIso ν i C hRq hL hQ hκ hP hPL hfin hproj shift).inv =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (coevaluationRightAdjoint k Q Λ Λc j hj ν ν₀ L)
          ((derivedBlackF.{0} Q Λ i ν).commShiftIso shift).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (mateEquiv (coevaluationAdjunction k Q Λ Λc j hj ν ν₀ L)
          (coevaluationAdjunction k Q Λ Λc j hj νᵢ ν₀ L)
          (TwoSquare.mk _ _ _ _
            (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv)).natTrans
          (shiftFunctor _ shift) ≫ (Functor.associator _ _ _).hom :=
  capFQuantumTraceShiftIso_inv_eq_mate hproj shift
    (capEFMateCompatibleCases ν i hL hQ hκ hP hPL hfin C hRq)

/-- **Proposition 7.21: cups, caps and dots for both adjunctions** (Webster, arXiv:1309.3796v3,
§7.3, with Theorem 4.31), for every `j ≤ ℓ`: `CupCap.prop721_adjunctionEF` without the
module-level hypothesis `hEF`, which holds by `CupCap.capEFMateCompatibleCases`.
Route hypotheses (tracked): `hL`, `hQ`, `hκ`, `hP`, `hPL`, `hfin`, `hproj`; `C`, `hRq` are
Webster's setting for Theorem 4.31. -/
theorem prop721_adjunctionEF_brundan :
    ((mateEquiv (derivedBlackFEAdjunction (Λ := Λ) ν i C hRq)
      (derivedPlusFEAdjunction (Λc := Λc) (hj := hj) (ν₀ := ν₀) ν i C hRq)
      (TwoSquare.mk _ _ _ _
        (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).hom)).natTrans =
      (capEDerivedIso ν i hL hQ hκ hP hPL hfin hproj).inv ∧
    (capERightAdjointIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv =
      (mateEquiv (coevaluationAdjunction k Q Λ Λc j hj νᵢ ν₀ L)
        (coevaluationAdjunction k Q Λ Λc j hj ν ν₀ L)
        (TwoSquare.mk _ _ _ _ (capEDerivedIso ν i hL hQ hκ hP hPL hfin hproj).inv)).natTrans ∧
    Functor.whiskerRight (dgPlusEDotMate k Q Λ Λc j hj ν₀ ν i C hRq)
        (quantumTraceFunctor k Q Λ Λc j hj ν ν₀ L shift) ≫
        (capEQuantumTraceShiftIso ν i C hRq hL hQ hκ hP hPL hfin hproj shift).hom =
      (capEQuantumTraceShiftIso ν i C hRq hL hQ hκ hP hPL hfin hproj shift).hom ≫
        Functor.whiskerLeft (quantumTraceFunctor k Q Λ Λc j hj νᵢ ν₀ L shift)
          (dgBlackEDotMate ν i C hRq) ∧
    Functor.whiskerRight (dgPlusFDotMate k Q Λ Λc j hj ν₀ ν i C hRq)
        (quantumTraceFunctor k Q Λ Λc j hj νᵢ ν₀ L shift) ≫
        (capFQuantumTraceShiftIso ν i C hRq hL hQ hκ hP hPL hfin hproj shift).hom =
      (capFQuantumTraceShiftIso ν i C hRq hL hQ hκ hP hPL hfin hproj shift).hom ≫
        Functor.whiskerLeft (quantumTraceFunctor k Q Λ Λc j hj ν ν₀ L shift)
          (dgBlackFDotMate ν i C hRq)) ∧
    (mateEquiv (derivedBlackEFAdjunction (Λ := Λ) ν i C hRq)
      (derivedPlusEFAdjunction (Λc := Λc) (hj := hj) (ν₀ := ν₀) ν i C hRq)
      (TwoSquare.mk _ _ _ _
        (capEDerivedIso ν i hL hQ hκ hP hPL hfin hproj).hom)).natTrans =
      (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv ∧
    (capFRightAdjointIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv =
      (mateEquiv (coevaluationAdjunction k Q Λ Λc j hj ν ν₀ L)
        (coevaluationAdjunction k Q Λ Λc j hj νᵢ ν₀ L)
        (TwoSquare.mk _ _ _ _
          (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).inv)).natTrans ∧
    Functor.whiskerRight (dgPlusEDotMate k Q Λ Λc j hj ν₀ ν i C hRq)
        (quantumTraceFunctor k Q Λ Λc j hj ν ν₀ L shift) ≫
        (capEQuantumTraceShiftIso ν i C hRq hL hQ hκ hP hPL hfin hproj shift).hom =
      (capEQuantumTraceShiftIso ν i C hRq hL hQ hκ hP hPL hfin hproj shift).hom ≫
        Functor.whiskerLeft (quantumTraceFunctor k Q Λ Λc j hj νᵢ ν₀ L shift)
          (dgBlackDot.{0, 0} (Q := Q) (Λ := Λ) ν i) :=
  prop721_adjunctionEF ν i hL hQ hκ hP hPL hfin hproj C hRq shift
    (capEFMateCompatibleCases ν i hL hQ hκ hP hPL hfin C hRq)

end Categorification.Stendhal.CupCap
