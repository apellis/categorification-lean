/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackRouqModuleSumInvQ
import Categorification.Algebra.RouquierDataTransfer

/-!
# Brundan's inversion data for Webster's functors on `T^λ`-modules

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31,
as used in §7.3, proof of Proposition 7.21; J. Brundan, *On the definition of Kac–Moody
2-category*, arXiv:1501.00350v1, Definition 1.2.

At a right module `M` over `T^λ_{{i} + ν}`, the explicit inverses of Brundan's maps (1.8) and
(1.9) for Webster's functors (`clBlackModuleSumInvToQ`, `clBlackModuleSumInvFromQ`, for the
presentation with no extra relations) form the datum `TwoRep.BrundanInv` at the weight
`-⟨i, λ⟩` (`blackBrundanWeight`), with `λ` the right weight of content `{i} + ν`
(`blackBrundanInv`). Its leftward cup `TwoRep.BrundanInv.cupL` is Brundan's unit of the second
adjunction (1.14), (1.18), and `TwoRep.mateEquiv_eq_of_brundan` applies to it.
-/

noncomputable section
namespace Categorification.Stendhal
open CategoryTheory QuantumGroup KLR TwoRep InductionAlong
open scoped Classical

variable {I : Type} {ℓ : ℕ} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsRouquierQ C Q) (hsym : KLRSymm Q) (i : I) (ν : Multiset I)

local notation "RDc" => coordinateDatum Λ C

/-- Brundan's weight `-⟨i, λ⟩` for (1.8) and (1.9), with `λ` the right weight of content
`{i} + ν`. -/
abbrev blackBrundanWeight : ℤ :=
  -KL3.Diagram.ip (RDc) i (DoubleDiagram.downRightWeight (RDc) (coordinateRedWeights Λ C)
    ({i} + ν))

/-- The presentation with no extra relations (as in `CupCap.blackEFAdjunction`). -/
abbrev noExtraRelPres : StringDiagrams.Presentation
    (DoubleDiagram.signature (coordinateDatum Λ C)
      (DoubleDiagram.redWeight (cyclotomicCoverWeightDatum Λ C))) k :=
  ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun r => r.elim⟩

/-- **Brundan's inversion data for Webster's functors at a right module** (Brundan,
arXiv:1501.00350v1, (1.8), (1.9), Definition 1.2; Webster, arXiv:1309.3796v3, Theorem 4.31):
the rightward crossing of `Fᵢ ⊣ Eᵢ` (same-colour crossing acting as `-ψ`), the dotted counits and
the dotted units at `M`, with the explicit inverses of `clBlackModuleSumInvToQ` (for
`0 ≤ -⟨i, λ⟩`) and `clBlackModuleSumInvFromQ` (for `-⟨i, λ⟩ ≤ 0`). -/
def blackBrundanInv (M : ModuleCat.{0} (TensorProductAlgebra k Q Λ ({i} + ν))ᵐᵒᵖ) :
    BrundanInv ((NatTrans.functorSigma
        (blackAdjOfEq Q Λ i (rfl : ({i} : Multiset I) + ({i} + ν) = _)).unit
        (indCrossOfEq Λ hsym i i rfl rfl rfl rfl)
        (blackAdjOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = _)).counit).app M)
      (fun m => (powComp (indDotOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = _)) m).app
          ((blackEOfEq Q Λ i rfl).obj M) ≫
        (blackAdjOfEq Q Λ i (rfl : ({i} : Multiset I) + ν = _)).counit.app M)
      (fun m => (blackAdjOfEq Q Λ i (rfl : ({i} : Multiset I) + ({i} + ν) = _)).unit.app M ≫
        (blackEOfEq Q Λ i rfl).map ((powComp (indDotOfEq Q Λ i
          (rfl : ({i} : Multiset I) + ({i} + ν) = _)) m).app M))
      (blackBrundanWeight (Λ := Λ) (C := C) i ν) where
  invPos hh := ((clBlackModuleSumInvToQ.{0, 0} (hQ := hQ) (P := noExtraRelPres)
    (fun r => r.elim) (fun r => r.elim) i ν hsym
      (by simp only [blackBrundanWeight] at hh; omega)).map
      ((evaluation _ _).obj M)).congr rfl rfl rfl
  invNeg hh := ((clBlackModuleSumInvFromQ.{0, 0} (hQ := hQ) (P := noExtraRelPres)
    (fun r => r.elim) (fun r => r.elim) i ν hsym
      (by simp only [blackBrundanWeight] at hh; omega)).map
      ((evaluation _ _).obj M)).congr rfl rfl (by simp [blackBrundanWeight])

end Categorification.Stendhal
