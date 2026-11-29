/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721BrundanData
import Categorification.WeightedKLR.RedStrands.BlackModuleLeftUnitQ

/-!
# The unit of `𝔈_i ⊣ 𝔉_i` of Theorem 4.31 is Brundan's leftward cup

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31,
as used in §7.3, proof of Proposition 7.21; J. Brundan, *On the definition of Kac–Moody
2-category*, arXiv:1501.00350v1, (1.14) and (1.18).

At every right module `M` over `T^λ_{{i} + ν}`, the unit of the adjunction `𝔈_i ⊣ 𝔉_i` of
Theorem 4.31 (`clBlackResIndAdjunctionQ` for the presentation with no extra relations) is
Brundan's leftward cup `TwoRep.BrundanInv.cupL` of the inversion datum `blackBrundanInv`, with
Brundan's normalisation `1`:

* `TwoRep.BrundanInv.cupL_of_pos`, `TwoRep.BrundanInv.cupL_of_nonpos`: the two cases of
  Brundan's definition of the leftward cup;
* `blackBrundanInv_cupL`: the unit of Theorem 4.31 is the leftward cup.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification

namespace TwoRep.BrundanInv

open CategoryTheory

variable {D : Type*} [Category D] [Preadditive D] {A B Z : D}
  {σ : A ⟶ B} {c : ℕ → (A ⟶ Z)} {u : ℕ → (Z ⟶ B)} {h : ℤ}

/-- Brundan's leftward cup for a positive weight (Brundan, arXiv:1501.00350v1, (1.14)): the
last entry of the inverse of (1.8). -/
theorem cupL_of_pos (L : BrundanInv σ c u h) (hh : 0 < h) :
    L.cupL = (L.invPos hh.le).g' (h - 1).toNat := by
  unfold cupL
  simp only [hh, ↓reduceDIte]

/-- The leftward crossing for a nonpositive weight: minus the first entry of the inverse of
(1.9). -/
theorem sigL_of_nonpos (L : BrundanInv σ c u h) (hh : h ≤ 0) :
    L.sigL = -(L.invNeg hh).f' := by
  unfold sigL
  split_ifs with h₀
  · rw [SumInvTo.f'_eq_sumInvFrom _ (L.invNeg hh)]
  · rfl

/-- Brundan's leftward cup for a nonpositive weight (Brundan, arXiv:1501.00350v1, (1.18)): the
dotted cup with `-h` dots followed by minus the first entry of the inverse of (1.9). -/
theorem cupL_of_nonpos (L : BrundanInv σ c u h) (hh : h ≤ 0) :
    L.cupL = u (-h).toNat ≫ (-(L.invNeg hh).f') := by
  unfold cupL
  rw [sigL_of_nonpos L hh]
  simp only [show ¬0 < h by omega, ↓reduceDIte]

end TwoRep.BrundanInv

namespace Stendhal

open CategoryTheory QuantumGroup KLR TwoRep InductionAlong
open scoped Classical

variable {I : Type} {ℓ : ℕ} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsRouquierQ C Q) (hsym : KLRSymm Q) (i : I) (ν : Multiset I)

local notation "RDc" => coordinateDatum Λ C

/-- **The unit of `𝔈_i ⊣ 𝔉_i` of Theorem 4.31 is Brundan's leftward cup** (Webster,
arXiv:1309.3796v3, Theorem 4.31; Brundan, arXiv:1501.00350v1, (1.14), (1.18)), at every right
module over `T^λ_{{i} + ν}`, for the inversion datum `blackBrundanInv`. -/
theorem blackBrundanInv_cupL (M : ModuleCat.{0} (TensorProductAlgebra k Q Λ ({i} + ν))ᵐᵒᵖ) :
    (blackBrundanInv hQ hsym i ν M).cupL =
      (clBlackResIndAdjunctionQ.{0, 0} (hQ := hQ) (P := noExtraRelPres) (fun r => r.elim)
        (fun r => r.elim) i ν).unit.app M := by
  by_cases hh : 0 < blackBrundanWeight (Λ := Λ) (C := C) i ν
  · rw [BrundanInv.cupL_of_pos _ hh]
    have hn : KL3.Diagram.ip (RDc) i
        (DoubleDiagram.downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν)) < 0 := by
      simp only [blackBrundanWeight] at hh
      omega
    have e := congrArg (fun α => NatTrans.app α M)
      (clBlackModuleSumInvToQ_g'_last.{0, 0} (hQ := hQ) (P := noExtraRelPres) (fun r => r.elim)
        (fun r => r.elim) i ν hsym hn)
    refine Eq.trans ?_ e
    have hk : (blackBrundanWeight (Λ := Λ) (C := C) i ν - 1).toNat =
        (-KL3.Diagram.ip (RDc) i
          (DoubleDiagram.downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν))).toNat -
          1 := by
      simp only [blackBrundanWeight]
      omega
    rw [hk]
    dsimp only [blackBrundanInv]
    rw [SumInvTo.congr_g']
    dsimp only [SumInvTo.map, evaluation_obj_map]
  · have hh' : blackBrundanWeight (Λ := Λ) (C := C) i ν ≤ 0 := by omega
    rw [BrundanInv.cupL_of_nonpos _ hh']
    have hn : 0 ≤ KL3.Diagram.ip (RDc) i
        (DoubleDiagram.downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν)) := by
      simp only [blackBrundanWeight] at hh'
      omega
    have e := congrArg (fun α => NatTrans.app α M)
      (clBlackModuleSumInvFromQ_cup.{0, 0} (hQ := hQ) (P := noExtraRelPres) (fun r => r.elim)
        (fun r => r.elim) i ν hsym hn)
    refine Eq.trans ?_ e
    have hk : (-blackBrundanWeight (Λ := Λ) (C := C) i ν).toNat =
        (KL3.Diagram.ip (RDc) i
          (DoubleDiagram.downRightWeight (RDc) (coordinateRedWeights Λ C) ({i} + ν))).toNat := by
      simp only [blackBrundanWeight, neg_neg]
    refine Eq.trans (congrArg₂ (· ≫ ·) (by rw [hk]) rfl) ?_
    rw [NatTrans.comp_app, NatTrans.app_neg]
    dsimp only [blackBrundanInv]
    rw [SumInvFrom.congr_f']
    dsimp only [SumInvFrom.map, evaluation_obj_map, NatTrans.comp_app,
      Functor.whiskerRight_app]

end Stendhal

end Categorification
