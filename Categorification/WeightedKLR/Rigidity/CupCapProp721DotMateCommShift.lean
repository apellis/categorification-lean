/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721FDotMateDirect
import Categorification.WeightedKLR.Rigidity.CupCapProp721DotCoefficientF
import Categorification.WeightedKLR.Rigidity.CupCapProp721Packaged

/-!
# The conjugate dots commute with the homological shift

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3, proof
of Proposition 7.21. The conjugate dots `CupCap.dgBlackEDotMate` and `CupCap.dgBlackFDotMate`
on the dg derived `𝔈_i`, `𝔉_i` are the dots (`CupCap.dgBlackEDotMate_eq_dgBlackDot`,
`CupCap.dgBlackFDotMate_eq_dgBlackFDot`), which are coefficient maps and so commute with the
homological shift (`Stendhal.dgBlackDot_commShift`, `Stendhal.dgBlackFDot_commShift`). These
are the named hypotheses `hshiftE`, `hshiftF` of `CupCap.capEQuantumTraceIso_dot` and
`CupCap.capFQuantumTraceIso_dot`, which are therefore discharged by `inferInstance`.

## Main results

* `CupCap.dgBlackEDotMate_commShift_ofDot`, `CupCap.dgBlackFDotMate_commShift_ofDot`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  (ν : Multiset I) (i : I)
  [DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ]
  [DG.HasDerivedCategory.{0, 0}
    (TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + ν))ᵐᵒᵖ]
  [HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ)]
  [HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q Λ ((Singleton.singleton i : Multiset I) + ν))ᵐᵒᵖ)]
  (C : QuantumGroup.CartanDatum I) (hRq : IsRouquierQ C Q)

/-- **The conjugate dot on `𝔈_i` commutes with the homological shift**: it is the dot
(`CupCap.dgBlackEDotMate_eq_dgBlackDot`), a coefficient map (`Stendhal.dgBlackDot_commShift`).
This is the hypothesis `hshiftE` of `CupCap.capEQuantumTraceIso_dot`. -/
instance dgBlackEDotMate_commShift_ofDot :
    NatTrans.CommShift (dgBlackEDotMate (Λ := Λ) ν i C hRq) ℤ := by
  rw [dgBlackEDotMate_eq_dgBlackDot]
  infer_instance

/-- **The conjugate dot on `𝔉_i` commutes with the homological shift**: it is the dot
(`CupCap.dgBlackFDotMate_eq_dgBlackFDot`), a coefficient map (`Stendhal.dgBlackFDot_commShift`).
This is the hypothesis `hshiftF` of `CupCap.capFQuantumTraceIso_dot`. -/
instance dgBlackFDotMate_commShift_ofDot :
    NatTrans.CommShift (dgBlackFDotMate (Λ := Λ) ν i C hRq) ℤ := by
  rw [dgBlackFDotMate_eq_dgBlackFDot]
  infer_instance

end Categorification.Stendhal.CupCap
