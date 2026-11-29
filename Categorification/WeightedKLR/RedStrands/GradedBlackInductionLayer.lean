/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.InductionAlongGrading
import Categorification.WeightedKLR.RedStrands.ParabolicStandardLastIndLeft
import Categorification.WeightedKLR.RedStrands.ParabolicStandardLastLeft
import Categorification.WeightedKLR.RedStrands.ParabolicStandardLastRight
import Categorification.WeightedKLR.RedStrands.ParabolicInputGrading
import Categorification.KLR.CyclotomicGradedInduction
import Categorification.WeightedKLR.RedStrands.GradedStandardization

/-!
# Graded black induction on standard layers

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 5.5, `F`-part, and the short exact sequence (7.25) in the proof of Proposition 7.6.
For a module `N` over the factor algebra `D(θ, β) = T^{λ'}_θ ⊗ R^{λ_ℓ}_β` of a standard layer,
the sequence involves three inductions along a black strand:

* `₁Fᵢ N`, along `appendBlack ⊗ 1 : D(θ, β) → D(i + θ, β)` (`FirstIndLeft`);
* `₂Fᵢ N`, along `1 ⊗ cyclotomicLast : D(θ, β) → D(θ, i + β)` (`LastIndRight`);
* `Fᵢ M` for a module `M` over `T^λ`, along `appendBlack` (as in `LastIndF`).

All three maps preserve degrees, so for graded `N` and `M` the induced modules are graded, on
the very types used by the ungraded proofs (`GFin.indAlong`).

## Main definitions

* `firstIndLeftGFin N` : `₁Fᵢ N` as a finite graded `D(i + θ, β)`-module.
* `lastIndRightGFin N` : `₂Fᵢ N` as a finite graded `D(θ, i + β)`-module.
* `blackIndGFin M` : `Fᵢ M` as a finite graded `T^λ_{i+ν}`-module.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (i : I)

local notation "Si" j => (Singleton.singleton j : Multiset I)
/-- The grading of the factor algebra `D(θ, β) = T^{λ'}_θ ⊗ R^{λ_ℓ}_β` of a standard layer. -/
abbrev parabolicFactorGrade (θ β : Multiset I) : ℤ → Submodule k (parabolicFactorAlgebra Q Λ θ β) :=
  tensorGrading (tensorProductGrade (restrictRedGrading Q Λ G) θ)
    (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) β)

local notation "Fgr" => parabolicFactorGrade Λ G

/-! ### Black induction on the tensor product algebra -/

section Tensor

variable (ν : Multiset I)
variable [Module.Finite k (TensorProductAlgebra k Q Λ ({i} + ν))]

/-- **Webster's `Fᵢ` on graded left modules** (arXiv:1309.3796v3, §4.6): induction along the
map `appendBlack` adding a black strand at the right, with the balanced tensor product
grading. -/
def blackIndGFin (M : GFin (tensorProductGrade G ν)) : GFin (tensorProductGrade G ((Si i) + ν)) :=
  GFin.indAlong (tensorProductGrade G ν) (tensorProductGrade G ((Si i) + ν))
    (NonUnitalRingHomClass.toNonUnitalRingHom (appendBlack Q Λ i ν))
    (fun c t => map_smul (appendBlack Q Λ i ν) c t)
    (fun hx => appendBlack_mem_grade Q Λ i ν G hx) M

end Tensor

/-! ### The two inductions of a factor module -/

section Factor

variable (θ β : Multiset I)

/-- `appendBlack ⊗ 1` preserves degrees. -/
theorem parabolicAppendLeft_mem_grade {d : ℤ} {x : parabolicFactorAlgebra Q Λ θ β}
    (hx : x ∈ (Fgr θ β) d) : parabolicAppendLeft Q Λ i θ β x ∈ (Fgr ((Si i) + θ) β) d := by
  refine tensorGrading_map_mem _ _ (Fgr ((Si i) + θ) β)
    (LinearMap.ofClass (parabolicAppendLeft Q Λ i θ β)) (fun a b m n hm hn => ?_) hx
  change NonUnitalAlgHom.tensorMap _ _ (m ⊗ₜ n) ∈ _
  rw [NonUnitalAlgHom.tensorMap_tmul]
  exact tmul_mem_tensorGrading (appendBlack_mem_grade Q _ i θ _ hm) hn

/-- `1 ⊗ cyclotomicLast` preserves degrees. -/
theorem parabolicAppendRight_mem_grade {d : ℤ} {x : parabolicFactorAlgebra Q Λ θ β}
    (hx : x ∈ (Fgr θ β) d) : parabolicAppendRight Q Λ i β θ x ∈ (Fgr θ ((Si i) + β)) d := by
  refine tensorGrading_map_mem _ _ (Fgr θ ((Si i) + β))
    (LinearMap.ofClass (parabolicAppendRight Q Λ i β θ)) (fun a b m n hm hn => ?_) hx
  change NonUnitalAlgHom.tensorMap _ _ (m ⊗ₜ n) ∈ _
  rw [NonUnitalAlgHom.tensorMap_tmul]
  exact tmul_mem_tensorGrading hm (CycKLR.cyclotomicLast_mem_grade _ _ i β hn)

variable [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)]
  [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))]

/-- **`₁Fᵢ N`, graded**: induction of a graded factor module along `appendBlack ⊗ 1`
(Webster, arXiv:1309.3796v3, proof of Proposition 5.5). Its carrier is `FirstIndLeft`. -/
def firstIndLeftGFin (N : GFin (Fgr θ β)) : GFin (Fgr ((Si i) + θ) β) :=
  GFin.indAlong (Fgr θ β) (Fgr ((Si i) + θ) β) (leftAppendHom Q Λ i θ β)
    (fun c t => map_smul (parabolicAppendLeft Q Λ i θ β) c t)
    (fun hx => parabolicAppendLeft_mem_grade Λ G i θ β hx) N

omit [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))] in
theorem firstIndLeftGFin_carrier (N : GFin (Fgr θ β)) :
    (firstIndLeftGFin Λ G i θ β N).carrier = FirstIndLeft Q Λ i θ β N.carrier := rfl

/-- **`₂Fᵢ N`, graded**: induction of a graded factor module along `1 ⊗ cyclotomicLast`
(Webster, arXiv:1309.3796v3, proof of Proposition 5.5). -/
def lastIndRightGFin (N : GFin (Fgr θ β)) : GFin (Fgr θ ((Si i) + β)) :=
  GFin.indAlong (Fgr θ β) (Fgr θ ((Si i) + β)) (parabolicRightHom Q Λ i θ β)
    (fun c t => map_smul (parabolicAppendRight Q Λ i β θ) c t)
    (fun hx => parabolicAppendRight_mem_grade Λ G i θ β hx) N

end Factor

/-! ### The standard modules of the sequence, graded on their own types -/

section Standard

variable (θ β : Multiset I) (hQ : KLRSymm Q)

omit [Field k] in
theorem castTensorProductAlgebra_mem_grade {k : Type} [CommRing k]
    {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (ℓ + 1) → I →₀ ℕ}
    (G : GradingDatum (stendhalQ Q Λ)) {ν ν' : Multiset I} (h : ν = ν') {d : ℤ}
    {x : TensorProductAlgebra k Q Λ ν} (hx : x ∈ tensorProductGrade G ν d) :
    castTensorProductAlgebra Q Λ h x ∈ tensorProductGrade G ν' d := by
  subst h
  exact hx

instance isScalarTower_parabolicStandardT (N : Type) [AddCommGroup N] [Module k N]
    [Module (parabolicFactorAlgebra Q Λ θ β) N] [IsScalarTower k (parabolicFactorAlgebra Q Λ θ β) N] :
    IsScalarTower k (TensorProductAlgebra k Q Λ (θ + β)) (ParabolicStandardT Q Λ θ β N hQ) :=
  ⟨fun c t y => DFunLike.congr_fun (map_smul (parabolicStandardAction Q Λ θ β N hQ) c t) y⟩

instance isScalarTower_firstIndStandardT (N : Type) [AddCommGroup N] [Module k N]
    [Module (parabolicFactorAlgebra Q Λ θ β) N] [IsScalarTower k (parabolicFactorAlgebra Q Λ θ β) N] :
    IsScalarTower k (TensorProductAlgebra k Q Λ ((Si i) + (θ + β)))
      (FirstIndStandardT Q Λ i θ β N hQ) :=
  ⟨fun c t y => by
    change parabolicStandardAction Q Λ ((Si i) + θ) β (FirstIndLeft Q Λ i θ β N) hQ
      (castTensorProductAlgebra Q Λ (firstInd_blackWeight i θ β) (c • t)) y = _
    rw [map_smul, map_smul]
    rfl⟩

instance isScalarTower_lastIndStandardT (N : Type) [AddCommGroup N] [Module k N]
    [Module (parabolicFactorAlgebra Q Λ θ β) N] [IsScalarTower k (parabolicFactorAlgebra Q Λ θ β) N] :
    IsScalarTower k (TensorProductAlgebra k Q Λ ((Si i) + (θ + β)))
      (LastIndStandardT Q Λ i θ β N hQ) :=
  ⟨fun c t y => by
    change parabolicStandardAction Q Λ θ ((Si i) + β) (LastIndRight Q Λ i θ β N) hQ
      (castTensorProductAlgebra Q Λ (lastInd_blackWeight i θ β) (c • t)) y = _
    rw [map_smul, map_smul]
    rfl⟩

/-- **`S(N)`, graded**, on the type `ParabolicStandardT` of the ungraded proofs: the graded
standardization of a graded factor module (Webster, arXiv:1309.3796v3, §5.1). -/
def standardTGFin (N : GFin (Fgr θ β)) : GFin (tensorProductGrade G (θ + β)) :=
  GFin.ofSemilinear (standardizationGFin Λ G θ β hQ N) (tensorProductGrade G (θ + β))
    (AlgHom.id k _) (fun h => h) (X := ParabolicStandardT Q Λ θ β N.carrier hQ)
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ _ => rfl)

variable [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)]
  [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))]

/-- **`S(₁Fᵢ N)`, graded**, on the type `FirstIndStandardT`, as a module over
`T^λ_{i + (θ + β)}`. -/
def firstIndStandardTGFin (N : GFin (Fgr θ β)) :
    GFin (tensorProductGrade G ((Si i) + (θ + β))) :=
  GFin.ofSemilinear (standardizationGFin Λ G ((Si i) + θ) β hQ (firstIndLeftGFin Λ G i θ β N))
    (tensorProductGrade G ((Si i) + (θ + β)))
    (castTensorProductAlgebra Q Λ (firstInd_blackWeight i θ β)).toAlgHom
    (fun h => castTensorProductAlgebra_mem_grade G _ h)
    (X := FirstIndStandardT Q Λ i θ β N.carrier hQ)
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ _ => rfl)

/-- **`S(₂Fᵢ N)`, graded**, on the type `LastIndStandardT`, as a module over
`T^λ_{i + (θ + β)}`. -/
def lastIndStandardTGFin (N : GFin (Fgr θ β)) :
    GFin (tensorProductGrade G ((Si i) + (θ + β))) :=
  GFin.ofSemilinear (standardizationGFin Λ G θ ((Si i) + β) hQ (lastIndRightGFin Λ G i θ β N))
    (tensorProductGrade G ((Si i) + (θ + β)))
    (castTensorProductAlgebra Q Λ (lastInd_blackWeight i θ β)).toAlgHom
    (fun h => castTensorProductAlgebra_mem_grade G _ h)
    (X := LastIndStandardT Q Λ i θ β N.carrier hQ)
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl } (fun _ _ => rfl)

variable [Module.Finite k (TensorProductAlgebra k Q Λ ({i} + (θ + β)))]

/-- **`Fᵢ S(N)`, graded**, on the type `LastIndF`. -/
def lastIndFGFin (N : GFin (Fgr θ β)) : GFin (tensorProductGrade G ((Si i) + (θ + β))) :=
  blackIndGFin Λ G i (θ + β) (standardTGFin Λ G θ β hQ N)

end Standard

end Categorification.Stendhal
