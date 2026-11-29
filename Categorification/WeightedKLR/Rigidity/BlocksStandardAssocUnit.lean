/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.PartialStandardizationAssocOrdersAction
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KOneStepLift

/-!
# The two orders of the cuts on the iterated unit

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
partial standardization functors with several blocks, after Definition 5.4), as used in the
proof of Lemma 7.19 (K).

The identification `blocksStandardAssocEquiv` of the two iterations of partial standardization
with three blocks takes the iterated unit `n ↦ 1 ⊗ (1 ⊗ n)` of the first-cut-first iteration to
the iterated unit of the last-cut-first iteration (`blocksStandardAssocEquiv_unit`). Both iterated
units are the unit `n ↦ 1_{ν,ν',ν''} ⊗ n` of the one-step model.

## Main results

* `KLR.KLRAlgebra.indIterEquivL_unit`, `KLR.KLRAlgebra.ind3LEquiv_unit`: the iterated unit in
  the one-step inductions of the first-two-blocks-first nesting.
* `Stendhal.blocksShuffleInd3EquivL_unit`, `Stendhal.blocksShuffleIndEquiv_unit_eq`: the
  iterated unit in the one-step models of the two nestings.
* `Stendhal.blocksAssocInd3Equiv_unit`: the identification of the one-step models on the unit.
* `Stendhal.blocksStandardAssocEquiv_unit`: the two iterations agree on the iterated unit.
-/

noncomputable section

namespace Categorification.KLR

open scoped TensorProduct
open MulOpposite Categorification.Stendhal

namespace KLRAlgebra

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- Casting the first weight of `1_{μ,σ}` along `μ = μ'` in the induction bimodule gives
`1_{μ',σ}`. -/
theorem castBimod_oneConcatSubBimod_left {μ μ' σ : Multiset I} (h : μ = μ') :
    castBimod Q h rfl (oneConcatSubBimod : IndBimod Q μ σ) = oneConcatSubBimod := by
  subst h; rfl

/-- Casting the second weight of `1_{μ,σ}` along `σ = σ'` in the induction bimodule gives
`1_{μ,σ'}`. -/
theorem castBimod_oneConcatSubBimod_right {μ σ σ' : Multiset I} (h : σ = σ') :
    castBimod Q rfl h (oneConcatSubBimod : IndBimod Q μ σ) = oneConcatSubBimod := by
  subst h; rfl

variable {ν ν' ν'' : Multiset I}

/-- The unit `n ↦ 1_{ν,ν',ν''}ᴸ ⊗ n` of the one-step induction along `ι₃ᴸ`. -/
def ind3LUnit {N : Type*} [AddCommGroup N] [Module k N] [Module (TensorKLR3L Q ν ν' ν'') N]
    (n : N) : Ind3L Q ν ν' ν'' N :=
  BalancedTensor.tmul (⟨oneConcat3L Q ν ν' ν'', by
    rw [Graded.mem_leftIdeal, oneConcat3L, ← concat3L_mul, mul_one]⟩ : IndBimod3L Q ν ν' ν'') n

variable (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR3L Q ν ν' ν'') N]
  [IsScalarTower k (TensorKLR3L Q ν ν' ν'') N]

/-- **The iterated identity-shuffle unit is the one-step unit**, first two blocks first:
`1_{ν+ν',ν''} ⊗ (1_{ν,ν'} ⊗ n)` corresponds to `1_{ν,ν',ν''}ᴸ ⊗ n`. -/
theorem indIterEquivL_unit (n : N) :
    indIterEquivL N (BalancedTensor.tmul (oneConcatSubBimod : IndBimod Q (ν + ν') ν'')
      (indMidUnitL N n) : IndIterL Q ν ν' ν'' N) = ind3LUnit n := by
  change indIterHomL N _ = _
  rw [indIterHomL_tmul, indMidUnitL_apply, indIterInnerL_tmul, ind3LUnit]
  congr 1
  apply Subtype.ext
  rw [coe_indIterEltL]
  change oneConcat Q (ν + ν') ν'' * concat Q (ν + ν') ν'' (oneConcat Q ν ν' ⊗ₜ 1) =
    oneConcat3L Q ν ν' ν''
  rw [oneConcat_mul_concat, oneConcat3L_eq]

omit [Module (TensorKLR3L Q ν ν' ν'') N] [IsScalarTower k (TensorKLR3L Q ν ν' ν'') N] in
/-- The identification of the two one-step inductions on the unit. -/
theorem ind3LEquiv_unit [Module (TensorKLR3 Q ν ν' ν'') N] (n : ReassocInput Q ν ν' ν'' N) :
    ind3LEquiv N (ind3LUnit n) = ind3Unit (show N from n) := by
  rw [ind3LUnit, ind3LEquiv_tmul, ind3Unit]
  congr 1
  exact Subtype.ext (castKLR_oneConcat3L (Q := Q) (ν := ν) (ν' := ν') (ν'' := ν''))

end KLRAlgebra

end Categorification.KLR

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA MulOpposite
open scoped TensorProduct

/-! ### The iterated unit in the one-step model, first cut first -/

section Left

variable {I k : Type*} [DecidableEq I] [CommRing k] {a m r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ((a + m) + r) → I →₀ ℕ) (θ β γ : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebraL Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebraL Q Λ θ β γ) N]

set_option hygiene false in
local notation "N₃'" => BlocksOneStepInputL Q Λ θ β γ N
set_option hygiene false in
local notation "Yi" => CutInput Q (blocksLeftLabels Λ) θ β (BlocksInnerL Q Λ θ β γ N)

omit [IsScalarTower k (blocksFactorAlgebraL Q Λ θ β γ) N] in
/-- The inner affine induction of the unit, in the one-step model, first cut first. -/
theorem blocksInputEquivL_unit (n : N) :
    blocksInputEquivL Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod (n : Yi)) =
      indMidUnitL (ReassocInput (stendhalQ Q Λ) _ _ _ N₃') (n : N₃') := by
  change BalancedTensor.tmul _ _ = BalancedTensor.tmul _ _
  congr 1
  apply Subtype.ext
  exact stendhalRelabelAdd_oneConcat Q Λ (Fin.castAdd r) (Fin.castAdd_injective (a + m) r)

/-- **The iterated unit in the one-step model, first cut first**: `1 ⊗ (1 ⊗ n)` is the unit
`1_{ν,ν',ν''} ⊗ n` of the one-step induction. -/
theorem blocksShuffleInd3EquivL_unit (n : N) :
    blocksShuffleInd3EquivL Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod
        (BalancedTensor.tmul oneConcatSubBimod (n : Yi))) = ind3Unit (show N₃' from n) := by
  change ind3LEquiv N₃' ((indIterEquivL _) (BalancedTensor.tmul
    (castBimod _ (blocksWeightL_eq θ β) rfl oneConcatSubBimod)
    (blocksInputEquivL Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod (n : Yi))))) = _
  rw [castBimod_oneConcatSubBimod_left, blocksInputEquivL_unit]
  exact (congrArg (ind3LEquiv N₃') (indIterEquivL_unit _ _)).trans (ind3LEquiv_unit _ _)

end Left

/-! ### The iterated unit in the one-step model, last cut first -/

section Right

variable {I k : Type*} [DecidableEq I] [CommRing k] {a m r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + (m + r)) → I →₀ ℕ) (θ β γ : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebra Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N]

set_option hygiene false in
local notation "N₃" => BlocksOneStepInput Q Λ θ β γ N
set_option hygiene false in
local notation "αr" =>
  Multiset.map (Sum.map (id : I → I) (Fin.castAdd (m + r))) (stendhalWeight a θ)
set_option hygiene false in
local notation "βr" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight m β))
set_option hygiene false in
local notation "γr" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (Multiset.map (Sum.map (id : I → I) (Fin.natAdd m)) (stendhalWeight r γ))
set_option hygiene false in
local notation "Yi" => CutInput Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)

/-- **The iterated unit in the one-step model, last cut first**: `1 ⊗ (1 ⊗ n)` is the unit
`1_{ν,ν',ν''} ⊗ n` of the one-step induction. -/
theorem blocksShuffleIndEquiv_unit_eq (n : N) :
    blocksShuffleIndEquiv Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod
        (BalancedTensor.tmul oneConcatSubBimod (n : Yi))) = ind3Unit (show N₃ from n) := by
  change indIterEquiv N₃ (BalancedTensor.tmul
    (castBimod _ rfl (blocksWeight_eq β γ) oneConcatSubBimod)
    (blocksInputEquiv Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod (n : Yi)))) = _
  have hi : blocksInputEquiv Q Λ θ β γ N (BalancedTensor.tmul oneConcatSubBimod (n : Yi)) =
      indMidUnit N₃ (show N₃ from n) := by
    change BalancedTensor.tmul _ _ = BalancedTensor.tmul _ _
    congr 1
    apply Subtype.ext
    exact stendhalRelabelAdd_oneConcat Q Λ (Fin.natAdd a) (Fin.natAdd_injective (m + r) a)
  rw [castBimod_oneConcatSubBimod_right, hi]
  change indIterHom N₃ _ = _
  rw [indIterHom_tmul, indMidUnit_apply, indIterInner_tmul, ind3Unit]
  congr 1
  apply Subtype.ext
  rw [coe_indIterElt]
  change oneConcat (stendhalQ Q Λ) αr (βr + γr) *
      concat (stendhalQ Q Λ) αr (βr + γr) (1 ⊗ₜ oneConcat (stendhalQ Q Λ) βr γr) =
    oneConcat3 (stendhalQ Q Λ) αr βr γr
  rw [oneConcat_mul_concat]
  exact oneConcat3_eq.symm

end Right

/-! ### The two orders of the cuts on the iterated unit -/

section Assoc

variable {I k : Type*} [DecidableEq I] [CommRing k] {a m r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + (m + r)) → I →₀ ℕ) (θ β γ : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebra Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "ΛL" => Λ ∘ Fin.cast (Nat.add_assoc a m r)
set_option hygiene false in
local notation "Nₗ" => BlocksAssocInput Q Λ θ β γ N

omit [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N] in
/-- The identification of the one-step models of the two nestings on the unit. -/
theorem blocksAssocInd3Equiv_unit (n : N) :
    blocksAssocInd3Equiv Q Λ θ β γ N
        (ind3Unit (show BlocksOneStepInputL Q ΛL θ β γ Nₗ from n)) =
      ind3Unit (show BlocksOneStepInput Q Λ θ β γ N from n) := by
  rw [ind3Unit, blocksAssocInd3Equiv]
  refine (ind3Transport_tmul _ _ _ _ _ _ _).trans ?_
  rw [ind3Unit]
  congr 1
  exact Subtype.ext (transport_oneConcat3 _ _ (blocksAssocKLR_concat3 Q Λ θ β γ))

/-- **The two iterations of partial standardization with three blocks agree on the iterated
unit**: `blocksStandardAssocEquiv` takes `1 ⊗ (1 ⊗ n)` (first cut first) to `1 ⊗ (1 ⊗ n)` (last
cut first). -/
theorem blocksStandardAssocEquiv_unit (n : N) :
    blocksStandardAssocEquiv Q Λ θ β γ N hQ
        (cutStandardUnit Q ΛL (θ + β) γ (BlocksMidL Q ΛL θ β γ Nₗ hQ)
          (cutStandardUnit Q (blocksLeftLabels ΛL) θ β (BlocksInnerL Q ΛL θ β γ Nₗ) n)) =
      cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ)
        (cutStandardUnit Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N) n) := by
  have hL : cutStandardUnit Q ΛL (θ + β) γ (BlocksMidL Q ΛL θ β γ Nₗ hQ)
      (cutStandardUnit Q (blocksLeftLabels ΛL) θ β (BlocksInnerL Q ΛL θ β γ Nₗ) n) =
        blocksStandardOfShuffleL Q ΛL θ β γ Nₗ hQ (BalancedTensor.tmul oneConcatSubBimod
          (BalancedTensor.tmul oneConcatSubBimod
            (n : CutInput Q (blocksLeftLabels ΛL) θ β (BlocksInnerL Q ΛL θ β γ Nₗ)))) := rfl
  have hR : cutStandardUnit Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ)
      (cutStandardUnit Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N) n) =
        blocksStandardOfShuffle Q Λ θ β γ N hQ (BalancedTensor.tmul oneConcatSubBimod
          (BalancedTensor.tmul oneConcatSubBimod
            (n : CutInput Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)))) := rfl
  rw [hL, blocksStandardAssocEquiv_ofShuffleL, hR]
  congr 1
  apply (blocksShuffleIndEquiv Q Λ θ β γ N).injective
  rw [LinearEquiv.apply_symm_apply, blocksShuffleIndEquiv_unit_eq]
  exact (congrArg (blocksAssocInd3Equiv Q Λ θ β γ N)
    (blocksShuffleInd3EquivL_unit Q ΛL θ β γ Nₗ n)).trans (blocksAssocInd3Equiv_unit Q Λ θ β γ N n)

end Assoc

end Categorification.Stendhal
