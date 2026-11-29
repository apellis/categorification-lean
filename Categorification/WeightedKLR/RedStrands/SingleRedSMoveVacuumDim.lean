/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedSMoveVacuum

/-!
# Proposition 7.22 (b): the vacuum condition from a dimension count

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, steps (b) and (c). The input `eH` of
`SingleRed.blackRegularVacuumSMoveIsoIdOfVacuumHomology` is an isomorphism of right
`T^λ_∅`-modules `Hᵐ ≅ T^λ_∅`. With no black strands `T^λ_∅` is the ground field
(`Stendhal.tensorProductAlgebraZeroEquiv`), so such an isomorphism is the same as
`dim_k Hᵐ = 1` (`Categorification.isoRegularOfFinrankEqOne`). This puts the remaining input in
the form of Proposition 7.22 (c): the S-move of `T^λ_∅` before its shift is `k` in one degree
`m` and zero in all others.

## Main definitions

* `Categorification.isoRegularOfFinrankEqOne`: over a `k`-algebra `A` with bijective structure
  map, a module of `k`-dimension one is isomorphic to `A`.
* `Categorification.Stendhal.bijective_algebraMap_tensorProductAlgebra_zero_op`.
* `SingleRed.sMoveVacuumBlockIsoOfFinrank`,
  `SingleRed.blackRegularVacuumSMoveIsoIdOfVacuumFinrank`: Proposition 7.22 (b), one red
  strand, with `eH` replaced by `dim_k Hᵐ = 1`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification

open CategoryTheory

section Generic

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

/-- Over a `k`-algebra `A` whose structure map `k → A` is bijective, a module of `k`-dimension
one is isomorphic to the regular module `A`. -/
def isoRegularOfFinrankEqOne (hA : Function.Bijective (algebraMap k A))
    (M : ModuleCat.{0} A) (hM : Module.finrank k M = 1) : M ≅ ModuleCat.of A A := by
  have hex := finrank_eq_one_iff'.1 hM
  let v : M := Classical.choose hex
  have hv : v ≠ 0 := (Classical.choose_spec hex).1
  have hsp := (Classical.choose_spec hex).2
  let f : A →ₗ[A] M := LinearMap.toSpanSingleton A M v
  have hsmul : ∀ c : k, (algebraMap k A c) • v = c • v := fun c => algebraMap_smul A c v
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨c, rfl⟩ := hA.2 a
    have h0 : c • v = 0 := by rw [← hsmul]; exact ha
    rw [smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · rw [h0, map_zero]
    · exact absurd h0 hv
  have hsurj : Function.Surjective f := by
    intro m
    obtain ⟨c, hc⟩ := hsp m
    exact ⟨algebraMap k A c, by simp only [f, LinearMap.toSpanSingleton_apply, hsmul]; exact hc⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).toModuleIso.symm

end Generic

namespace Stendhal

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

/-- With no black strands, the structure map `k → (T^λ_∅)ᵐᵒᵖ` is bijective
(`tensorProductAlgebraZeroEquiv`). -/
theorem bijective_algebraMap_tensorProductAlgebra_zero_op {I : Type} [DecidableEq I] {k : Type}
    [Field k] {ℓ : ℕ} (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) :
    Function.Bijective (algebraMap k (TensorProductAlgebra k Q Λ (0 : Multiset I))ᵐᵒᵖ) := by
  have h : ∀ c : k, algebraMap k (TensorProductAlgebra k Q Λ (0 : Multiset I))ᵐᵒᵖ c =
      MulOpposite.op ((tensorProductAlgebraZeroEquiv Q Λ).symm c) := fun c => by
    rw [MulOpposite.algebraMap_apply, ← AlgEquiv.commutes (tensorProductAlgebraZeroEquiv Q Λ).symm]
    rfl
  have hb : Function.Bijective fun c : k =>
      MulOpposite.op ((tensorProductAlgebraZeroEquiv Q Λ).symm c) :=
    MulOpposite.opEquiv.bijective.comp (tensorProductAlgebraZeroEquiv Q Λ).symm.bijective
  exact (funext h ▸ hb)

/-- The right regular module `T^λ_∅` is the regular module of `(T^λ_∅)ᵐᵒᵖ`, through `op`. -/
def rightRegularIsoOp {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (β : Multiset I) :
    ModuleCat.of (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (TensorProductAlgebra k Q Λ β) ≅
      ModuleCat.of (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ :=
  LinearEquiv.toModuleIso
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat in
/-- A right `T^λ_∅`-module of `k`-dimension one is isomorphic to `T^λ_∅`. -/
def vacuumIsoOfFinrankEqOne {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
    (M : ModuleCat.{0} (TensorProductAlgebra k Q Λ (0 : Multiset I))ᵐᵒᵖ)
    (hM : Module.finrank k M = 1) :
    M ≅ ModuleCat.of (TensorProductAlgebra k Q Λ (0 : Multiset I))ᵐᵒᵖ
      (TensorProductAlgebra k Q Λ (0 : Multiset I)) :=
  isoRegularOfFinrankEqOne (bijective_algebraMap_tensorProductAlgebra_zero_op Q Λ) M hM ≪≫
    (rightRegularIsoOp Q Λ 0).symm

open CategoryTheory.Limits CategoryTheory.Bicategory QuantumGroup KLR TwoRep
  CyclotomicAction KL3.Diagram StringDiagrams DoubleDiagram KLRAlgebra MulOpposite DG.DegreeZero

namespace SingleRed

open Pseudofunctor.StrongTrans CupCap
open scoped DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] dgDerivedTensorSignCommShift
attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

open scoped Classical

variable {I : Type} {k : Type} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 1 → I →₀ ℕ} {Λc Λc₂ : Fin 2 → I →₀ ℕ}
  {j j₂ : ℕ} {hj : j ≤ 1} {hj₂ : j₂ ≤ 1} {ν₀ ν₀₂ ν : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  {L₂ : Type} [AddCommGroup L₂] [Module (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [instP : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  [instP₂ : ∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) β)ᵐᵒᵖ)]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [Module k L₂] [IsScalarTower k (StendhalAlgebra k Q Λc₂ ν₀₂)ᵐᵒᵖ L₂]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hPo : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hL₂ : ∀ (w : Seq (stendhalWeight 2 ν₀₂)) (v : L₂), ¬ IsCapGood ν₀₂ w →
    op (cupMap k Q Λc₂ ν₀₂ (KLRAlgebra.e w)) • v = 0)
  (hκ₂ : ∀ i', IsUnit (cupScalar Q ν₀₂ i')) (hPo₂ : PullOff k Q Λc₂ ν₀₂ L₂)
  (hPL₂ : PullOffLeft k Q Λc₂ ν₀₂ L₂)
  (hfin₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  (hproj₂ : ∀ (t : Seq (stendhalWeight 2 ν₀₂)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L₂ (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc₂) t ht))))
  {C : CartanDatum I} (hRq : IsRouquierQ C Q)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hPr : CoverRelsNegligible.{0, 0, 0} Λ C hRq (coverDotCentral Λ C hRq)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := 1)) 0 :
      I ⊕ Fin 1 → ℤ) P)
  (hwf : P.WFDom)
  {P' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc j hj) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C))) k}
  (hPr' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc j hj) C hRq
    (coverDotCentral (plusLabels Λ Λc j hj) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc j hj) C)
      (cyclotomicCoverHighest (I := I) (ℓ := 1 + 2)) 0 : I ⊕ Fin (1 + 2) → ℤ) P')
  (hwf' : P'.WFDom)
  {P₂' : Presentation.{0, 0} (signature (coordinateDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
    (redWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C))) k}
  (hPr₂' : CoverRelsNegligible.{0, 0, 0} (plusLabels Λ Λc₂ j₂ hj₂) C hRq
    (coverDotCentral (plusLabels Λ Λc₂ j₂ hj₂) C hRq)
    (blockWeight (cyclotomicCoverWeightDatum (plusLabels Λ Λc₂ j₂ hj₂) C)
      (cyclotomicCoverHighest (I := I) (ℓ := 1 + 2)) 0 : I ⊕ Fin (1 + 2) → ℤ) P₂')
  (hwf₂' : P₂'.WFDom)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin 1, (Λ r i : ℤ))
  (hν₀ : ∀ i, RD.pair (RD.iY i) (ν₀.map RD.iX).sum = ∑ r : Fin 2, (Λc r i : ℤ))
  (hν₀₂ : ∀ i, RD.pair (RD.iY i) (ν₀₂.map RD.iX).sum = ∑ r : Fin 2, (Λc₂ r i : ℤ))
  (hΛ : plusLabels Λ Λc j hj = plusLabels Λ Λc₂ j₂ hj₂)
  (hw : plusWeight RD Λ₀ ν₀ = plusWeight RD Λ₀ ν₀₂) (hinst : HEq instP instP₂)
  (hνν : ν₀ = ν₀₂) (n : ℤ)

set_option hygiene false in
local notation "Tν" => TensorProductAlgebra k Q Λ ν

set_option hygiene false in
local notation "Tz" => TensorProductAlgebra k Q Λ 0

set_option hygiene false in
local notation "Vz" => (_root_.DerivedCategory.singleFunctor (ModuleCat.{0} Tzᵐᵒᵖ) 0).obj
  (ModuleCat.of Tzᵐᵒᵖ Tz)

set_option hygiene false in
local notation "Pp" => TensorProductAlgebra k Q (plusLabels Λ Λc₂ j₂ hj₂) (ν + ν₀₂)

/-- **The vacuum block isomorphism from a dimension count** (Webster, arXiv:1309.3796v3, proof
of Proposition 7.22 (c)): if `sMoveVacuumObj` has homology only in degree `m` (`hX`), of
`k`-dimension one there (`hdim`), then the S-move with the shift `[m]` fixes `T^λ_∅` on the
empty block. -/
def sMoveVacuumBlockIsoOfFinrank (m : ℤ)
    (hX : ∀ i, i ≠ m → IsZero ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} Tzᵐᵒᵖ) i).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν)))
    (hdim : Module.finrank k ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} Tzᵐᵒᵖ) m).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν)) = 1) :
    (sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν m 0).obj Vz ≅ Vz :=
  sMoveVacuumBlockIsoOfHomology hΛ hinst hνν m hX
    (vacuumIsoOfFinrankEqOne Q Λ _ hdim)

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, for the S-move
`[m] ∘ 𝕋₂ ∘ 𝕂₁`** (intermediate statement): `sMoveBlockFunctor … m ν ≅ 𝟭`, provided the S-move
of `T^λ_∅` before its shift (`sMoveVacuumObj`, `RHom(K₂, T^λ_∅ ⊗ᴸ K₁)` on the empty block) is
`k` in degree `m` and zero elsewhere: homology zero in degrees `i ≠ m` (`hX`) and of
`k`-dimension one in degree `m` (`hdim`). This is
`SingleRed.blackRegularVacuumSMoveIsoIdOfVacuumHomology` with `eH` from `hdim`
(`T^λ_∅ = k`).

Remaining inputs: `hX`, `hdim` (Proposition 7.22 (c) in the `RHom` form, at the empty block).
Route hypotheses (tracked): `hS`, those of `CupCap.coevTransData` for both caps, and `hΛ₀`.
Configuration: `hΛ`, `hw`, `hinst`, `hνν`. -/
def blackRegularVacuumSMoveIsoIdOfVacuumFinrank (m : ℤ)
    (hS : SMove.PreservesCoproductsSMove
      (dgDerivedTensor.{0} Ppᵐᵒᵖ Tνᵐᵒᵖ (sMoveCupBimodule (Q := Q) ν L hΛ hνν m))
      (CupCap.coevaluationRightAdjoint k Q Λ Λc₂ j₂ hj₂ ν ν₀₂ L₂))
    (hX : ∀ i, i ≠ m → IsZero ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} Tzᵐᵒᵖ) i).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν)))
    (hdim : Module.finrank k ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{0} Tzᵐᵒᵖ) m).obj
      (sMoveVacuumObj L L₂ hΛ hinst hνν)) = 1) :
    sMoveBlockFunctor (L := L) (L₂ := L₂) hΛ hinst hνν m ν ≅ 𝟭 _ :=
  blackRegularVacuumSMoveIsoIdOfVacuumHomology hL hQ hκ hPo hPL hfin hproj hL₂ hκ₂ hPo₂ hPL₂
    hfin₂ hproj₂ hRq hPr hwf hPr' hwf' hPr₂' hwf₂' hΛ₀ hν₀ hν₀₂ hΛ hw hinst hνν m hS hX
    (vacuumIsoOfFinrankEqOne Q Λ _ hdim)

end SingleRed

end Categorification.Stendhal
