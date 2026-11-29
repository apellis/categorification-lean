/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.SingCutEquivUnit
import Categorification.WeightedKLR.RedStrands.PartialStandardizationPlusOuterCut

/-!
# The outer standardizations of `S_+` on the unit

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3 (proof
of Lemma 7.19 (K), where `S_+(Z ⊠ L)` is compared with the partial standardization of the
standardizations of the two blocks of `Z`).

The standardization in stages of a tensor isomorphism `M ⊗ L ≅ P` takes the iterated unit
`1 ⊗ (⋯ ⊗ (1 ⊗ m)) ⊗ v` to the iterated unit of the image of `m ⊗ v`
(`singStdTensorEquiv_unit`). Hence the identification `cutPairEquiv` of the standardizations of
the two blocks with `plusOuterPair` and the identification `plusOuterTensorEquiv` of
`plusOuterPair Z ⊠ L` with the outer standardizations of `Z ⊠ L` preserve the iterated units
(`cutPairEquiv_unit`, `plusOuterTensorEquiv_unit`).

## Main results

* `Stendhal.singStdTensorEquiv_unit`.
* `Stendhal.CupCap.cutPairEquiv_unit`, `Stendhal.CupCap.plusOuterTensorEquiv_unit`.
-/

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace Categorification.Stendhal

open CategoryTheory KLR KLRAlgebra TypeA
open scoped TensorProduct

attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower

variable {I k : Type u} [DecidableEq I] [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : KLRSymm Q)

section Tensor

variable {B : AlgCat.{u} k} {L : Type u} [AddCommGroup L] [Module k L] [Module B L]

/-- **The standardization in stages of a tensor isomorphism on the iterated unit**:
`(1 ⊗ (⋯ ⊗ (1 ⊗ m))) ⊗ v` goes to the iterated unit of the image of `m ⊗ v`. -/
theorem singStdTensorEquiv_unit : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    {C E : AlgCat.{u} k} → (ψ : C ⊗[k] B →ₐ[k] E) →
    {M : ModuleCat.{u} (singAlg Q n Λ θ ⊗[k] C)} → {P : ModuleCat.{u} (singAlg Q n Λ θ ⊗[k] E)} →
    (F : TensorSpectatorEquiv (singAlg Q n Λ θ) C B E ψ M L P) → (m : M) → (v : L) →
    (singStdTensorEquiv Q hQ n Λ θ ψ F).equiv (singStdUnit Q hQ n Λ θ C M m ⊗ₜ[k] v) =
      singStdUnit Q hQ n Λ θ E P (F.equiv (m ⊗ₜ[k] v))
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, Λ, θ, _, _, ψ, _, _, F, m, v =>
    congrArg (cutSpectUnit Q hQ (a := n) (r := 1) Λ (singWeight n (θ ∘ Fin.castSucc))
        (θ (Fin.last n)) _ _)
      (singStdTensorEquiv_unit n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (singTensorMap Q Λ θ ψ) (TensorSpectatorEquiv.singIn Q F) m v)

end Tensor

namespace CupCap

section Pair

variable {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ) (j : ℕ) (hj : j ≤ ℓ) (θ : Fin (j + (ℓ - j)) → Multiset I)

set_option hygiene false in
local notation "Λ'" => Λ ∘ Fin.cast (Nat.add_sub_of_le hj)
set_option hygiene false in
local notation "Sh" => singAlg Q j (Λ' ∘ Fin.castAdd (ℓ - j)) (θ ∘ Fin.castAdd (ℓ - j))
set_option hygiene false in
local notation "St" => singAlg Q (ℓ - j) (Λ' ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)
set_option hygiene false in
local notation "Kk" => (AlgCat.of k k : AlgCat.{u} k)

variable (Z : ModuleCat.{u} (Sh ⊗[k] St))

/-- **`cutPairEquiv` on the unit**: the unit of the standardizations of the two blocks (with
the trivial spectator) goes to the iterated unit of `plusOuterPair`. -/
theorem cutPairEquiv_unit (z : Z) :
    cutPairEquiv Q hQ Λ j hj θ Z
        (singOuterUnit Q hQ j (ℓ - j) Λ' θ Kk (cutPairZ Q Λ j hj θ Z) z) =
      singStdUnit Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) _ _
        (singStdUnit Q hQ j (Λ' ∘ Fin.castAdd (ℓ - j)) (θ ∘ Fin.castAdd (ℓ - j)) St Z z) :=
  (singStdSpectatorEquiv_unit Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j)
      (cutPairRidHead Q Λ j hj θ) (cutPairMid Q hQ Λ j hj θ Z) _).trans
    (congrArg (singStdUnit Q hQ (ℓ - j) (Λ' ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) _ _)
      (singStdSpectatorEquiv_unit Q hQ j (Λ' ∘ Fin.castAdd (ℓ - j)) (θ ∘ Fin.castAdd (ℓ - j))
        (cutPairRidLast Q Λ j hj θ) (Z := cutPairZ Q Λ j hj θ Z) (Z' := Z)
        ⟨AddEquiv.refl _, fun _ _ => rfl⟩ z))

end Pair

section Outer

variable {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ) (j : ℕ) (hj : j ≤ ℓ)
  (β : Multiset I) (θh : Fin j → Multiset I) (θt : Fin (ℓ - j) → Multiset I)

set_option hygiene false in
local notation "Hd" => TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) (singWeight j θh)
set_option hygiene false in
local notation "Cp" => TensorProductAlgebra k Q Λc β
set_option hygiene false in
local notation "Sh" => singAlg Q j (Λ ∘ Fin.castLE hj) θh
set_option hygiene false in
local notation "St" => singAlg Q (ℓ - j) (plusTailLabels Λ j hj) θt

variable (Z : ModuleCat.{u} (Sh ⊗[k] St)) (L : Type u) [AddCommGroup L] [Module k L]
  [Module Cp L] [IsScalarTower k Cp L]

/-- **`plusOuterTensorEquiv` on the unit**: `(1 ⊗ (1 ⊗ z)) ⊠ v` goes to the iterated unit
`1 ⊗ (1 ⊗ (z ⊠ v))` of the outer standardizations of `Z ⊠ L`. -/
theorem plusOuterTensorEquiv_unit (z : Z) (v : L) :
    plusOuterTensorEquiv Q hQ Λ Λc j hj β θh θt Z L (midSpectTmul (k := k)
        (singStdUnit Q hQ (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k Hd) _
          (singStdUnit Q hQ j (Λ ∘ Fin.castLE hj) θh St Z z)) v) =
      singStdUnit Q hQ (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k (Hd ⊗[k] Cp)) _
        (singStdUnit Q hQ j (Λ ∘ Fin.castLE hj) θh (AlgCat.of k (Cp ⊗[k] St))
          (plusTensorInput Q Λ Λc j hj β θh θt Z L) (midSpectTmul (k := k) z v)) :=
  (singStdTensorEquiv_unit Q hQ (ℓ - j) (plusTailLabels Λ j hj) θt
      (plusTensorMid Q Λ Λc j hj β θh) (plusTensorSecondIn Q hQ Λ Λc j hj β θh θt Z L) _ v).trans
    (congrArg (singStdUnit Q hQ (ℓ - j) (plusTailLabels Λ j hj) θt (AlgCat.of k (Hd ⊗[k] Cp)) _)
      (singStdTensorEquiv_unit Q hQ j (Λ ∘ Fin.castLE hj) θh (plusTensorSwap Q Λ Λc j hj β θt)
        (plusTensorFirstIn Q Λ Λc j hj β θh θt Z L) z v))

end Outer

end CupCap

end Categorification.Stendhal
