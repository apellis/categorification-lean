/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.PartialStandardizationSingCut
import Categorification.WeightedKLR.Rigidity.BlocksStandardAssocUnit

/-!
# The standardization with singleton blocks, split at a cut, on the unit

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3 (proof
of Lemma 7.19, where the standardization with singleton blocks is computed in stages).

The standardization in stages `singStd` has the iterated unit `m ↦ 1 ⊗ (⋯ ⊗ (1 ⊗ m))`
(`singStdUnit`). Its changes of spectator preserve the unit (`singStdSpectatorEquiv_unit`), and
the comparison `singCutEquiv` of the standardization of all red strands with the partial
standardization at a cut of the standardizations of the two blocks takes the unit to the unit of
the partial standardization of the unit of the two blocks (`singCutEquiv_unit`).

## Main definitions

* `Stendhal.cutSpectUnit`: the unit of the partial standardization at a cut with a spectator.
* `Stendhal.singStdUnit`: the iterated unit of the standardization in stages.
* `Stendhal.singOuterUnit`: the unit of the standardizations of the two blocks.

## Main results

* `Stendhal.cutSpectTransport_unit`: the transported partial standardization on the unit.
* `Stendhal.singStdSpectatorEquiv_unit`: a change of spectator on the unit.
* `Stendhal.spectAssocAddEquiv_unit`: the one-step associativity with a spectator on the
  iterated unit.
* `Stendhal.singStepSecond_unit`, `Stendhal.singStepAssoc_unit`, `Stendhal.singStepTail_unit`:
  the pieces of the inductive step on the unit.
* `Stendhal.singCutEquiv_unit`: `singCutEquiv` on the unit.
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

/-- The unit `n ↦ 1 ⊗ n` of the partial standardization at a cut with a spectator. -/
def cutSpectUnit {a r : ℕ} (Λ : Fin (a + r) → I →₀ ℕ) (θ β : Multiset I) (E : AlgCat.{u} k)
    (N : ModuleCat.{u} (cutSpectAlgebra Q Λ θ β E)) (n : N) :
    (cutSpectFunctor Q Λ θ β E hQ).obj N :=
  cutStandardUnit Q Λ θ β (CutSpectInput Q Λ θ β E N) n

section Transport

variable {a r : ℕ} {Λ Λ' : Fin (a + r) → I →₀ ℕ} (hΛ : Λ = Λ') {θ θ' β β' : Multiset I}
  (hθ : θ = θ') (hβ : β = β') {E E' : AlgCat.{u} k} (φ : E →ₐ[k] E')
  {N : ModuleCat.{u} (cutSpectAlgebra Q Λ θ β E)}
  {N' : ModuleCat.{u} (cutSpectAlgebra Q Λ' θ' β' E')}

/-- **The transported partial standardization on the unit** is the unit of the transported
module. -/
theorem cutSpectTransport_unit (f : N ≃+ N')
    (hf : ∀ (x : cutSpectAlgebra Q Λ θ β E) (n : N),
      f (x • n) = cutSpectRecast Q hΛ hθ hβ φ x • f n) (n : N) :
    (cutSpectTransport Q hQ hΛ hθ hβ φ f hf).equiv (cutSpectUnit Q hQ Λ θ β E N n) =
      cutSpectUnit Q hQ Λ' θ' β' E' N' (f n) := by
  subst hΛ hθ hβ
  rfl

end Transport

/-- **The iterated unit of the standardization in stages**: `m ↦ 1 ⊗ (⋯ ⊗ (1 ⊗ m))`, the unit
of the partial standardization at the cut before the last red strand applied to the iterated
unit of the first `n - 1` red strands. -/
def singStdUnit : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) → (θ : Fin n → Multiset I) →
    (E : AlgCat.{u} k) → (M : ModuleCat.{u} (singAlg Q n Λ θ ⊗[k] E)) → M →
      (singStd Q hQ n Λ θ E).obj M
  | 0, _, _, _, _ => fun m => m
  | n + 1, Λ, θ, E, M => fun m =>
    cutSpectUnit Q hQ (a := n) (r := 1) Λ (singWeight n (θ ∘ Fin.castSucc)) (θ (Fin.last n)) E
      (singOutObj Q n Λ θ E ((singStd Q hQ n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E))).obj (singInObj Q n Λ θ E M)))
      (singStdUnit n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (AlgCat.of k (singLast Q Λ θ ⊗[k] E)) (singInObj Q n Λ θ E M) m)

/-- **A change of spectator of the standardization in stages preserves the iterated unit.** -/
theorem singStdSpectatorEquiv_unit : (n : ℕ) → (Λ : Fin n → I →₀ ℕ) →
    (θ : Fin n → Multiset I) → {E E' : AlgCat.{u} k} → (φ : E →ₐ[k] E') →
    {Z : ModuleCat.{u} (singAlg Q n Λ θ ⊗[k] E)} →
    {Z' : ModuleCat.{u} (singAlg Q n Λ θ ⊗[k] E')} →
    (F : SpectatorEquiv (singAlg Q n Λ θ) φ Z Z') → (m : Z) →
    (singStdSpectatorEquiv Q hQ n Λ θ φ F).equiv (singStdUnit Q hQ n Λ θ E Z m) =
      singStdUnit Q hQ n Λ θ E' Z' (F.equiv m)
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, Λ, θ, _, _, φ, _, _, F, m =>
    congrArg (cutSpectUnit Q hQ (a := n) (r := 1) Λ (singWeight n (θ ∘ Fin.castSucc))
        (θ (Fin.last n)) _ _)
      (singStdSpectatorEquiv_unit n (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc)
        (singLastMap Q Λ θ φ) (SpectatorEquiv.singIn Q F) m)

/-- **The unit of the standardizations of the two blocks at a cut**: the iterated unit of the
second block applied to the iterated unit of the first block. -/
def singOuterUnit (j r : ℕ) (Λ : Fin (j + r) → I →₀ ℕ) (θ : Fin (j + r) → Multiset I)
    (E : AlgCat.{u} k)
    (Z : ModuleCat.{u} (singAlg Q j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) ⊗[k]
        (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
          AlgCat.{u} k))) (m : Z) : (singOuter Q hQ j r Λ θ E).obj Z :=
  singStdUnit Q hQ r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) _ _
    (singStdUnit Q hQ j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) _ Z m)

/-- The base case of `singCutEquiv_unit`: an empty second block. -/
theorem singCutEquivZero_unit (j : ℕ) (Λ : Fin (j + 0) → I →₀ ℕ)
    (θ : Fin (j + 0) → Multiset I) (E : AlgCat.{u} k)
    (Z : ModuleCat.{u} (singAlg Q j (Λ ∘ Fin.castAdd 0) (θ ∘ Fin.castAdd 0) ⊗[k]
      (AlgCat.of k (singAlg Q 0 (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
        AlgCat.{u} k))) (m : Z) :
    (singCutEquivZero Q hQ j Λ θ E Z).equiv (singStdUnit Q hQ (j + 0) Λ θ E
        ((ModuleCat.restrictScalars.{u} (singSplit Q j 0 Λ θ E).toRingHom).obj Z) m) =
      cutSpectUnit Q hQ (a := j) (r := 0) Λ _ _ E ((singOuter Q hQ j 0 Λ θ E).obj Z)
        (singOuterUnit Q hQ j 0 Λ θ E Z m) := by
  have h : (singZeroSpect Q hQ j Λ θ E Z).equiv (singStdUnit Q hQ j _ _ E
      ((ModuleCat.restrictScalars.{u} (singSplit Q j 0 Λ θ E).toRingHom).obj Z) m) =
      singStdUnit Q hQ j _ _ _ Z m :=
    singStdSpectatorEquiv_unit Q hQ j (Λ ∘ Fin.castAdd 0) (θ ∘ Fin.castAdd 0) (E := E)
      _ (Z := (ModuleCat.restrictScalars.{u} (singSplit Q j 0 Λ θ E).toRingHom).obj Z) (Z' := Z)
      _ m
  exact congrArg (cutSpectUnit Q hQ (a := j) (r := 0) Λ _ _ E _) h

section Spect

variable {a m : ℕ} (Λ : Fin (a + (m + 1)) → I →₀ ℕ) (θ β γ : Multiset I) (E : AlgCat.{u} k)
  (N : ModuleCat.{u} (blocksSpectAlgebra Q Λ θ β γ E))

set_option hygiene false in
local notation "ΛL" => Λ ∘ Fin.cast (Nat.add_assoc a m 1)
set_option hygiene false in
local notation "ΛA" => blocksLeftLabels (a := a) (m := m) (r := 1) ΛL
set_option hygiene false in
local notation "Lst" => blocksLastAlgebra (a := a) (m := m) (r := 1) Q ΛL γ
set_option hygiene false in
local notation "Hd" => TensorProductAlgebra k Q (Λ ∘ Fin.castAdd (m + 1)) θ

/-- The semiring structure of the algebra of three blocks, through its ring structure. -/
private abbrev blocksNonAssocSemiringU :
    NonAssocSemiring (blocksFactorAlgebra (a := a) (m := m) (r := 1) Q Λ θ β γ) :=
  Semiring.toNonAssocSemiring

attribute [local instance high] blocksNonAssocSemiringU

/-- **The one-step associativity with a spectator on the iterated unit**: `1 ⊗ (1 ⊗ n)` (first
cut first) goes to `1 ⊗ (1 ⊗ n)` (second cut first). -/
theorem spectAssocAddEquiv_unit (n : N) :
    spectAssocAddEquiv Q Λ θ β γ E hQ N
        (cutSpectUnit Q hQ (a := a + m) (r := 1) ΛL (θ + β) γ E (spectLeftMid hQ N)
          (cutSpectUnit Q hQ (a := a) (r := m) ΛA θ β (AlgCat.of k (Lst ⊗[k] E))
            (spectLeftInput Q Λ θ β γ E N) n)) =
      cutSpectUnit Q hQ (a := a) (r := m + 1) Λ θ (β + γ) E (spectRightMid hQ N)
        (cutSpectUnit Q hQ (a := m) (r := 1) (Λ ∘ Fin.natAdd a) β γ (AlgCat.of k (Hd ⊗[k] E))
          (spectRightInput Q Λ θ β γ E N) n) :=
  congrArg (cutStandardMap Q Λ θ (β + γ) _)
    (blocksStandardAssocEquiv_unit Q Λ θ β γ (SpectBlocks Q Λ θ β γ E N) hQ n)

end Spect

section Step

variable (j r : ℕ) (Λ : Fin (j + (r + 1)) → I →₀ ℕ) (θ : Fin (j + (r + 1)) → Multiset I)
  (E : AlgCat.{u} k)
  (Z : ModuleCat.{u} (singAlg Q j (Λ ∘ Fin.castAdd (r + 1)) (θ ∘ Fin.castAdd (r + 1)) ⊗[k]
    (AlgCat.of k (singAlg Q (r + 1) (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
      AlgCat.{u} k)))

set_option hygiene false in
local notation "Λc" => Λ ∘ Fin.castSucc
set_option hygiene false in
local notation "θc" => θ ∘ Fin.castSucc
set_option hygiene false in
local notation "Es" => cutLastSpect Q (j + r) Λ (θ (Fin.last (j + r))) E
set_option hygiene false in
local notation "θ0" => singWeight j (θc ∘ Fin.castAdd r)
set_option hygiene false in
local notation "βs" => singWeight r (θc ∘ Fin.natAdd j)
set_option hygiene false in
local notation "γs" => θ (Fin.last (j + r))
set_option hygiene false in
local notation "ΛA" => blocksLeftLabels (a := j) (m := r) (r := 1)
  (Λ ∘ Fin.cast (Nat.add_assoc j r 1))
set_option hygiene false in
local notation "EL" => (AlgCat.of k (blocksLastAlgebra (a := j) (m := r) (r := 1) Q
  (Λ ∘ Fin.cast (Nat.add_assoc j r 1)) γs ⊗[k] E) : AlgCat.{u} k)

variable {Q hQ j r Λ θ E Z} in
/-- **The left side of the inductive step on the unit**: if the induction hypothesis preserves
the unit, the identification with the left side of the one-step associativity takes the unit
to the iterated unit. -/
theorem singStepSecond_unit
    (ih : IntertwiningEquiv (singWeightCast Q j r Λc θc Es).toRingHom
      ((singStd Q hQ (j + r) Λc θc Es).obj
        ((ModuleCat.restrictScalars.{u} (singSplit Q j r Λc θc Es).toRingHom).obj
          (singStepZ Q j r Λ θ E Z)))
      ((cutSpectFunctor (a := j) (r := r) Q Λc θ0 βs Es hQ).obj
        (singStepOuter Q hQ j r Λ θ E Z)))
    (hih : ∀ m : Z, ih.equiv (singStdUnit Q hQ (j + r) Λc θc Es
        ((ModuleCat.restrictScalars.{u} (singSplit Q j r Λc θc Es).toRingHom).obj
          (singStepZ Q j r Λ θ E Z)) m) =
      cutSpectUnit Q hQ (a := j) (r := r) Λc θ0 βs Es (singStepOuter Q hQ j r Λ θ E Z)
        (singOuterUnit Q hQ j r Λc θc Es (singStepZ Q j r Λ θ E Z) m)) (m : Z) :
    (singStepSecond ih).equiv ((singStepCross Q hQ j r Λ θ E Z).equiv
        (singStdUnit Q hQ (j + (r + 1)) Λ θ E
          ((ModuleCat.restrictScalars.{u} (singSplit Q j (r + 1) Λ θ E).toRingHom).obj Z) m)) =
      cutSpectUnit Q hQ (a := j + r) (r := 1) (Λ ∘ Fin.cast (Nat.add_assoc j r 1)) (θ0 + βs) γs
        E (spectLeftMid hQ (singStepN Q hQ j r Λ θ E Z))
        (cutSpectUnit Q hQ (a := j) (r := r) ΛA θ0 βs EL
          (spectLeftInput Q Λ θ0 βs γs E (singStepN Q hQ j r Λ θ E Z))
          (singOuterUnit Q hQ j r Λc θc Es (singStepZ Q j r Λ θ E Z) m)) := by
  change (singStepSecond ih).equiv (cutSpectUnit Q hQ (a := j + r) (r := 1) Λ
    (singWeight (j + r) θc) γs E
    (cutLastObj Q (j + r) Λ (singWeight (j + r) θc) γs E (singStepX Q hQ j r Λ θ E Z))
    (singStdUnit Q hQ (j + r) Λc θc Es (singStepA Q j r Λ θ E Z) m)) = _
  refine (cutSpectTransport_unit Q hQ _ _ _ _ _ _ _).trans ?_
  refine congrArg (cutSpectUnit Q hQ (a := j + r) (r := 1) (Λ ∘ Fin.cast (Nat.add_assoc j r 1))
    (θ0 + βs) γs E _) ?_
  have hs := singStdSpectatorEquiv_unit Q hQ (j + r) Λc θc (AlgHom.id k Es)
    (singStepInSpect Q j r Λ θ E Z) (show singStepA Q j r Λ θ E Z from m)
  have hf : singStepFirst ih (singStdUnit Q hQ (j + r) Λc θc Es (singStepA Q j r Λ θ E Z) m) =
      cutSpectUnit Q hQ (a := j) (r := r) Λc θ0 βs Es (singStepLeftIn Q hQ j r Λ θ E Z)
        (singOuterUnit Q hQ j r Λc θc Es (singStepZ Q j r Λ θ E Z) m) := by
    change singStepLeftInput Q hQ j r Λ θ E Z (ih.equiv ((singStdSpectatorEquiv Q hQ (j + r)
      Λc θc (AlgHom.id k Es) (singStepInSpect Q j r Λ θ E Z)).equiv
        (singStdUnit Q hQ (j + r) Λc θc Es (singStepA Q j r Λ θ E Z) m))) = _
    rw [hs, hih]
    rfl
  change (singStepCrossFirst Q hQ j r Λ θ E Z).equiv
    (singStepFirst ih (singStdUnit Q hQ (j + r) Λc θc Es (singStepA Q j r Λ θ E Z) m)) = _
  exact (congrArg (singStepCrossFirst Q hQ j r Λ θ E Z).equiv hf).trans
    (cutSpectTransport_unit Q hQ _ _ _ _ _ _ _)

/-- The one-step associativity of the inductive step on the iterated unit. -/
theorem singStepAssoc_unit (y : singStepN Q hQ j r Λ θ E Z) :
    (singStepAssoc Q hQ j r Λ θ E Z).equiv
        (cutSpectUnit Q hQ (a := j + r) (r := 1) (Λ ∘ Fin.cast (Nat.add_assoc j r 1)) (θ0 + βs)
          γs E (spectLeftMid hQ (singStepN Q hQ j r Λ θ E Z))
          (cutSpectUnit Q hQ (a := j) (r := r) ΛA θ0 βs EL
            (spectLeftInput Q Λ θ0 βs γs E (singStepN Q hQ j r Λ θ E Z)) y)) =
      cutSpectUnit Q hQ (a := j) (r := r + 1) Λ θ0 (βs + γs) E
        (spectRightMid hQ (singStepN Q hQ j r Λ θ E Z))
        (cutSpectUnit Q hQ (a := r) (r := 1) (Λ ∘ Fin.natAdd j) βs γs
          (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd (r + 1)) θ0 ⊗[k] E))
          (spectRightInput Q Λ θ0 βs γs E (singStepN Q hQ j r Λ θ E Z)) y) :=
  spectAssocAddEquiv_unit Q hQ Λ θ0 βs γs E (singStepN Q hQ j r Λ θ E Z) y

/-- The tail of the step before the outer stage, unfolded. -/
theorem singTailChain_apply (x : (cutSpectFunctor (a := r) (r := 1) Q (Λ ∘ Fin.natAdd j) βs γs
      (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd (r + 1)) θ0 ⊗[k] E)) hQ).obj
        (spectRightInput Q Λ θ0 βs γs E (singStepN Q hQ j r Λ θ E Z))) :
    (singTailChain Q hQ j r Λ θ E Z).equiv x = (singTailFourth Q hQ j r Λ θ E Z).equiv
      ((singTailCross Q hQ j r Λ θ E Z).equiv ((singTailThird Q hQ j r Λ θ E Z).equiv x)) :=
  rfl

/-- The right side of the inductive step on the iterated unit. -/
theorem singStepTail_unit (m : Z) :
    (singStepTail Q hQ j r Λ θ E Z).equiv
        (cutSpectUnit Q hQ (a := j) (r := r + 1) Λ θ0 (βs + γs) E
          (spectRightMid hQ (singStepN Q hQ j r Λ θ E Z))
          (cutSpectUnit Q hQ (a := r) (r := 1) (Λ ∘ Fin.natAdd j) βs γs
            (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd (r + 1)) θ0 ⊗[k] E))
            (spectRightInput Q Λ θ0 βs γs E (singStepN Q hQ j r Λ θ E Z))
            (singOuterUnit Q hQ j r Λc θc Es (singStepZ Q j r Λ θ E Z) m))) =
      cutSpectUnit Q hQ (a := j) (r := r + 1) Λ _ _ E ((singOuter Q hQ j (r + 1) Λ θ E).obj Z)
        (singOuterUnit Q hQ j (r + 1) Λ θ E Z m) := by
  refine (cutSpectTransport_unit Q hQ _ _ _ _ _ _ _).trans ?_
  refine congrArg (cutSpectUnit Q hQ (a := j) (r := r + 1) Λ _ _ E _) ?_
  have h3 : (singTailHead Q hQ j r Λ θ E Z).equiv
      (singStdUnit Q hQ j _ _ _ (singStepZ Q j r Λ θ E Z) m) = singStdUnit Q hQ j _ _ _ Z m :=
    singStdSpectatorEquiv_unit Q hQ j _ _ _ (Z := singStepZ Q j r Λ θ E Z) (Z' := Z) _ m
  have h2 := singStdSpectatorEquiv_unit Q hQ r _ _ _ (singTailMid Q hQ j r Λ θ E Z)
    (singStdUnit Q hQ j _ _ _ (singStepZ Q j r Λ θ E Z) m)
  have h4 : (singTailFourth Q hQ j r Λ θ E Z).equiv (singStdUnit Q hQ (r + 1) _ _ _
      (singTailW₀ Q hQ j r Λ θ E Z) (singStdUnit Q hQ j _ _ _ Z m)) =
      singStdUnit Q hQ (r + 1) _ _ _ _ (singStdUnit Q hQ j _ _ _ Z m) :=
    singStdSpectatorEquiv_unit Q hQ (r + 1) _ _ _ (Z := singTailW₀ Q hQ j r Λ θ E Z) _ _
  have h5 : (singTailThird Q hQ j r Λ θ E Z).equiv
      (cutSpectUnit Q hQ (a := r) (r := 1) (Λ ∘ Fin.natAdd j) βs γs
        (AlgCat.of k (TensorProductAlgebra k Q (Λ ∘ Fin.castAdd (r + 1)) θ0 ⊗[k] E))
        (spectRightInput Q Λ θ0 βs γs E (singStepN Q hQ j r Λ θ E Z))
        (singOuterUnit Q hQ j r Λc θc Es (singStepZ Q j r Λ θ E Z) m)) =
      cutSpectUnit Q hQ (a := r) (r := 1) (Λ ∘ Fin.natAdd j) _ _ _
        (singTailInner Q hQ j r Λ θ E Z)
        (singStdUnit Q hQ r _ _ _ (singTailW Q hQ j r Λ θ E Z) (singStdUnit Q hQ j _ _ _ Z m)) :=
    (cutSpectTransport_unit Q hQ _ _ _ _ _ _ _).trans
      (congrArg (cutSpectUnit Q hQ (a := r) (r := 1) (Λ ∘ Fin.natAdd j) _ _ _ _)
        (h2.trans (congrArg _ h3)))
  refine (singTailChain_apply Q hQ j r Λ θ E Z _).trans ?_
  exact (congrArg (fun x => (singTailFourth Q hQ j r Λ θ E Z).equiv
    ((singTailCross Q hQ j r Λ θ E Z).equiv x)) h5).trans h4

/-- `singCutEquiv` at `r + 1`, unfolded. -/
theorem singCutEquiv_succ_apply (x : (singStd Q hQ (j + (r + 1)) Λ θ E).obj
      ((ModuleCat.restrictScalars.{u} (singSplit Q j (r + 1) Λ θ E).toRingHom).obj Z)) :
    (singCutEquiv Q hQ j (r + 1) Λ θ E Z).equiv x =
      (singStepTail Q hQ j r Λ θ E Z).equiv ((singStepAssoc Q hQ j r Λ θ E Z).equiv
        ((singStepSecond (singCutEquiv Q hQ j r Λc θc Es (singStepZ Q j r Λ θ E Z))).equiv
          ((singStepCross Q hQ j r Λ θ E Z).equiv x))) :=
  congrArg (fun e => IntertwiningEquiv.equiv e x) (singCutEquiv.eq_2 Q hQ j E r Λ θ Z)

end Step

/-- **The comparison `singCutEquiv` on the unit**: the iterated unit of the standardization of
all `j + r` red strands goes to the unit of the partial standardization at the cut of the
unit of the standardizations of the two blocks. -/
theorem singCutEquiv_unit (j : ℕ) : (r : ℕ) → (Λ : Fin (j + r) → I →₀ ℕ) →
    (θ : Fin (j + r) → Multiset I) → (E : AlgCat.{u} k) →
    (Z : ModuleCat.{u} (singAlg Q j (Λ ∘ Fin.castAdd r) (θ ∘ Fin.castAdd r) ⊗[k]
      (AlgCat.of k (singAlg Q r (Λ ∘ Fin.natAdd j) (θ ∘ Fin.natAdd j) ⊗[k] E) :
        AlgCat.{u} k))) → (m : Z) →
    (singCutEquiv Q hQ j r Λ θ E Z).equiv (singStdUnit Q hQ (j + r) Λ θ E
        ((ModuleCat.restrictScalars.{u} (singSplit Q j r Λ θ E).toRingHom).obj Z) m) =
      cutSpectUnit Q hQ (a := j) (r := r) Λ _ _ E ((singOuter Q hQ j r Λ θ E).obj Z)
        (singOuterUnit Q hQ j r Λ θ E Z m)
  | 0, Λ, θ, E, Z, m => singCutEquivZero_unit Q hQ j Λ θ E Z m
  | r + 1, Λ, θ, E, Z, m => by
    refine (singCutEquiv_succ_apply Q hQ j r Λ θ E Z _).trans ?_
    have h2 := singStepSecond_unit
      (ih := singCutEquiv Q hQ j r (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc) _
        (singStepZ Q j r Λ θ E Z))
      (fun m => singCutEquiv_unit j r (Λ ∘ Fin.castSucc) (θ ∘ Fin.castSucc) _
        (singStepZ Q j r Λ θ E Z) m) m
    exact (congrArg (fun y => (singStepTail Q hQ j r Λ θ E Z).equiv
      ((singStepAssoc Q hQ j r Λ θ E Z).equiv y)) h2).trans
      ((congrArg (singStepTail Q hQ j r Λ θ E Z).equiv
        (singStepAssoc_unit Q hQ j r Λ θ E Z _)).trans
        (singStepTail_unit Q hQ j r Λ θ E Z m))

end Categorification.Stendhal
