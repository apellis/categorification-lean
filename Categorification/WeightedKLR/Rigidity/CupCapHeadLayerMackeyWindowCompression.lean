/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCutAction

/-!
# Compression of the full window action

For the trace of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the kernel of the
compatible-loading projector on each induction is a window submodule. Consequently
multiplying by an arbitrary window diagram and then projecting agrees with the action
of that diagram in the ordered Mackey quotient, including between different loadings.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {a b : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + b) → I →₀ ℕ) (θ β : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd b)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight b β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "N₀" => CutInput Q Λ θ β N

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν')

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)

variable (hQ : KLRSymm Q)

variable {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W) (c : ℕ)

set_option hygiene false in
local notation "A₂" => cutInputOrderedNestedAct Q Λ θ β N q t h hQ h₁ c

variable (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
  (s : Seq (r.val.α + r.val.β)) (u : Shuffle (Seq.card_add' r.val.α r.val.β))

set_option hygiene false in
local notation "C" => ↥(MackeyWindowFixedCoef (Q := S) r.val F s u)
set_option hygiene false in
local notation "J" => Ind S r.val.γ r.val.δ C

set_option hygiene false in
local notation "Tw" => cutInputOrderedWindowLoadings θ β q t h h₁ r s

/-- The kernel of the explicit compatible-window projector is stable under every window diagram. -/
theorem cutInputOrderedWindow_ker_smul (d : KLRAlgebra k S (r.val.γ + r.val.δ)) (v : J)
    (hv : eSum S Tw • v = 0) : eSum S Tw • (d • v) = 0 := by
  have he := cutInputOrderedWindow_eq_zero_iff Q Λ θ β N q t h h₁ r s u hQ
  exact (he (d • v)).1 ((cutInputOrderedWindowMap_smul Q Λ θ β N q t h hQ h₁ c r s u d v).trans
    ((congrArg (A₂ (castAlg S r.val.h₁ (e s) ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W))
      ((he v).2 hv)).trans (map_zero _)))

/-- Compression before a window diagram gives the same result after projection as
the full diagram. This applies even when the diagram changes the window loading. -/
theorem cutInputOrderedWindow_compress (d : KLRAlgebra k S (r.val.γ + r.val.δ)) (v : J) :
    eSum S Tw • (d • (eSum S Tw • v)) = eSum S Tw • (d • v) := by
  let P := eSum S Tw
  have hp₁ : P • (P • v) = P • v :=
    (smul_smul P P v).trans (congrArg (· • v) (eSum_idem (Q := S) Tw).eq)
  have hp : P • (P • v - v) = 0 := (smul_sub P (P • v) v).trans (sub_eq_zero.2 hp₁)
  have he := cutInputOrderedWindow_ker_smul Q Λ θ β N q t h hQ h₁ c r s u d (P • v - v) hp
  simpa only [smul_sub, sub_eq_zero] using he

set_option hygiene false in
local notation "P" => DistribSMul.toLinearMap k J (eSum S Tw)
set_option hygiene false in
local notation "E" => cutInputOrderedWindowRangeEquiv Q Λ θ β N q t h h₁ r s u hQ

/-- Under the loading range equivalence the partial-standardization action is
the compressed full window action on the window-induced summand. -/
theorem cutInputOrderedWindowRangeEquiv_smul (d : KLRAlgebra k S (r.val.γ + r.val.δ))
    (y : LinearMap.range P) :
    (E ((P).rangeRestrict (d • y.val))).val =
      A₂ (castAlg S r.val.h₁ (e s) ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W) (E y).val := by
  obtain ⟨v, hv⟩ := y.property
  have hy : (P).rangeRestrict v = y := Subtype.ext hv
  have he : (P).rangeRestrict (d • y.val) = (P).rangeRestrict (d • v) := Subtype.ext
    ((congrArg (fun x : J => eSum S Tw • (d • x)) hv.symm).trans
      (cutInputOrderedWindow_compress Q Λ θ β N q t h hQ h₁ c r s u d v))
  have eval := cutInputOrderedWindowRangeEquiv_apply Q Λ θ β N q t h h₁ r s u hQ
  have hleft := congrArg Subtype.val ((congrArg E he).trans (eval (d • v)))
  have hright := congrArg Subtype.val ((congrArg E hy.symm).trans (eval v))
  exact hleft.trans ((cutInputOrderedWindowMap_smul Q Λ θ β N q t h hQ h₁ c r s u d v).trans
    (congrArg (A₂ (castAlg S r.val.h₁ (e s) ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W)) hright.symm))

end Categorification.Stendhal.CupCap
