/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyInnerSum
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCutAction

/-!
# The prefix loading and the window on the window-induced pieces

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: on the
window-induced piece of a prefix shuffle `u` and a prefix loading `s` of an inner Mackey
term, an element `e(s') ⊗ d` of the top parabolic of the second cut acts by `d` on the
window induction if `s' = s`, and by zero otherwise (`mackeyWindowShuffleMap_fixed_smul`).
The same holds on the inner Mackey layer (`indTopAct_cutInputWindowLayerMap`) and on the nested
ordered layer of partial standardization (`cutInputOrderedNestedAct_window`).

So the window, which acts through the prefix loading of the outer loading followed by the
window element, kills every piece whose prefix loading is different, and acts on the
remaining pieces through window induction.

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open Equiv TypeA MulOpposite
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {p W a b : Multiset I} (r : MackeyQuad p W a b)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR Q a b) N]
  (hsym : KLRSymm Q)

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower

include hsym in
/-- **On the piece of the prefix loading `s`, `e(s') ⊗ d` acts by `d` if `s' = s` and by zero
otherwise.** -/
theorem mackeyWindowShuffleMap_fixed_smul (s s' : Seq (r.α + r.β))
    (u : Shuffle (Seq.card_add' r.α r.β)) (d : KLRAlgebra k Q (r.γ + r.δ))
    (v : Ind Q r.γ r.δ (MackeyWindowFixedCoef (Q := Q) r N s u)) :
    (castAlg Q r.h₁ (e s') ⊗ₜ castAlg Q r.h₂ d : TensorKLR Q p W) •
        mackeyWindowShuffleMap r N u (BalancedTensor.mapRight (k := k)
          (M := IndBimod Q r.γ r.δ) (B := KLRAlgebra k Q (r.γ + r.δ))
          (MackeyWindowFixedCoef (Q := Q) r N s u).subtype v) =
      if s' = s then mackeyWindowShuffleMap r N u (BalancedTensor.mapRight (k := k)
          (M := IndBimod Q r.γ r.δ) (B := KLRAlgebra k Q (r.γ + r.δ))
          (MackeyWindowFixedCoef (Q := Q) r N s u).subtype (d • v))
      else 0 := by
  let m := BalancedTensor.mapRight (k := k) (M := IndBimod Q r.γ r.δ)
    (B := KLRAlgebra k Q (r.γ + r.δ)) (MackeyWindowFixedCoef (Q := Q) r N s u).subtype
  let g := mackeyWindowShuffleMap (Q := Q) r N u
  have he : (castAlg Q r.h₁ (e s) ⊗ₜ (1 : KLRAlgebra k Q W) : TensorKLR Q p W) • g (m v) =
      g (m v) := (mackeyWindowShuffleMap_fixed_iff r N hsym s u (m v)).2 ⟨v, rfl⟩
  have h1 : (castAlg Q r.h₁ (e s') ⊗ₜ castAlg Q r.h₂ d : TensorKLR Q p W) =
      ((1 : KLRAlgebra k Q p) ⊗ₜ castAlg Q r.h₂ d) *
        (castAlg Q r.h₁ (e s') ⊗ₜ (1 : KLRAlgebra k Q W)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have h2 : (castAlg Q r.h₁ (e s') ⊗ₜ (1 : KLRAlgebra k Q W) : TensorKLR Q p W) • g (m v) =
      if s' = s then g (m v) else 0 := by
    conv_lhs => rw [← he]
    rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, e_mul_e, mul_one]
    split_ifs with hs
    · subst hs
      exact he
    · rw [map_zero, TensorProduct.zero_tmul, zero_smul]
  change _ • g (m v) = if s' = s then g (m (d • v)) else 0
  rw [h1, mul_smul, h2]
  split_ifs
  · rw [map_smul, mackeyWindowShuffleMap_smul]
  · rw [smul_zero]

end Categorification.KLR.KLRAlgebra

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
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν') (hQ : KLRSymm Q)
  {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W) (c : ℕ)
  (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
  (s : Seq (r.val.α + r.val.β)) (u : Shuffle (Seq.card_add' r.val.α r.val.β))

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)
set_option hygiene false in
local notation "C" => ↥(MackeyWindowFixedCoef (Q := S) r.val F s u)
set_option hygiene false in
local notation "J" => Ind S r.val.γ r.val.δ C
set_option hygiene false in
local notation "win" => cutInputWindowLayerMap Q Λ θ β N q t h₁ r s u
set_option hygiene false in
local notation "π" => cutInputOrderedNestedMap Q Λ θ β N q t h p.card c
set_option hygiene false in
local notation "A₂" => cutInputOrderedNestedAct Q Λ θ β N q t h hQ h₁ c

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hQ in
/-- On the inner Mackey layer, `e(s') ⊗ d` acts on the window-induced piece of `s` by `d` if
`s' = s` and by zero otherwise. -/
theorem indTopAct_cutInputWindowLayerMap (s' : Seq (r.val.α + r.val.β))
    (d : KLRAlgebra k S (r.val.γ + r.val.δ)) (v : J) :
    indTopAct h₁ F c (castAlg S r.val.h₁ (e s') ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W)
        (win v) = if s' = s then win (d • v) else 0 := by
  let m := BalancedTensor.mapRight (k := k) (M := IndBimod S r.val.γ r.val.δ)
    (B := KLRAlgebra k S (r.val.γ + r.val.δ)) (MackeyWindowFixedCoef (Q := S) r.val F s u).subtype
  let g := mackeyWindowShuffleMap (Q := S) r.val F u
  let i := indMackeyLeftMap (Q := S) h₁ F r.val r.property
  have hk := mackeyWindowShuffleMap_fixed_smul (Q := S) r.val F (cutStendhalQ_symm Q Λ hQ)
    s s' u d v
  have h2 := indMackeyLeftMap_smul (Q := S) h₁ F r.val r.property
    (castAlg S r.val.h₁ (e s') ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W) (g (m v))
  refine h2.symm.trans ((congrArg i hk).trans ?_)
  split_ifs
  · rfl
  · exact map_zero i

/-- On the nested ordered layer of partial standardization, `e(s') ⊗ d` acts on the image of
the window-induced piece of `s` by `d` if `s' = s` and by zero otherwise. -/
theorem cutInputOrderedNestedAct_window (s' : Seq (r.val.α + r.val.β))
    (d : KLRAlgebra k S (r.val.γ + r.val.δ)) (v : J) :
    A₂ (castAlg S r.val.h₁ (e s') ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W) (π (win v)) =
      if s' = s then π (win (d • v)) else 0 := by
  refine (cutInputOrderedNestedMap_indTopAct Q Λ θ β N q t h hQ h₁ c
    (castAlg S r.val.h₁ (e s') ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W) (win v)).symm.trans
    ((congrArg π (indTopAct_cutInputWindowLayerMap Q Λ θ β N q t hQ h₁ c r s u s' d v)).trans ?_)
  split_ifs
  · rfl
  · exact map_zero _

end Categorification.Stendhal.CupCap
