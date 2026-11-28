/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonDatum
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowGeneralEnd
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutLeadingLoading
import Categorification.WeightedKLR.RedStrands.WindowBlackBlockSwap

/-!
# The window `ι_s(g)` as a concatenation along a leading Mackey datum

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the `W`-linearity
of (T)).

Let `q` be a leading Mackey datum at the cut `p + N` of the window loadings of `s`
(`p = midPos s`), with top weights `ν = windowPrefixWt s`, `ν' = windowSuffixWt s` (for
instance `windowCommonQuad`), and `q'` the leading datum at the cut `p` of the cut loading `l`.
For `g` in the affine KLR algebra of `(μ, μ*)`, the element

  `ι_{ν,ν'}(ι_{q.α,q.β}(ρ e(pre l) ⊗ g̃) ⊗ ρ e(suf l))`

(`windowConcatElement`, with `g̃` the middle-block reading `windowBlockElement g` and `ρ` the
relabellings into `λ⁺`) is the window `ι_s(g)` (`windowConcatElement_eq_windowAffine`). Both
sides are additive, `k`-linear and multiplicative in `g` and agree on the generators `e(w)`,
`x_b`, `ψ_p` (`eq_of_mul_of_generators`).

Webster's proof does not spell this out. No new hypothesis.

## Main results

* `KLR.KLRAlgebra.eq_of_mul_of_generators`.
* `Stendhal.CupCap.windowConcatElement`, `Stendhal.CupCap.windowConcatElement_eq_windowAffine`.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open TypeA
open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {μ : Multiset I}
  {B : Type*} [Ring B] [Algebra k B]

/-- **Two multiplicative linear maps out of a KLR algebra that agree on the generators
`e(s)`, `x_b`, `ψ_p` agree.** No unit is needed: every basis element ends in an idempotent. -/
theorem eq_of_mul_of_generators (hsym : KLRSymm Q) (f f' : KLRAlgebra k Q μ →ₗ[k] B)
    (hf : ∀ a b, f (a * b) = f a * f b) (hf' : ∀ a b, f' (a * b) = f' a * f' b)
    (he : ∀ s : Seq μ, f (e s) = f' (e s))
    (hx : ∀ b : Fin (Multiset.card μ), f (x b) = f' (x b))
    (hψ : ∀ p : ℕ, p + 1 < Multiset.card μ → f (ψ p) = f' (ψ p))
    (a : KLRAlgebra k Q μ) : f a = f' a := by
  have hψw : ∀ y, f y = f' y → ∀ α : List ℕ, ValidWord (Multiset.card μ) α →
      f (ψw α * y) = f' (ψw α * y) := by
    intro y hy α
    induction α with
    | nil => intro _; rw [ψw, List.map_nil, List.prod_nil, one_mul]; exact hy
    | cons p α ih =>
      intro hα
      rw [ψw_cons, mul_assoc, hf, hf', hψ p (hα p (by simp)),
        ih (fun r hr => hα r (by simp [hr]))]
  have hxpow : ∀ y, f y = f' y → ∀ (b : Fin (Multiset.card μ)) (n : ℕ),
      f (x b ^ n * y) = f' (x b ^ n * y) := by
    intro y hy b n
    induction n with
    | zero => rw [pow_zero, one_mul]; exact hy
    | succ n ih => rw [pow_succ', mul_assoc, hf, hf', hx b, ih]
  have hpol : ∀ y, f y = f' y → ∀ u : Fin (Multiset.card μ) →₀ ℕ,
      f (pol (MvPolynomial.monomial u 1) * y) = f' (pol (MvPolynomial.monomial u 1) * y) := by
    intro y hy u
    induction u using Finsupp.induction with
    | zero => rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, one_mul]; exact hy
    | single_add b n u _ _ ih =>
      have hm : (pol (MvPolynomial.X b ^ n * MvPolynomial.monomial u 1) : KLRAlgebra k Q μ) =
          x b ^ n * pol (MvPolynomial.monomial u 1) := by
        rw [map_mul, map_pow, pol_X]
      rw [MvPolynomial.monomial_single_add, hm, mul_assoc]
      exact hxpow _ ih b n
  refine Stendhal.CupCap.klr_induction hsym (P := fun a => f a = f' a) (by rw [map_zero, map_zero])
    (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun c a ha => by rw [map_smul, map_smul, ha]) (fun u α hα s => ?_) a
  rw [mul_assoc]
  exact hpol _ (hψw _ (he s) α hα) u

section Concat

variable {ν ν' ρ : Multiset I}

theorem castAlg_concat_tmul_mul_left (h : ν + ν' = ρ) {C : KLRAlgebra k Q ν'} (hC : C * C = C)
    (a a' : KLRAlgebra k Q ν) :
    castAlg Q h (concat Q ν ν' ((a * a') ⊗ₜ C)) =
      castAlg Q h (concat Q ν ν' (a ⊗ₜ C)) * castAlg Q h (concat Q ν ν' (a' ⊗ₜ C)) := by
  rw [← map_mul, ← concat_mul, Algebra.TensorProduct.tmul_mul_tmul, hC]

theorem castAlg_concat_tmul_mul_right (h : ν + ν' = ρ) {A : KLRAlgebra k Q ν} (hA : A * A = A)
    (b b' : KLRAlgebra k Q ν') :
    castAlg Q h (concat Q ν ν' (A ⊗ₜ (b * b'))) =
      castAlg Q h (concat Q ν ν' (A ⊗ₜ b)) * castAlg Q h (concat Q ν ν' (A ⊗ₜ b')) := by
  rw [← map_mul, ← concat_mul, Algebra.TensorProduct.tmul_mul_tmul, hA]

/-- A dot on the second factor of a concatenation. -/
theorem castAlg_concat_tmul_x_mul (h : ν + ν' = ρ) (A : KLRAlgebra k Q ν)
    (b : Fin (Multiset.card ν')) (c : KLRAlgebra k Q ν') :
    castAlg Q h (concat Q ν ν' (A ⊗ₜ (x b * c))) =
      (x (Fin.cast (congrArg Multiset.card h) (Seq.posR ν b)) : KLRAlgebra k Q ρ) *
        castAlg Q h (concat Q ν ν' (A ⊗ₜ c)) := by
  have ht : A ⊗ₜ[k] (x b * c) =
      ((1 : KLRAlgebra k Q ν) ⊗ₜ[k] (x b : KLRAlgebra k Q ν')) * (A ⊗ₜ[k] c) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [ht, concat_mul, concat_one_tmul_x, mul_assoc, oneConcat_mul_concat_tmul, map_mul,
    castAlg_eq_castKLR, castKLR_x]

/-- A dot on the first factor of a concatenation. -/
theorem castAlg_concat_x_mul_tmul (h : ν + ν' = ρ) (b : Fin (Multiset.card ν))
    (a : KLRAlgebra k Q ν) (C : KLRAlgebra k Q ν') :
    castAlg Q h (concat Q ν ν' ((x b * a) ⊗ₜ C)) =
      (x (Fin.cast (congrArg Multiset.card h) (Seq.posL ν' b)) : KLRAlgebra k Q ρ) *
        castAlg Q h (concat Q ν ν' (a ⊗ₜ C)) := by
  have ht : (x b * a) ⊗ₜ[k] C =
      ((x b : KLRAlgebra k Q ν) ⊗ₜ[k] (1 : KLRAlgebra k Q ν')) * (a ⊗ₜ[k] C) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [ht, concat_mul, concat_x_tmul_one, mul_assoc, oneConcat_mul_concat_tmul, map_mul,
    castAlg_eq_castKLR, castKLR_x]

/-- A crossing on the second factor of a concatenation. -/
theorem castAlg_concat_tmul_ψ_mul (h : ν + ν' = ρ) (A : KLRAlgebra k Q ν) {p : ℕ}
    (hp : p + 1 < Multiset.card ν') (c : KLRAlgebra k Q ν') :
    castAlg Q h (concat Q ν ν' (A ⊗ₜ (ψ p * c))) =
      (ψ (Multiset.card ν + p) : KLRAlgebra k Q ρ) *
        castAlg Q h (concat Q ν ν' (A ⊗ₜ c)) := by
  have ht : A ⊗ₜ[k] (ψ p * c) =
      ((1 : KLRAlgebra k Q ν) ⊗ₜ[k] (ψ p : KLRAlgebra k Q ν')) * (A ⊗ₜ[k] c) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [ht, concat_mul, concat_one_tmul_ψ hp, mul_assoc, oneConcat_mul_concat_tmul, map_mul,
    castAlg_eq_castKLR, castKLR_ψ]

/-- A crossing on the first factor of a concatenation. -/
theorem castAlg_concat_ψ_mul_tmul (h : ν + ν' = ρ) {p : ℕ} (hp : p + 1 < Multiset.card ν)
    (a : KLRAlgebra k Q ν) (C : KLRAlgebra k Q ν') :
    castAlg Q h (concat Q ν ν' ((ψ p * a) ⊗ₜ C)) =
      (ψ p : KLRAlgebra k Q ρ) * castAlg Q h (concat Q ν ν' (a ⊗ₜ C)) := by
  have ht : (ψ p * a) ⊗ₜ[k] C =
      ((ψ p : KLRAlgebra k Q ν) ⊗ₜ[k] (1 : KLRAlgebra k Q ν')) * (a ⊗ₜ[k] C) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [ht, concat_mul, concat_ψ_tmul_one hp, mul_assoc, oneConcat_mul_concat_tmul, map_mul,
    castAlg_eq_castKLR, castKLR_ψ]

end Concat

end Categorification.KLR.KLRAlgebra

namespace Categorification.Stendhal

open KLR KLRAlgebra

section Casts

variable {I k : Type*} [DecidableEq I] [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

theorem castLabelsKLR_symm_x {n n' : ℕ} (h : n = n') (Λ : Fin n' → I →₀ ℕ) (ν : Multiset I)
    (a : Fin (Multiset.card (stendhalWeight n' ν))) :
    (castLabelsKLR Q h Λ ν).symm (x a) = x (Fin.cast (by subst h; rfl) a) := by
  subst h
  rfl

theorem castLabelsKLR_symm_ψ {n n' : ℕ} (h : n = n') (Λ : Fin n' → I →₀ ℕ) (ν : Multiset I)
    (p : ℕ) : (castLabelsKLR Q h Λ ν).symm (ψ p) = ψ p := by
  subst h
  rfl

theorem relabelLabelsKLR_x {n : ℕ} {Λ₁ Λ₂ : Fin n → I →₀ ℕ} (h : Λ₁ = Λ₂) (ν : Multiset I)
    (a : Fin (Multiset.card (stendhalWeight n ν))) : relabelLabelsKLR Q h ν (x a) = x a := by
  subst h
  rfl

theorem relabelLabelsKLR_ψ {n : ℕ} {Λ₁ Λ₂ : Fin n → I →₀ ℕ} (h : Λ₁ = Λ₂) (ν : Multiset I)
    (p : ℕ) : relabelLabelsKLR Q h ν (ψ p) = ψ p := by
  subst h
  rfl

theorem castKLR_symm_x' {J : Type*} [DecidableEq J] {P : J → J → MvPolynomial (Fin 2) k}
    {μ μ' : Multiset J} (h : μ = μ') (a : Fin (Multiset.card μ')) :
    (castKLR P h).symm (x a) = x (Fin.cast (congrArg Multiset.card h.symm) a) := by
  subst h
  rfl

theorem castKLR_symm_ψ' {J : Type*} [DecidableEq J] {P : J → J → MvPolynomial (Fin 2) k}
    {μ μ' : Multiset J} (h : μ = μ') (p : ℕ) :
    (castKLR P h).symm (ψ p : KLRAlgebra k P μ') = ψ p := by
  subst h
  rfl

end Casts

namespace CupCap

open TypeA
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "φ" => cutToPlusColour (I := I) j hj
set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δP" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) (ν₀ + γ))
set_option hygiene false in
local notation "αC" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δC" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (ℓ - j) γ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)

/-! ### The middle-block reading and the window on generators -/

section Generators

theorem windowBlockElement_one : windowBlockElement j hj Q Λ Λc ν₀ 1 = 1 := by
  simp only [windowBlockElement, map_one]

theorem windowBlockElement_mul (g g' : Rw) :
    windowBlockElement j hj Q Λ Λc ν₀ (g * g') =
      windowBlockElement j hj Q Λ Λc ν₀ g * windowBlockElement j hj Q Λ Λc ν₀ g' := by
  simp only [windowBlockElement, map_mul]

theorem windowBlockElement_add (g g' : Rw) :
    windowBlockElement j hj Q Λ Λc ν₀ (g + g') =
      windowBlockElement j hj Q Λ Λc ν₀ g + windowBlockElement j hj Q Λ Λc ν₀ g' := by
  simp only [windowBlockElement, map_add]

theorem windowBlockElement_smul (c : k) (g : Rw) :
    windowBlockElement j hj Q Λ Λc ν₀ (c • g) = c • windowBlockElement j hj Q Λ Λc ν₀ g := by
  simp only [windowBlockElement, map_smul]

theorem windowBlockElement_x (b : Fin (Multiset.card (stendhalWeight 2 ν₀))) :
    windowBlockElement j hj Q Λ Λc ν₀ (x b) = x (Fin.cast (Multiset.card_map _ _).symm b) := by
  rw [windowBlockElement, relabelLabelsKLR_x, relabelEquiv_apply, relabelHom_x]

theorem windowBlockElement_ψ (p : ℕ) : windowBlockElement j hj Q Λ Λc ν₀ (ψ p) = ψ p := by
  rw [windowBlockElement, relabelLabelsKLR_ψ, relabelEquiv_apply, relabelHom_ψ]

theorem insertMap_smul' {ν : Multiset I} (s : Seq (stendhalWeight ℓ ν)) {n : ℕ}
    (hn : n ≤ Multiset.card (stendhalWeight ℓ ν)) (c : k) (g : Rw) :
    insertMap (j := j) (hj := hj) Q Λ Λc s n hn (c • g) =
      c • insertMap (j := j) (hj := hj) Q Λ Λc s n hn g := by
  rw [Algebra.smul_def, insertMap_mul, insertMap_algebraMap, smul_mul_assoc, ← insertMap_one,
    ← insertMap_mul, one_mul]

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

variable (j hj Q Λ Λc θ γ ν₀) in
/-- The reindexing from the algebra of `λ⁺` to the three blocks, as one algebra isomorphism. -/
def windowAffineCast :
    KLRAlgebra k (stendhalQ Q (plusLabels Λ Λc j hj)) (stendhalWeight (ℓ + 2) ((θ + γ) + ν₀))
      ≃ₐ[k] KLRAlgebra k Sp (αP + δP) :=
  ((castKLR _ (congrArg (stendhalWeight (ℓ + 2)) (plusWeight_eq θ γ ν₀).symm)).trans
    (castLabelsKLR Q (plusBlock_card j hj) (plusLabels Λ Λc j hj) (θ + (ν₀ + γ))).symm).trans
    (castKLR _ (cutInputWeights_add θ (ν₀ + γ))).symm

theorem windowAffine_eq_cast (g : Rw) :
    windowAffine j hj Q Λ Λc θ γ ν₀ s g = windowAffineCast j hj Q Λ Λc θ γ ν₀
      (insertMap (j := j) (hj := hj) Q Λ Λc s (midPos j s) (midPos_le j s) g) :=
  rfl

theorem windowAffineCast_apply
    (z : KLRAlgebra k (stendhalQ Q (plusLabels Λ Λc j hj))
      (stendhalWeight (ℓ + 2) ((θ + γ) + ν₀))) :
    windowAffineCast j hj Q Λ Λc θ γ ν₀ z =
      (castKLR Sp (cutInputWeights_add θ (ν₀ + γ))).symm
        ((castLabelsKLR Q (plusBlock_card j hj) (plusLabels Λ Λc j hj) (θ + (ν₀ + γ))).symm
          (castKLR _ (congrArg (stendhalWeight (ℓ + 2)) (plusWeight_eq θ γ ν₀).symm) z)) :=
  rfl

theorem windowAffineCast_x
    (a : Fin (Multiset.card (stendhalWeight (ℓ + 2) ((θ + γ) + ν₀)))) :
    windowAffineCast j hj Q Λ Λc θ γ ν₀ (x a) =
      x (Fin.cast (card_windowLoading_weight (hj := hj)).symm a) := by
  rw [windowAffineCast_apply, castKLR_x, castLabelsKLR_symm_x]
  exact (castKLR_symm_x' (P := Sp) _ _).trans (congrArg x (Fin.ext rfl))

theorem windowAffineCast_ψ (p : ℕ) : windowAffineCast j hj Q Λ Λc θ γ ν₀ (ψ p) = ψ p := by
  rw [windowAffineCast_apply, castKLR_ψ, castLabelsKLR_symm_ψ]
  exact castKLR_symm_ψ' (P := Sp) _ _

theorem windowAffine_mul (g g' : Rw) :
    windowAffine j hj Q Λ Λc θ γ ν₀ s (g * g') =
      windowAffine j hj Q Λ Λc θ γ ν₀ s g * windowAffine j hj Q Λ Λc θ γ ν₀ s g' := by
  rw [windowAffine_eq_cast, windowAffine_eq_cast, windowAffine_eq_cast, insertMap_mul, map_mul]

variable (j hj Q Λ Λc θ γ ν₀) in
/-- The window `ι_s` as a `k`-linear map. -/
def windowAffineLinear :
    Rw →ₗ[k] KLRAlgebra k Sp (αP + δP) where
  toFun := windowAffine j hj Q Λ Λc θ γ ν₀ s
  map_add' g g' := by
    rw [windowAffine_eq_cast, windowAffine_eq_cast, windowAffine_eq_cast, insertMap_add,
      map_add]
  map_smul' c g := by
    rw [windowAffine_eq_cast, windowAffine_eq_cast, insertMap_smul', map_smul]
    rfl

theorem windowAffineLinear_apply (g : Rw) :
    windowAffineLinear j hj Q Λ Λc θ γ ν₀ s g = windowAffine j hj Q Λ Λc θ γ ν₀ s g :=
  rfl

theorem windowAffine_x (b : Fin (Multiset.card (stendhalWeight 2 ν₀))) :
    windowAffine j hj Q Λ Λc θ γ ν₀ s (x b) =
      x ⟨midPos j s + b.val, lt_of_lt_of_le (Nat.add_lt_add_left b.2 _)
        (midPos_add_le_card (hj := hj) s)⟩ * windowAffine j hj Q Λ Λc θ γ ν₀ s 1 := by
  rw [windowAffine_eq_cast, windowAffine_eq_cast, insertMap_x, ← insertMap_one, map_mul,
    windowAffineCast_x]
  rfl

theorem windowAffine_ψ {p : ℕ} (hp : p + 1 < Multiset.card (stendhalWeight 2 ν₀)) :
    windowAffine j hj Q Λ Λc θ γ ν₀ s (ψ p) =
      ψ (midPos j s + p) * windowAffine j hj Q Λ Λc θ γ ν₀ s 1 := by
  rw [windowAffine_eq_cast, windowAffine_eq_cast, insertMap_ψ s (midPos_le j s) hp,
    ← insertMap_one, map_mul, windowAffineCast_ψ]

end Generators

/-! ### The concatenation along a leading datum -/

section Concat

variable (s : Seq (stendhalWeight ℓ (θ + γ)))
  {ν ν' : Multiset (I ⊕ Fin (j + (2 + (ℓ - j))))}
  (q : MackeyQuad ν ν' αP δP) (hsum : αP + δP = ν + ν')
  (hq : q.β = (stendhalWeight 2 ν₀).map (windowColour j hj))
  (q' : MackeyQuad (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
        (midPos_le_card_cut s))
      (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut s)) αC δC)
  (hq' : q'.β = 0) (hα : q'.α.map φ = q.α) (hγδ : (q'.γ + q'.δ).map φ = q.γ + q.δ)

set_option hygiene false in
local notation "preC" => Seq.prefixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "sufC" => Seq.suffixSeq (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)

variable (Q Λ Λc) in
/-- The head factor `ρ e(pre l)` of the window concatenation. -/
def windowConcatHead : KLRAlgebra k Sp q.α :=
  relabelHom (cutPlusRelabel j hj Q Λ Λc hα)
    (castAlg Sc (leadingQuad'_α_eq s q' hq') (e preC : KLRAlgebra k Sc _))

variable (Q Λ Λc) in
/-- The tail factor `ρ e(suf l)` of the window concatenation. -/
def windowConcatTail : KLRAlgebra k Sp ν' :=
  castAlg Sp q.h₂ (relabelHom (cutPlusRelabel j hj Q Λ Λc hγδ)
    (castAlg Sc q'.h₂.symm (e sufC : KLRAlgebra k Sc _)))

theorem windowConcatHead_idem :
    windowConcatHead Q Λ Λc s q q' hq' hα * windowConcatHead Q Λ Λc s q q' hq' hα =
      windowConcatHead Q Λ Λc s q q' hq' hα := by
  rw [windowConcatHead, ← map_mul, ← map_mul, e_mul_self]

theorem windowConcatTail_idem :
    windowConcatTail Q Λ Λc s q q' hγδ * windowConcatTail Q Λ Λc s q q' hγδ =
      windowConcatTail Q Λ Λc s q q' hγδ := by
  rw [windowConcatTail, ← map_mul, ← map_mul, ← map_mul, e_mul_self]

variable (Q Λ Λc) in
/-- The relabelling of the middle block into the window weight `q.β`. -/
abbrev windowConcatRelabel :=
  subfamilyRelabel Q (plusBlockLabels Λ Λc j hj) (Fin.natAdd_injective _ j)
    ((windowWeight_eq_map j hj ν₀).symm.trans hq.symm)

variable (Q Λ Λc) in
/-- **The window concatenation**:
`g ↦ ι_{ν,ν'}(ι_{q.α,q.β}(ρ e(pre l) ⊗ g̃) ⊗ ρ e(suf l))`, for `g̃ = windowBlockElement g`. -/
def windowConcatElement : Rw →ₗ[k] KLRAlgebra k Sp (αP + δP) where
  toFun g := castAlg Sp hsum.symm (concat Sp ν ν' (castAlg Sp q.h₁ (concat Sp q.α q.β
    (windowConcatHead Q Λ Λc s q q' hq' hα ⊗ₜ relabelHom (windowConcatRelabel Q Λ Λc q hq)
      (windowBlockElement j hj Q Λ Λc ν₀ g))) ⊗ₜ windowConcatTail Q Λ Λc s q q' hγδ))
  map_add' g g' := by
    simp only [windowBlockElement_add, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
  map_smul' c g := by
    simp only [windowBlockElement_smul, map_smul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', RingHom.id_apply]

theorem windowConcatElement_apply (g : Rw) :
    windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ g =
      castAlg Sp hsum.symm (concat Sp ν ν' (castAlg Sp q.h₁ (concat Sp q.α q.β
        (windowConcatHead Q Λ Λc s q q' hq' hα ⊗ₜ relabelHom (windowConcatRelabel Q Λ Λc q hq)
          (windowBlockElement j hj Q Λ Λc ν₀ g))) ⊗ₜ windowConcatTail Q Λ Λc s q q' hγδ)) :=
  rfl

theorem windowConcatElement_mul (g g' : Rw) :
    windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ (g * g') =
      windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ g *
        windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ g' := by
  rw [windowConcatElement_apply, windowConcatElement_apply, windowConcatElement_apply,
    windowBlockElement_mul, map_mul,
    castAlg_concat_tmul_mul_right _ (windowConcatHead_idem s q q' hq' hα),
    castAlg_concat_tmul_mul_left _ (windowConcatTail_idem s q q' hγδ)]

theorem windowConcatElement_x (b : Fin (Multiset.card (stendhalWeight 2 ν₀))) :
    ∃ c : Fin (Multiset.card (αP + δP)), c.val = Multiset.card q.α + b.val ∧
      windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ (x b) =
        x c * windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ 1 := by
  rw [windowConcatElement_apply, windowConcatElement_apply, windowBlockElement_x, relabelHom_x,
    windowBlockElement_one, map_one, ← mul_one (x _ : KLRAlgebra k Sp q.β),
    castAlg_concat_tmul_x_mul, castAlg_concat_x_mul_tmul]
  exact ⟨_, by simp, rfl⟩

theorem windowConcatElement_ψ {p : ℕ} (hp : p + 1 < Multiset.card (stendhalWeight 2 ν₀)) :
    windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ (ψ p) =
      ψ (Multiset.card q.α + p) * windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ 1 := by
  have hβ : p + 1 < Multiset.card q.β := by rw [hq, Multiset.card_map]; exact hp
  have hν : Multiset.card q.α + p + 1 < Multiset.card ν := by
    have h1 := congrArg Multiset.card q.h₁
    rw [Multiset.card_add] at h1
    omega
  rw [windowConcatElement_apply, windowConcatElement_apply, windowBlockElement_ψ, relabelHom_ψ,
    windowBlockElement_one, map_one, ← mul_one (ψ p : KLRAlgebra k Sp q.β),
    castAlg_concat_tmul_ψ_mul _ _ hβ, castAlg_concat_ψ_mul_tmul _ hν]

/-- On loading idempotents, the window concatenation is the idempotent of the window loading,
when the top weights are those of the window loadings. -/
theorem windowConcatElement_e
    (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
    (hν : ν = windowPrefixWt j hj ν₀ s) (hν' : ν' = windowSuffixWt j hj s)
    (w : Seq (stendhalWeight 2 ν₀)) :
    windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ (e w) =
      e (windowLoading j hj θ γ ν₀ s w) := by
  have h1 := hν.trans (windowPrefixWt_eq s w)
  have h2 := hν'.trans (windowSuffixWt_eq s w)
  clear hν hν'
  subst h1 h2
  rw [windowConcatElement_apply, windowBlockElement_e, windowConcatHead, windowConcatTail]
  have hp := castAlg_concat_relabel_e_prefixSeq (Q := Q) (Λ := Λ) (Λc := Λc) s w hs q hq q' hq'
  have hf := castAlg_relabel_e_suffixSeq (Q := Q) (Λ := Λ) (Λc := Λc) s w q hq q' hq'
  rw [hp, hf, concat_e_tmul_e, castAlg_e]
  exact congrArg e (Seq.seqCast_append_prefixSeq_suffixSeq _ _ _)

/-- **The window `ι_s(g)` is the concatenation along the leading datum** (Webster v3,
Lemma 7.19, trace half, step L5): for every `g` in the affine KLR algebra of `(μ, μ*)`,
`ι_{ν,ν'}(ι_{q.α,q.β}(ρ e(pre l) ⊗ g̃) ⊗ ρ e(suf l)) = ι_s(g)`, for a leading datum `q` with
the top weights of the window loadings. -/
theorem windowConcatElement_eq_windowAffine (hQ : KLRSymm Q)
    (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
    (hν : ν = windowPrefixWt j hj ν₀ s) (hν' : ν' = windowSuffixWt j hj s) (g : Rw) :
    windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ g =
      windowAffine j hj Q Λ Λc θ γ ν₀ s g := by
  have hcard : Multiset.card q.α = midPos j s := by
    rw [← hα, Multiset.card_map, ← leadingQuad'_α_eq s q' hq', Seq.card_prefixWt,
      Nat.add_zero]
  have he : ∀ w : Seq (stendhalWeight 2 ν₀),
      windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ (e w) =
        windowAffineLinear j hj Q Λ Λc θ γ ν₀ s (e w) := fun w =>
    (windowConcatElement_e s q hsum hq q' hq' hα hγδ hs hν hν' w).trans
      (windowAffine_e Q Λ Λc s w).symm
  have h1 : windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ 1 =
      windowAffine j hj Q Λ Λc θ γ ν₀ s 1 := by
    rw [← sum_e, map_sum, ← windowAffineLinear_apply, map_sum]
    exact Finset.sum_congr rfl fun w _ => he w
  refine eq_of_mul_of_generators (stendhalQ_symm Q Λc hQ)
    (windowConcatElement Q Λ Λc s q hsum hq q' hq' hα hγδ)
    (windowAffineLinear j hj Q Λ Λc θ γ ν₀ s)
    (windowConcatElement_mul s q hsum hq q' hq' hα hγδ)
    (fun a b => windowAffine_mul s a b) he (fun b => ?_) (fun p hp => ?_) g
  · obtain ⟨c, hc, hE⟩ := windowConcatElement_x (Q := Q) (Λ := Λ) (Λc := Λc) s q hsum hq q' hq'
      hα hγδ b
    rw [hE, windowAffineLinear_apply, windowAffine_x, h1]
    exact congrArg (fun c => (x c : KLRAlgebra k Sp (αP + δP)) *
      windowAffine j hj Q Λ Λc θ γ ν₀ s 1) (Fin.ext (hc.trans (by rw [hcard])))
  · rw [windowConcatElement_ψ (Q := Q) (Λ := Λ) (Λc := Λc) s q hsum hq q' hq' hα hγδ hp,
      windowAffineLinear_apply, windowAffine_ψ s hp, h1, hcard]

end Concat

end CupCap

end Categorification.Stendhal
