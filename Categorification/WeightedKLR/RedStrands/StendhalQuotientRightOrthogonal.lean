/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.RightOrthogonalPullback
import Categorification.WeightedKLR.RedStrands.OrderProjection
import Categorification.WeightedKLR.RedStrands.StendhalPolyRep

/-!
# Right orthogonality from Webster's algebra `T̃` to the KLR algebra

Webster's algebra `T̃^λ(ν)` (`StendhalAlgebra`) is the quotient of the KLR algebra
`R = R(stendhalWeight ℓ ν)` of the black and red labels (`stendhalQ Q Λ`) by the red dots, the
crossings of two red strands, and the idempotents whose red strands are out of order, through
`stendhalOfKLR = orderProjection ∘ ofKLR`. The kernel of this surjection is controlled by

* the idempotents `e(i)` with the red strands of `i` out of order, and
* for each red label `λ_r`, the central element `redDotSum r = ∑_i (∑_{i_b = λ_r} x_b) e(i)`
  (the dot on the red strand `λ_r`; it is central because each relation of `R` that moves a
  dot through a crossing has the same correction term on both strands of equal labels,
  `redDotSum_commute`):

an `R`-module killed by all of these is killed by the whole kernel
(`smul_eq_zero_of_stendhalOfKLR_eq_zero`). A red crossing `ψ_j e(i)` factors through `e(i)` or
through `e(s_j i)`, one of which has its red strands out of order. So
`Categorification.IsRightOrthogonal.of_surjective` applies: for `T̃`-modules `L` and `G`,
right orthogonality over `T̃` gives right orthogonality over `R`
(`isRightOrthogonal_klr_of_stendhal`).

This is the step from (IC) over `T̃` to the KLR algebra of the window in the trace half of
B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Lemma 7.19 (the coinduced layers of Claim B are right orthogonal to `L` over the window algebra).

## Main definitions

* `Stendhal.stendhalOfKLR`, `Stendhal.redDots`, `Stendhal.redDotSum`.

## Main results

* `Stendhal.redDotSum_commute`, `Stendhal.smul_eq_zero_of_stendhalOfKLR_eq_zero`,
  `Stendhal.isRightOrthogonal_klr_of_stendhal`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

local notation "SA" => StendhalAlgebraAllOrders

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (ν : Multiset I)

set_option hygiene false in
local notation "μ" => stendhalWeight ℓ ν
set_option hygiene false in
local notation "m" => Multiset.card (stendhalWeight ℓ ν)
set_option hygiene false in
local notation "R" => KLRAlgebra k (stendhalQ Q Λ) (stendhalWeight ℓ ν)
set_option hygiene false in
local notation "πA" => StendhalAlgebraAllOrders.ofKLR k Q Λ ν
set_option hygiene false in
local notation "Ered" => StendhalAlgebraAllOrders.redOrderedIdem k Q Λ ν

/-- **The surjection `R → T̃^λ`**: Stendhal diagrams, cut at the red-ordered idempotent. -/
abbrev stendhalOfKLR : R →ₐ[k] StendhalAlgebra k Q Λ ν :=
  (orderProjection Q Λ ν).comp (πA)

theorem stendhalOfKLR_surjective : Function.Surjective (stendhalOfKLR Q Λ ν) :=
  (orderProjection_surjective Q Λ ν).comp StendhalAlgebraAllOrders.ofKLR_surjective

theorem stendhalOfKLR_val (a : R) :
    (stendhalOfKLR Q Λ ν a).1 = πA a * Ered :=
  rfl

variable {Q Λ ν}

/-- The sum of the dots on the strands of `i` labelled `λ_r`. -/
def redDots (r : Fin ℓ) (i : Seq μ) : R :=
  ∑ b : Fin m, if i.lbl b = .inr r then x b else 0

variable (Q Λ ν) in
/-- **The dot on the red strand `λ_r`**: `∑_i (∑_{i_b = λ_r} x_b) e(i)`. -/
def redDotSum (r : Fin ℓ) : R :=
  ∑ i : Seq μ, redDots r i * e i

theorem commute_x_redDots (b : Fin m) (r : Fin ℓ) (i : Seq μ) :
    Commute (x b : R) (redDots r i) :=
  Commute.sum_right _ _ _ fun c _ => by
    split_ifs
    exacts [x_mul_x b c, Commute.zero_right _]

theorem commute_e_redDots (s : Seq μ) (r : Fin ℓ) (i : Seq μ) :
    Commute (e s : R) (redDots r i) :=
  Commute.sum_right _ _ _ fun c _ => by
    split_ifs
    exacts [(x_mul_e c s).symm, Commute.zero_right _]

theorem redDotSum_mul_e (r : Fin ℓ) (s : Seq μ) :
    redDotSum Q Λ ν r * e s = redDots r s * e s := by
  rw [redDotSum, Finset.sum_mul]
  simp_rw [mul_assoc, e_mul_e, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem e_mul_redDotSum (r : Fin ℓ) (s : Seq μ) :
    e s * redDotSum Q Λ ν r = redDots r s * e s := by
  rw [redDotSum, Finset.mul_sum]
  simp_rw [← mul_assoc, (commute_e_redDots s r _).eq, mul_assoc, e_mul_e, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- Moving the red dots of `s_j • s` through `ψ_j`. -/
theorem redDots_sadj_mul_ψ (r : Fin ℓ) (j : ℕ) (hj : j + 1 < m) (s : Seq μ) :
    (redDots r (sadj m j • s) * ψ j * e s : R) = ψ j * redDots r s * e s := by
  rw [← sub_eq_zero]
  set σ := sadj m j
  have h1 : (redDots r (σ • s) * ψ j * e s : R) =
      ∑ c : Fin m, if s.lbl (σ c) = .inr r then x c * ψ j * e s else 0 := by
    rw [redDots, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : (σ • s).lbl c = s.lbl (σ c) := sadj_smul_apply j s c
    rw [this]
    split_ifs <;> simp
  have h2 : (ψ j * redDots r s * e s : R) =
      ∑ c : Fin m, if s.lbl (σ c) = .inr r then ψ j * x (σ c) * e s else 0 := by
    rw [redDots, Finset.mul_sum, Finset.sum_mul]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hne : (⟨j, by omega⟩ : Fin m) ≠ ⟨j + 1, hj⟩ := fun h => by
    simpa using congrArg Fin.val h
  rw [Fintype.sum_eq_add (⟨j, by omega⟩ : Fin m) ⟨j + 1, hj⟩ hne]
  · have hσa : σ ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := sadj_apply_left hj
    have hσb : σ ⟨j + 1, hj⟩ = ⟨j, by omega⟩ := sadj_apply_right hj
    rw [hσa, hσb]
    have hl := dot_cross_left (Q := stendhalQ Q Λ) j hj s
    have hr := dot_cross_right (Q := stendhalQ Q Λ) j hj s
    have el : (if s.lbl ⟨j + 1, hj⟩ = .inr r then x ⟨j, by omega⟩ * ψ j * e s else 0) -
        (if s.lbl ⟨j + 1, hj⟩ = .inr r then ψ j * x ⟨j + 1, hj⟩ * e s else 0) =
        if s.lbl ⟨j + 1, hj⟩ = .inr r then
          (if s.lbl ⟨j, by omega⟩ = s.lbl ⟨j + 1, hj⟩ then (e s : R) else 0) else 0 := by
      rw [ite_sub_ite, ← sub_mul, hl, sub_self]
    have er : (if s.lbl ⟨j, by omega⟩ = .inr r then x ⟨j + 1, hj⟩ * ψ j * e s else 0) -
        (if s.lbl ⟨j, by omega⟩ = .inr r then ψ j * x ⟨j, by omega⟩ * e s else 0) =
        if s.lbl ⟨j, by omega⟩ = .inr r then
          -(if s.lbl ⟨j, by omega⟩ = s.lbl ⟨j + 1, hj⟩ then (e s : R) else 0) else 0 := by
      rw [ite_sub_ite, ← sub_mul, ← neg_sub, neg_mul, hr, sub_self]
    rw [el, er]
    by_cases hs : s.lbl ⟨j, by omega⟩ = s.lbl ⟨j + 1, hj⟩
    · rw [hs]
      by_cases h : s.lbl ⟨j + 1, hj⟩ = .inr r <;> simp [h]
    · simp [hs]
  · intro c ⟨hc1, hc2⟩
    have h1 : (c : ℕ) ≠ j := fun h => hc1 (Fin.ext h)
    have h2 : (c : ℕ) ≠ j + 1 := fun h => hc2 (Fin.ext h)
    have hσc : σ c = c := sadj_apply_of_ne c h1 h2
    rw [hσc, x_mul_ψ c j h1 h2, sub_self]

/-- **The dot on a red strand is central.** -/
theorem redDotSum_commute (r : Fin ℓ) (y : R) : Commute (redDotSum Q Λ ν r) y := by
  induction y using KLRAlgebra.klr_induction with
  | hadd u v hu hv => exact hu.add_right hv
  | hmul u v hu hv => exact hu.mul_right hv
  | hr c => exact Algebra.commute_algebraMap_right c _
  | he s => exact (redDotSum_mul_e r s).trans (e_mul_redDotSum r s).symm
  | hx b =>
    refine Commute.sum_left _ _ _ fun i _ => ?_
    exact (commute_x_redDots b r i).symm.mul_left (x_mul_e b i).symm
  | hψ j =>
    by_cases hj : j + 1 < m
    · change redDotSum Q Λ ν r * ψ j = ψ j * redDotSum Q Λ ν r
      have hD : redDotSum Q Λ ν r * ψ j =
          ∑ s : Seq μ, redDots r (sadj m j • s) * ψ j * e s := by
        conv_lhs => rw [← mul_one (redDotSum Q Λ ν r * ψ j), ← sum_e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_assoc, ψ_mul_e, ← mul_assoc, redDotSum_mul_e, mul_assoc, ← ψ_mul_e, ← mul_assoc]
      have hD' : ψ j * redDotSum Q Λ ν r = ∑ s : Seq μ, ψ j * redDots r s * e s := by
        rw [redDotSum, Finset.mul_sum]
        simp_rw [mul_assoc]
      rw [hD, hD']
      exact Finset.sum_congr rfl fun s _ => redDots_sadj_mul_ψ r j hj s
    · rw [ψ_eq_zero j (by omega)]
      exact Commute.zero_right _

theorem redDots_mul_e_of_lbl {r : Fin ℓ} {i : Seq μ} {a : Fin m} (ha : i.lbl a = .inr r) :
    (redDots r i * e i : R) = x a * e i := by
  rw [redDots, Finset.sum_eq_single a]
  · simp only [ha, ↓reduceIte]
  · intro b _ hb
    exact ite_eq_right_iff.2 fun h => absurd (eq_of_lbl_eq_inr h ha) hb
  · exact fun h => absurd (Finset.mem_univ a) h

theorem stendhalOfKLR_redDotSum (r : Fin ℓ) : stendhalOfKLR Q Λ ν (redDotSum Q Λ ν r) = 0 := by
  apply Subtype.ext
  rw [stendhalOfKLR_val]
  change _ = (0 : StendhalAlgebraAllOrders k Q Λ ν)
  rw [redDotSum, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [redDots, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rw [map_mul]
    change StendhalAlgebraAllOrders.x b * StendhalAlgebraAllOrders.e i * _ = _
    rw [StendhalAlgebraAllOrders.x_mul_e_of_red b i (by rw [h]; rfl), zero_mul]
  · rw [zero_mul, map_zero, zero_mul]

theorem stendhalOfKLR_e_of_not {i : Seq μ} (hi : ¬ IsRedOrdered i) :
    stendhalOfKLR Q Λ ν (e i) = 0 := by
  classical
  apply Subtype.ext
  rw [stendhalOfKLR_val]
  change StendhalAlgebraAllOrders.e i * _ = (0 : StendhalAlgebraAllOrders k Q Λ ν)
  rw [StendhalAlgebraAllOrders.e_mul_redOrderedIdem, ite_eq_right_iff.2 fun h => absurd h hi]

/-! ### Modules killed by the generators of the kernel -/

section Annihilator

variable {M : Type} [AddCommGroup M] [Module R M]
  (hidem : ∀ i : Seq μ, ¬ IsRedOrdered i → ∀ y : M, (e i : R) • y = 0)
  (hdot : ∀ (r : Fin ℓ) (y : M), redDotSum Q Λ ν r • y = 0)

include hdot in
theorem x_mul_e_smul_of_red (a : Fin m) (i : Seq μ) (h : (i.lbl a).isRight) (y : M) :
    (x a * e i : R) • y = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, i.lbl a = .inr r := by
    rcases hi : i.lbl a with c | r
    · rw [hi] at h; exact absurd h (by simp)
    · exact ⟨r, rfl⟩
  rw [← redDots_mul_e_of_lbl hr, ← redDotSum_mul_e, mul_smul, hdot]

include hidem in
theorem ψ_mul_e_smul_of_red (j : ℕ) (h : j + 1 < m) (i : Seq μ)
    (h₁ : (i.lbl ⟨j, by omega⟩).isRight) (h₂ : (i.lbl ⟨j + 1, h⟩).isRight) (y : M) :
    (ψ j * e i : R) • y = 0 := by
  by_cases hi : IsRedOrdered i
  · rw [ψ_mul_e, mul_smul]
    refine hidem _ (fun ht => ?_) _
    obtain ⟨r₁, hr₁⟩ : ∃ r, i.lbl ⟨j, by omega⟩ = .inr r := by
      rcases hc : i.lbl ⟨j, by omega⟩ with c | r
      · rw [hc] at h₁; exact absurd h₁ (by simp)
      · exact ⟨r, rfl⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r, i.lbl ⟨j + 1, h⟩ = .inr r := by
      rcases hc : i.lbl ⟨j + 1, h⟩ with c | r
      · rw [hc] at h₂; exact absurd h₂ (by simp)
      · exact ⟨r, rfl⟩
    have hlt := hi ⟨j, by omega⟩ ⟨j + 1, h⟩ r₁ r₂ (by simp [Fin.lt_def]) hr₁ hr₂
    have hlt' := ht ⟨j, by omega⟩ ⟨j + 1, h⟩ r₂ r₁ (by simp [Fin.lt_def])
      ((lbl_sadj_left h i).trans hr₂) ((lbl_sadj_right h i).trans hr₁)
    exact absurd (hlt.trans hlt') (lt_irrefl _)
  · rw [mul_smul, hidem i hi, smul_zero]

variable (Q Λ ν M) in
/-- The action of the free algebra on an `R`-module, through `R`. -/
def freeActionKLR : FreeAlgebra k (Gen μ) →+* AddMonoid.End M :=
  (Module.toAddMonoidEnd R M).comp (KLRAlgebra.mk k (stendhalQ Q Λ) μ).toRingHom

include hidem hdot in
theorem freeActionKLR_rel ⦃a b : FreeAlgebra k (Gen μ)⦄ (h : Stendhal.Rel k Q Λ ν a b) :
    freeActionKLR Q Λ ν M a = freeActionKLR Q Λ ν M b := by
  cases h with
  | klr h =>
    simp only [freeActionKLR, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, KLRAlgebra.rel h]
  | red_dot a i h =>
    refine AddMonoidHom.ext fun y => ?_
    change (KLRAlgebra.mk k (stendhalQ Q Λ) μ (fx k μ a * fe k μ i)) • y =
      (KLRAlgebra.mk k (stendhalQ Q Λ) μ 0) • y
    rw [map_zero, zero_smul, map_mul]
    exact x_mul_e_smul_of_red hdot a i h y
  | red_cross j h i h₁ h₂ =>
    refine AddMonoidHom.ext fun y => ?_
    change (KLRAlgebra.mk k (stendhalQ Q Λ) μ (fψ k μ j * fe k μ i)) • y =
      (KLRAlgebra.mk k (stendhalQ Q Λ) μ 0) • y
    rw [map_zero, zero_smul, map_mul]
    exact ψ_mul_e_smul_of_red hidem j h i h₁ h₂ y

include hidem hdot in
/-- **An `R`-module killed by the idempotents with red strands out of order and by the red
dots is killed by the kernel of `R → T̃^λ`.** -/
theorem smul_eq_zero_of_stendhalOfKLR_eq_zero (a : R) (ha : stendhalOfKLR Q Λ ν a = 0)
    (y : M) : a • y = 0 := by
  classical
  let φ : StendhalAlgebraAllOrders k Q Λ ν →+* AddMonoid.End M :=
    RingQuot.lift ⟨freeActionKLR Q Λ ν M, freeActionKLR_rel hidem hdot⟩
  have hφ : ∀ b : R, φ (πA b) = Module.toAddMonoidEnd R M b := fun b => by
    obtain ⟨w, rfl⟩ := KLRAlgebra.mk_surjective (Q := stendhalQ Q Λ) b
    rw [StendhalAlgebraAllOrders.ofKLR_mk]
    have h := RingQuot.lift_mkRingHom_apply (freeActionKLR Q Λ ν M)
      (freeActionKLR_rel hidem hdot) w
    rw [← RingQuot.mkAlgHom_coe k] at h
    exact h
  have hE : ∀ z : M, φ (Ered) z = z := fun z => by
    rw [StendhalAlgebraAllOrders.redOrderedIdem, map_sum]
    have h1 : z = ∑ i : Seq μ, (e i : R) • z := by rw [← Finset.sum_smul, sum_e, one_smul]
    conv_rhs => rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Seq μ => IsRedOrdered i),
      Finset.sum_eq_zero (s := Finset.univ.filter fun i : Seq μ => ¬ IsRedOrdered i)
        (fun i hi => hidem i (Finset.mem_filter.1 hi).2 z), add_zero]
    refine (AddMonoidHom.finsetSum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (fun f : AddMonoid.End M => f z) (hφ (e i))
  have h0 : πA a * Ered = 0 := by
    rw [← stendhalOfKLR_val, ha]
    rfl
  have h2 := congrArg (fun f : AddMonoid.End M => f y) (hφ a)
  change φ (πA a) y = a • y at h2
  rw [← h2, ← hE y]
  change (φ (πA a) * φ (Ered)) y = 0
  rw [← map_mul, h0, map_zero]
  rfl

end Annihilator

/-! ### Right orthogonality -/

/-- **Right orthogonality over `T̃^λ` gives right orthogonality over the KLR algebra**
(Webster v3, proof of Lemma 7.19, trace half: the passage from (IC) over `T̃` to the window
algebra). For `T̃^λ`-modules `L` and `G`, regarded as modules over `R` through `stendhalOfKLR`
(`hL`, `hG`), if `G` is right orthogonal to `L` over `T̃^λ`, then also over `R`. -/
theorem isRightOrthogonal_klr_of_stendhal {L G : Type} [AddCommGroup L] [Module R L]
    [Module (StendhalAlgebra k Q Λ ν) L] [AddCommGroup G] [Module R G]
    [Module (StendhalAlgebra k Q Λ ν) G]
    (hL : ∀ (a : R) (l : L), stendhalOfKLR Q Λ ν a • l = a • l)
    (hG : ∀ (a : R) (y : G), stendhalOfKLR Q Λ ν a • y = a • y)
    (h : IsRightOrthogonal (StendhalAlgebra k Q Λ ν) L G) : IsRightOrthogonal R L G :=
  IsRightOrthogonal.of_surjective (ρ := (stendhalOfKLR Q Λ ν).toRingHom)
    (stendhalOfKLR_surjective Q Λ ν) hL hG
    (fun s => ∃ i : Seq μ, ¬ IsRedOrdered i ∧ s = e i)
    (fun z => ∃ r, z = redDotSum Q Λ ν r)
    (fun _ ⟨i, hi, hs⟩ => hs ▸ ⟨e_mul_self i, stendhalOfKLR_e_of_not hi⟩)
    (fun _ ⟨r, hz⟩ => hz ▸ ⟨redDotSum_commute r, stendhalOfKLR_redDotSum r⟩)
    (fun _ _ _ hPi hPz a ha p =>
      smul_eq_zero_of_stendhalOfKLR_eq_zero (fun i hi => hPi _ ⟨i, hi, rfl⟩)
        (fun r => hPz _ ⟨r, rfl⟩) a ha p)
    h

end Categorification.Stendhal
