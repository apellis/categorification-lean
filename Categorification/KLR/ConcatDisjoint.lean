/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.InductionFree

/-!
# Concatenation of KLR algebras with disjoint colours

Khovanov–Lauda I (arXiv:0803.4121v2), §2.6, Proposition 2.16: `1_{ν,ν'} R(ν + ν')` is a free
left `R(ν) ⊗ R(ν')`-module with basis `ŵ_u = 1_{ν,ν'} ψ_{σ(u)}`, `u` running over the shuffles.
When no colour of `ν` occurs in `ν'`, a shuffle `u` with `u⁻¹(ij)` again a concatenation is the
identity (`shuffle_eq_one_of_smul_append_mem`), so `ŵ_u 1_{ν,ν'} = 0` for `u ≠ 1`. Hence the
corner `1_{ν,ν'} R(ν + ν') 1_{ν,ν'}` is the image of the concatenation
`ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` (`oneConcat_mul_mul_oneConcat_mem_range`), which is
injective (`KLRAlgebra.concat_injective`).

This is the KLR step of Webster, arXiv:1309.3796v3, Corollary 5.27, where the colours of
different copies of `g` in `g^{⊕n}` are distinct.
-/

namespace Categorification.KLR

open Equiv TypeA
open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' : Multiset I}

namespace KLRAlgebra

private theorem eq_id_of_strictMono {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    g = id := by
  have hs : Function.Surjective g := Finite.injective_iff_surjective.1 hg.injective
  have := Subsingleton.elim (hg.orderIsoOfSurjective g hs) (OrderIso.refl _)
  funext x
  exact congrArg (fun φ : Fin n ≃o Fin n => φ x) this

/-- **A shuffle preserving disjoint colours is the identity.** If no colour of `ν` occurs in
`ν'` and `u⁻¹(ij)` is again a concatenation for a shuffle `u`, then `u = 1`. -/
theorem shuffle_eq_one_of_smul_append_mem (hdisj : ∀ a ∈ ν, a ∉ ν')
    {u : Perm (Fin (Multiset.card (ν + ν')))} (hu : IsShuffle (Seq.card_add' ν ν') u)
    {i : Seq ν} {j : Seq ν'} (hm : u⁻¹ • i.append j ∈ concatSet ν ν') : u = 1 := by
  obtain ⟨i', j', h'⟩ := mem_concatSet.1 hm
  have hval : ∀ c, (i'.append j').1 c = (i.append j).1 (u c) := fun c => by
    rw [h']; rfl
  set B := blockEquiv (Seq.card_add' ν ν')
  -- `u` maps the first block into the first block
  have hL : ∀ x, ∃ x', u (B (Sum.inl x)) = B (Sum.inl x') := by
    intro x
    obtain ⟨t, ht⟩ := B.surjective (u (B (Sum.inl x)))
    cases t with
    | inl x' => exact ⟨x', ht.symm⟩
    | inr y =>
      exfalso
      have h1 := hval (B (Sum.inl x))
      rw [← ht] at h1
      rw [show B (Sum.inl x) = Seq.posL ν' x from rfl, show B (Sum.inr y) = Seq.posR ν y from rfl,
        Seq.append_posL, Seq.append_posR] at h1
      exact hdisj _ (i'.mem x) (h1 ▸ j.mem y)
  choose f hf using hL
  have hfi : Function.Injective f := fun x x' h => by
    have := congrArg B (congrArg Sum.inl h)
    rw [← hf, ← hf] at this
    exact Sum.inl_injective (B.injective (u.injective this))
  have hfs := Finite.injective_iff_surjective.1 hfi
  -- `u⁻¹` maps the first block into the first block
  have hL' : ∀ x', ∃ x, u⁻¹ (B (Sum.inl x')) = B (Sum.inl x) := by
    intro x'
    obtain ⟨x, rfl⟩ := hfs x'
    exact ⟨x, (Perm.eq_inv_iff_eq.2 (hf x)).symm⟩
  choose g hg using hL'
  have hgm : StrictMono g := fun x x' h => by
    have := hu.1 h
    simp only at this
    rwa [hg, hg, blockEquiv_inl_lt_inl] at this
  have hg1 := eq_id_of_strictMono hgm
  -- `u⁻¹` maps the second block into the second block
  have hR : ∀ y, ∃ y', u⁻¹ (B (Sum.inr y)) = B (Sum.inr y') := by
    intro y
    obtain ⟨t, ht⟩ := B.surjective (u⁻¹ (B (Sum.inr y)))
    cases t with
    | inr y' => exact ⟨y', ht.symm⟩
    | inl x =>
      exfalso
      have h1 : u⁻¹ (B (Sum.inl x)) = B (Sum.inl x) := by rw [hg, hg1]; rfl
      rw [← h1] at ht
      exact Sum.inl_ne_inr (B.injective (u⁻¹.injective ht))
  choose g' hg' using hR
  have hgm' : StrictMono g' := fun y y' h => by
    have := hu.2 h
    simp only at this
    rwa [hg', hg', blockEquiv_inr_lt_inr] at this
  have hg2 := eq_id_of_strictMono hgm'
  rw [← inv_eq_one]
  ext c
  obtain ⟨t, rfl⟩ := B.surjective c
  cases t with
  | inl x => rw [hg, hg1]; rfl
  | inr y => rw [hg', hg2]; rfl

/-- For disjoint colours, `ŵ_u 1_{ν,ν'} = 0` unless `u` is the identity. -/
theorem hatW_mul_oneConcat (hdisj : ∀ a ∈ ν, a ∉ ν')
    (σ : Shuffle (Seq.card_add' ν ν') → List ℕ)
    (hσ : ∀ u, wordProd (Multiset.card (ν + ν')) (σ u) = u.1)
    {u : Shuffle (Seq.card_add' ν ν')} (hu : u.1 ≠ 1) :
    (hatW σ u * oneConcat Q ν ν' : KLRAlgebra k Q (ν + ν')) = 0 := by
  rw [hatW_eq_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mul_assoc, oneConcat, e_mul_eSum, hσ, ite_eq_right, mul_zero]
  exact fun hm => absurd (shuffle_eq_one_of_smul_append_mem hdisj u.2 hm) hu

/-- **The disjoint-colour corner is the image of concatenation.** If no colour of `ν` occurs in
`ν'`, every element of `1_{ν,ν'} R(ν + ν') 1_{ν,ν'}` is `ι_{ν,ν'}(t)` for some
`t ∈ R(ν) ⊗ R(ν')` (from Khovanov–Lauda I, arXiv:0803.4121v2, Proposition 2.16). -/
theorem oneConcat_mul_mul_oneConcat_mem_range (hsym : KLRSymm Q) (hdisj : ∀ a ∈ ν, a ∉ ν')
    (r : KLRAlgebra k Q (ν + ν')) :
    oneConcat Q ν ν' * r * oneConcat Q ν ν' ∈ LinearMap.range (concat Q ν ν') := by
  let σ : Shuffle (Seq.card_add' ν ν') → List ℕ := fun u => canWord _ u.1
  have hσ : ∀ u : Shuffle (Seq.card_add' ν ν'),
      IsReduced _ (σ u) ∧ wordProd _ (σ u) = u.1 :=
    fun u => ⟨isReduced_canWord _ u.1, wordProd_canWord _ u.1⟩
  have hbij := freeMap_bijective (Q := Q) hsym (canWord _) (canWord _) σ
    (fun a => ⟨isReduced_canWord _ a, wordProd_canWord _ a⟩)
    (fun b => ⟨isReduced_canWord _ b, wordProd_canWord _ b⟩) hσ
  have hr : oneConcat Q ν ν' * r ∈ oneConcatSub (ν := ν) (ν' := ν') Q :=
    mem_oneConcatSub.2 (by rw [← mul_assoc, oneConcat_idem.eq])
  obtain ⟨f, hf⟩ := hbij.2 ⟨_, hr⟩
  let u₁ : Shuffle (Seq.card_add' ν ν') := ⟨1, isShuffle_one _⟩
  have hval : oneConcat Q ν ν' * r =
      f.sum fun u t => concat Q ν ν' t * hatW σ u := by
    have h := congrArg Subtype.val hf
    simp only [freeMap, Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [Finsupp.sum, ← h, Submodule.coe_sum]
    rfl
  refine ⟨f u₁, ?_⟩
  rw [hval, Finsupp.sum, Finset.sum_mul]
  have h1 : (hatW σ u₁ : KLRAlgebra k Q (ν + ν')) = oneConcat Q ν ν' := by
    rw [hatW, show σ u₁ = [] from canWord_one _, ψw_nil, mul_one]
  rw [Finset.sum_eq_single u₁]
  · rw [mul_assoc, h1, oneConcat_idem.eq, concat_mul_oneConcat]
  · intro u _ hu
    rw [mul_assoc, hatW_mul_oneConcat hdisj σ (fun u => (hσ u).2)
      (fun h => hu (Subtype.ext h)), mul_zero]
  · intro hu
    simp [Finsupp.notMem_support_iff.1 hu]

end KLRAlgebra

end Categorification.KLR
