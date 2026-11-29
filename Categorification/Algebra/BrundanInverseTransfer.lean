/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.SumInvPointwise
import Categorification.TwoRep.RouqLocTransport

/-!
# Brundan's leftward cup and cap are preserved by functors commuting with Rouquier's data

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, Definition 1.1,
(1.8), (1.9) and (1.14)–(1.18). In Rouquier's definition only the rightward cups and caps, the
dots and the crossings are given; Rouquier's map `(σ, ε x^m)` (if `⟨h_i, λ⟩ ≥ 0`) or
`(σ, x^m η)` (if `⟨h_i, λ⟩ ≤ 0`) is required to be invertible, and Brundan defines the leftward
crossing `σ'`, the leftward cup `η'` and the leftward cap `ε'` from the entries of its inverse:
`η'` is the last entry of the inverse of (1.8) if `⟨h_i, λ⟩ > 0` (1.14) and is
`σ' ∘ (x^{-⟨h_i, λ⟩} η)` otherwise (1.18); `ε'` is the last entry of the inverse of (1.9) if
`⟨h_i, λ⟩ < 0` (1.15) and is `-(ε x^{⟨h_i, λ⟩}) ∘ σ'` otherwise (1.17).

This file records the pointwise form of these definitions in a preadditive category
(`TwoRep.BrundanInv`, with `BrundanInv.cupL`, `BrundanInv.capL`, the same formulas as
`TwoRep.RouqLoc.cupL`, `TwoRep.RouqLoc.capL`), and proves:

* the entries of explicit inverses are unique, also when the numbers of summands differ, in
  which case the summand is a zero object (`SumInvTo.f'_unique`, `SumInvTo.g'_unique`,
  `SumInvFrom.f'_unique`, `SumInvFrom.g'_unique`, `SumInvTo.f'_eq_sumInvFrom`,
  `BrundanInv.isZero_of_ne`); hence the leftward cup and cap do not depend on the choice of
  inverse, nor on the weight once the summand is nonzero (`BrundanInv.cupL_eq`,
  `BrundanInv.capL_eq`);
* **an additive functor that commutes with `σ`, the dotted rightward caps and the dotted
  rightward cups commutes with the leftward cup and cap** (`BrundanInv.map_cupL`,
  `BrundanInv.map_capL`).

This is the step of Brundan's uniqueness of the second adjunction used in Webster,
arXiv:1309.3796v3, §7.3, proof of Proposition 7.21: a functor commuting with Rouquier's data
commutes with the leftward cups and caps defined by Brundan's formulas.
-/

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Limits

variable {D : Type*} [Category D] [Preadditive D]

/-! ### Uniqueness of the entries of explicit inverses -/

section Unique

variable {X Y Z : D}

/-- Two explicit inverses of `(f, g)` with `n₁ < n₂` summands force the summand to vanish. -/
theorem SumInvTo.id_eq_zero_of_lt {f : X ⟶ Y} {g : ℕ → (X ⟶ Z)} {n₁ n₂ : ℕ}
    (S₁ : SumInvTo f g n₁) (S₂ : SumInvTo f g n₂) (h : n₁ < n₂) : 𝟙 Z = 0 := by
  have hg : S₂.g' n₁ = 0 := by
    calc S₂.g' n₁ = S₂.g' n₁ ≫ (f ≫ S₁.f' + ∑ m ∈ Finset.range n₁, g m ≫ S₁.g' m) := by
          rw [S₁.total, Category.comp_id]
      _ = 0 := by
          rw [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, S₂.gf n₁ h,
            zero_comp, zero_add]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm' := Finset.mem_range.1 hm
          rw [← Category.assoc, S₂.gg n₁ m h (by omega), ite_eq_right (by omega), zero_comp]
  have := S₂.gg n₁ n₁ h h
  rw [ite_eq_left rfl, hg, zero_comp] at this
  exact this.symm

/-- Two explicit inverses of `(f, g)` out of a sum with `n₁ < n₂` summands force the summand to
vanish. -/
theorem SumInvFrom.id_eq_zero_of_lt {f : Y ⟶ X} {g : ℕ → (Z ⟶ X)} {n₁ n₂ : ℕ}
    (S₁ : SumInvFrom f g n₁) (S₂ : SumInvFrom f g n₂) (h : n₁ < n₂) : 𝟙 Z = 0 := by
  have hg : S₂.g' n₁ = 0 := by
    calc S₂.g' n₁ = (S₁.f' ≫ f + ∑ m ∈ Finset.range n₁, S₁.g' m ≫ g m) ≫ S₂.g' n₁ := by
          rw [S₁.total, Category.id_comp]
      _ = 0 := by
          rw [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, S₂.fg n₁ h,
            comp_zero, zero_add]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm' := Finset.mem_range.1 hm
          rw [Category.assoc, S₂.gg m n₁ (by omega) h, ite_eq_right (by omega), comp_zero]
  have := S₂.gg n₁ n₁ h h
  rw [ite_eq_left rfl, hg, comp_zero] at this
  exact this.symm

theorem SumInvTo.isZero_of_ne {f : X ⟶ Y} {g : ℕ → (X ⟶ Z)} {n₁ n₂ : ℕ}
    (S₁ : SumInvTo f g n₁) (S₂ : SumInvTo f g n₂) (h : n₁ ≠ n₂) : IsZero Z := by
  rw [IsZero.iff_id_eq_zero]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact S₁.id_eq_zero_of_lt S₂ h
  · exact S₂.id_eq_zero_of_lt S₁ h

theorem SumInvFrom.isZero_of_ne {f : Y ⟶ X} {g : ℕ → (Z ⟶ X)} {n₁ n₂ : ℕ}
    (S₁ : SumInvFrom f g n₁) (S₂ : SumInvFrom f g n₂) (h : n₁ ≠ n₂) : IsZero Z := by
  rw [IsZero.iff_id_eq_zero]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact S₁.id_eq_zero_of_lt S₂ h
  · exact S₂.id_eq_zero_of_lt S₁ h

/-- **The component `Y ⟶ X` of an explicit inverse is unique**, whatever the numbers of
summands. -/
theorem SumInvTo.f'_unique {f : X ⟶ Y} {g : ℕ → (X ⟶ Z)} {n₁ n₂ : ℕ}
    (S₁ : SumInvTo f g n₁) (S₂ : SumInvTo f g n₂) : S₁.f' = S₂.f' := by
  have hz : ∀ m, m < n₂ → S₁.f' ≫ g m = 0 := by
    intro m hm
    by_cases h : m < n₁
    · exact S₁.fg m h
    · exact (S₁.isZero_of_ne S₂ (by omega)).eq_of_tgt _ _
  calc S₁.f' = S₁.f' ≫ (f ≫ S₂.f' + ∑ m ∈ Finset.range n₂, g m ≫ S₂.g' m) := by
        rw [S₂.total, Category.comp_id]
    _ = S₂.f' := by
        rw [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, S₁.ff,
          Category.id_comp]
        rw [Finset.sum_eq_zero fun m hm => by
          rw [← Category.assoc, hz m (Finset.mem_range.1 hm), zero_comp], add_zero]

/-- **The components `Z ⟶ X` of an explicit inverse are unique.** -/
theorem SumInvTo.g'_unique {f : X ⟶ Y} {g : ℕ → (X ⟶ Z)} {n₁ n₂ : ℕ}
    (S₁ : SumInvTo f g n₁) (S₂ : SumInvTo f g n₂) {m : ℕ} (hm : m < n₁) :
    S₁.g' m = S₂.g' m := by
  by_cases h : n₁ = n₂
  · subst h
    calc S₁.g' m = S₁.g' m ≫ (f ≫ S₂.f' + ∑ k ∈ Finset.range n₁, g k ≫ S₂.g' k) := by
          rw [S₂.total, Category.comp_id]
      _ = S₂.g' m := by
          rw [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, S₁.gf m hm,
            zero_comp, zero_add]
          rw [Finset.sum_eq_single m]
          · rw [← Category.assoc, S₁.gg m m hm hm, ite_eq_left rfl, Category.id_comp]
          · intro k hk hkm
            rw [← Category.assoc, S₁.gg m k hm (Finset.mem_range.1 hk), ite_eq_right (Ne.symm hkm),
              zero_comp]
          · intro hm'
            exact absurd (Finset.mem_range.2 hm) hm'
  · exact (S₁.isZero_of_ne S₂ h).eq_of_src _ _

/-- **The component `X ⟶ Y` of an explicit inverse out of a sum is unique**, whatever the
numbers of summands. -/
theorem SumInvFrom.f'_unique {f : Y ⟶ X} {g : ℕ → (Z ⟶ X)} {n₁ n₂ : ℕ}
    (S₁ : SumInvFrom f g n₁) (S₂ : SumInvFrom f g n₂) : S₁.f' = S₂.f' := by
  have hz : ∀ m, m < n₂ → g m ≫ S₁.f' = 0 := by
    intro m hm
    by_cases h : m < n₁
    · exact S₁.gf m h
    · exact (S₁.isZero_of_ne S₂ (by omega)).eq_of_src _ _
  calc S₁.f' = (S₂.f' ≫ f + ∑ m ∈ Finset.range n₂, S₂.g' m ≫ g m) ≫ S₁.f' := by
        rw [S₂.total, Category.id_comp]
    _ = S₂.f' := by
        rw [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, S₁.ff,
          Category.comp_id]
        rw [Finset.sum_eq_zero fun m hm => by
          rw [Category.assoc, hz m (Finset.mem_range.1 hm), comp_zero], add_zero]

/-- **The components `X ⟶ Z` of an explicit inverse out of a sum are unique.** -/
theorem SumInvFrom.g'_unique {f : Y ⟶ X} {g : ℕ → (Z ⟶ X)} {n₁ n₂ : ℕ}
    (S₁ : SumInvFrom f g n₁) (S₂ : SumInvFrom f g n₂) {m : ℕ} (hm : m < n₁) :
    S₁.g' m = S₂.g' m := by
  by_cases h : n₁ = n₂
  · subst h
    calc S₁.g' m = (S₂.f' ≫ f + ∑ k ∈ Finset.range n₁, S₂.g' k ≫ g k) ≫ S₁.g' m := by
          rw [S₂.total, Category.id_comp]
      _ = S₂.g' m := by
          rw [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, S₁.fg m hm,
            comp_zero, zero_add]
          rw [Finset.sum_eq_single m]
          · rw [Category.assoc, S₁.gg m m hm hm, ite_eq_left rfl, Category.comp_id]
          · intro k hk hkm
            rw [Category.assoc, S₁.gg k m (Finset.mem_range.1 hk) hm, ite_eq_right hkm, comp_zero]
          · intro hm'
            exact absurd (Finset.mem_range.2 hm) hm'
  · exact (S₁.isZero_of_ne S₂ h).eq_of_tgt _ _

variable {A B : D} {σ : A ⟶ B}

/-- An inverse of a map into a sum and an inverse of the same map out of a sum have the same
component `B ⟶ A`: `σ` is then invertible. -/
theorem SumInvTo.f'_eq_sumInvFrom {c : ℕ → (A ⟶ Z)} {u : ℕ → (Z ⟶ B)} {n₁ n₂ : ℕ}
    (S₁ : SumInvTo σ c n₁) (S₂ : SumInvFrom σ u n₂) : S₁.f' = S₂.f' := by
  calc S₁.f' = S₁.f' ≫ σ ≫ S₂.f' := by rw [S₂.ff, Category.comp_id]
    _ = S₂.f' := by rw [← Category.assoc, S₁.ff, Category.id_comp]

/-- An inverse of a map into a sum and an inverse of the same map out of a sum, one of them with
a summand, force the summand to vanish. -/
theorem SumInvTo.isZero_of_sumInvFrom {c : ℕ → (A ⟶ Z)} {u : ℕ → (Z ⟶ B)} {n₁ n₂ : ℕ}
    (S₁ : SumInvTo σ c n₁) (S₂ : SumInvFrom σ u n₂) (h : 0 < n₁ ∨ 0 < n₂) : IsZero Z := by
  have e := S₁.f'_eq_sumInvFrom S₂
  rw [IsZero.iff_id_eq_zero]
  rcases h with h | h
  · have hs : ∑ m ∈ Finset.range n₁, c m ≫ S₁.g' m = 0 := by
      have t := S₁.total
      rw [e, S₂.ff] at t
      exact add_eq_left.1 t
    have hg : S₁.g' 0 = 0 := by
      have := congrArg (S₁.g' 0 ≫ ·) hs
      simp only [Preadditive.comp_sum, comp_zero] at this
      rw [Finset.sum_eq_single 0 (fun k hk hk0 => by
        rw [← Category.assoc, S₁.gg 0 k h (Finset.mem_range.1 hk), ite_eq_right (Ne.symm hk0),
          zero_comp]) (fun h' => absurd (Finset.mem_range.2 h) h'),
        ← Category.assoc, S₁.gg 0 0 h h, ite_eq_left rfl, Category.id_comp] at this
      exact this
    have := S₁.gg 0 0 h h
    rw [ite_eq_left rfl, hg, zero_comp] at this
    exact this.symm
  · have hs : ∑ m ∈ Finset.range n₂, S₂.g' m ≫ u m = 0 := by
      have t := S₂.total
      rw [← e, S₁.ff] at t
      exact add_eq_left.1 t
    have hg : S₂.g' 0 = 0 := by
      have := congrArg (· ≫ S₂.g' 0) hs
      simp only [Preadditive.sum_comp, zero_comp] at this
      rw [Finset.sum_eq_single 0 (fun k hk hk0 => by
        rw [Category.assoc, S₂.gg k 0 (Finset.mem_range.1 hk) h, ite_eq_right hk0, comp_zero])
        (fun h' => absurd (Finset.mem_range.2 h) h'),
        Category.assoc, S₂.gg 0 0 h h, ite_eq_left rfl, Category.comp_id] at this
      exact this
    have := S₂.gg 0 0 h h
    rw [ite_eq_left rfl, hg, comp_zero] at this
    exact this.symm

end Unique


/-! ### Brundan's leftward cup and cap at one object -/

section Brundan

variable {A B Z : D}

/-- **Rouquier's invertibility condition at one object** (Brundan, arXiv:1501.00350v1, (1.8) and
(1.9)): for a map `σ : A ⟶ B` (the rightward crossing `E F ⟶ F E`), dotted rightward caps
`c m : A ⟶ Z` and dotted rightward cups `u m : Z ⟶ B`, an explicit inverse of
`(σ, c 0, …, c (h - 1))` if `0 ≤ h` and of `(σ, u 0, …, u (-h - 1))` if `h ≤ 0`. This is the
pointwise form of the inverse data of `TwoRep.RouqLoc`. -/
structure BrundanInv (σ : A ⟶ B) (c : ℕ → (A ⟶ Z)) (u : ℕ → (Z ⟶ B)) (h : ℤ) where
  /-- Brundan (1.8): an inverse of `(σ, c 0, …, c (h - 1))` if `0 ≤ h`. -/
  invPos : 0 ≤ h → SumInvTo σ c h.toNat
  /-- Brundan (1.9): an inverse of `(σ, u 0, …, u (-h - 1))` if `h ≤ 0`. -/
  invNeg : h ≤ 0 → SumInvFrom σ u (-h).toNat

namespace BrundanInv

variable {σ : A ⟶ B} {c : ℕ → (A ⟶ Z)} {u : ℕ → (Z ⟶ B)} {h : ℤ}

/-- **The leftward crossing** `σ' : B ⟶ A` (Brundan (1.14)–(1.16)): minus the component
`B ⟶ A` of the inverse. -/
def sigL (L : BrundanInv σ c u h) : B ⟶ A :=
  if hh : 0 ≤ h then -(L.invPos hh).f' else -(L.invNeg (le_of_lt (not_le.mp hh))).f'

/-- **The leftward cup** `η' : Z ⟶ A` (Brundan (1.14), (1.18)): the last entry `Z ⟶ A` of the
inverse of (1.8) if `0 < h`, and `σ' ∘ u (-h)` otherwise (as `TwoRep.RouqLoc.cupL`). -/
def cupL (L : BrundanInv σ c u h) : Z ⟶ A :=
  if hh : 0 < h then (L.invPos hh.le).g' (h - 1).toNat else u (-h).toNat ≫ L.sigL

/-- **The leftward cap** `ε' : B ⟶ Z` (Brundan (1.15), (1.17)): the last entry `B ⟶ Z` of the
inverse of (1.9) if `h < 0`, and `-(c h ∘ σ')` otherwise (as `TwoRep.RouqLoc.capL`). -/
def capL (L : BrundanInv σ c u h) : B ⟶ Z :=
  if hh : h < 0 then (L.invNeg hh.le).g' (-h - 1).toNat else -(L.sigL ≫ c h.toNat)

/-- The leftward crossing does not depend on the inverse data, nor on the weight. -/
theorem sigL_eq {h₂ : ℤ} (L : BrundanInv σ c u h) (L₂ : BrundanInv σ c u h₂) :
    L.sigL = L₂.sigL := by
  unfold sigL
  split_ifs with h₁ h₂'
  · rw [SumInvTo.f'_unique]
  · rw [SumInvTo.f'_eq_sumInvFrom]
  · rw [SumInvTo.f'_eq_sumInvFrom]
  · rw [SumInvFrom.f'_unique]

/-- Inverse data at two different weights force the summand to vanish. -/
theorem isZero_of_ne {h₂ : ℤ} (L : BrundanInv σ c u h) (L₂ : BrundanInv σ c u h₂)
    (hne : h ≠ h₂) : IsZero Z := by
  rcases le_total 0 h with h₁ | h₁ <;> rcases le_total 0 h₂ with h₂' | h₂'
  · exact (L.invPos h₁).isZero_of_ne (L₂.invPos h₂') (by omega)
  · exact (L.invPos h₁).isZero_of_sumInvFrom (L₂.invNeg h₂') (by omega)
  · exact (L₂.invPos h₂').isZero_of_sumInvFrom (L.invNeg h₁) (by omega)
  · exact (L.invNeg h₁).isZero_of_ne (L₂.invNeg h₂') (by omega)

/-- **The leftward cup does not depend on the inverse data**, nor on the weight (two weights
force the summand to vanish). -/
theorem cupL_eq {h₂ : ℤ} (L : BrundanInv σ c u h) (L₂ : BrundanInv σ c u h₂) :
    L.cupL = L₂.cupL := by
  by_cases hne : h = h₂
  · subst hne
    unfold cupL
    split_ifs with hh
    · exact SumInvTo.g'_unique _ _ (by omega)
    · rw [L.sigL_eq L₂]
  · exact (L.isZero_of_ne L₂ hne).eq_of_src _ _

/-- **The leftward cap does not depend on the inverse data**, nor on the weight. -/
theorem capL_eq {h₂ : ℤ} (L : BrundanInv σ c u h) (L₂ : BrundanInv σ c u h₂) :
    L.capL = L₂.capL := by
  by_cases hne : h = h₂
  · subst hne
    unfold capL
    split_ifs with hh
    · exact SumInvFrom.g'_unique _ _ (by omega)
    · rw [L.sigL_eq L₂]
  · exact (L.isZero_of_ne L₂ hne).eq_of_tgt _ _

section Map

variable {D' : Type*} [Category D'] [Preadditive D'] (K : D ⥤ D') [K.Additive]
  {A₂ B₂ Z₂ : D'} {σ₂ : A₂ ⟶ B₂} {c₂ : ℕ → (A₂ ⟶ Z₂)} {u₂ : ℕ → (Z₂ ⟶ B₂)}
  (eA : K.obj A ≅ A₂) (eB : K.obj B ≅ B₂) (eZ : K.obj Z ≅ Z₂)
  (hσ : K.map σ ≫ eB.hom = eA.hom ≫ σ₂) (hc : ∀ m, K.map (c m) ≫ eZ.hom = eA.hom ≫ c₂ m)
  (hu : ∀ m, K.map (u m) ≫ eB.hom = eZ.hom ≫ u₂ m)

include hσ hc hu

/-- The inverse data transported along an additive functor and isomorphisms. -/
def transfer (L : BrundanInv σ c u h) : BrundanInv σ₂ c₂ u₂ h where
  invPos hh := ((L.invPos hh).map K).conj eA.symm eB eZ
    (by rw [Iso.symm_hom, Iso.eq_inv_comp, hσ])
    (fun m => by rw [Iso.symm_hom, Iso.eq_inv_comp, hc m])
  invNeg hh := ((L.invNeg hh).map K).conj eB eA.symm eZ.symm
    (by rw [Iso.symm_hom, Iso.eq_inv_comp, hσ])
    (fun m => by rw [Iso.symm_hom, Iso.eq_inv_comp, hu m])

theorem transfer_sigL (L : BrundanInv σ c u h) :
    (L.transfer K eA eB eZ hσ hc hu).sigL = eB.inv ≫ K.map L.sigL ≫ eA.hom := by
  unfold sigL
  split_ifs <;>
  · simp only [transfer, SumInvTo.conj, SumInvFrom.conj, SumInvTo.map, SumInvFrom.map,
      Iso.symm_inv, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]

theorem transfer_cupL (L : BrundanInv σ c u h) :
    (L.transfer K eA eB eZ hσ hc hu).cupL = eZ.inv ≫ K.map L.cupL ≫ eA.hom := by
  have hs := L.transfer_sigL K eA eB eZ hσ hc hu
  unfold cupL
  split_ifs
  · simp only [transfer, SumInvTo.conj, SumInvTo.map, Iso.symm_inv]
  · rw [hs, Functor.map_comp, (Iso.eq_inv_comp eZ).2 (hu _).symm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem transfer_capL (L : BrundanInv σ c u h) :
    (L.transfer K eA eB eZ hσ hc hu).capL = eB.inv ≫ K.map L.capL ≫ eZ.hom := by
  have hs := L.transfer_sigL K eA eB eZ hσ hc hu
  unfold capL
  split_ifs
  · simp only [transfer, SumInvFrom.conj, SumInvFrom.map, Iso.symm_inv]
  · rw [hs, Functor.map_neg, Functor.map_comp, (Iso.eq_inv_comp eA).2 (hc _).symm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.neg_comp,
      Preadditive.comp_neg]

/-- **An additive functor commuting with Rouquier's data commutes with Brundan's leftward cup**
(Brundan, arXiv:1501.00350v1, (1.14), (1.18)): if `K` carries `σ`, the dotted rightward caps
and the dotted rightward cups to those of a second inverse datum, up to the isomorphisms `eA`,
`eB`, `eZ`, then it carries the leftward cup to the leftward cup. The two weights may differ;
then the summand is zero. -/
theorem map_cupL {h₂ : ℤ} (L : BrundanInv σ c u h) (L₂ : BrundanInv σ₂ c₂ u₂ h₂) :
    K.map L.cupL ≫ eA.hom = eZ.hom ≫ L₂.cupL := by
  rw [← (L.transfer K eA eB eZ hσ hc hu).cupL_eq L₂, transfer_cupL, Iso.hom_inv_id_assoc]

/-- **An additive functor commuting with Rouquier's data commutes with Brundan's leftward cap**
(Brundan, arXiv:1501.00350v1, (1.15), (1.17)). -/
theorem map_capL {h₂ : ℤ} (L : BrundanInv σ c u h) (L₂ : BrundanInv σ₂ c₂ u₂ h₂) :
    K.map L.capL ≫ eZ.hom = eB.hom ≫ L₂.capL := by
  rw [← (L.transfer K eA eB eZ hσ hc hu).capL_eq L₂, transfer_capL, Iso.hom_inv_id_assoc]

end Map

end BrundanInv

end Brundan

end Categorification.TwoRep
