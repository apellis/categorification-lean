/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BraidReturnHigherSeam
import Categorification.WeightedKLR.RedStrands.BlockShuffleQuotientCrossing

/-!
# Short-shuffle coordinates of the return black pass

Webster v3, §6.1, proof of Lemma 6.9, and §7.3, proof of Lemma 7.19.
The full intermediate corner element exposed by the black pass in the
return tensor extends the one-letter incoming shuffle. Its localized
quotient coordinates are exactly the selected exterior loading projector.
-/

noncomputable section

namespace Categorification.Stendhal.RedBlock

open KLR KLRAlgebra TypeA BraidedStendhalAlgebra

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type*} [CommRing k] {ℓ : ℕ}
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
    (L M : List (Fin ℓ × Multiset I)) (f : Fin 2 ↪ Fin ℓ) (β : Multiset I) {ν : Multiset I}

local notation "row" => adjacentRow L M f β
local notation "μ" => stendhalWeight ℓ ν
local notation "m" => Multiset.card μ
local notation "R" => KLRAlgebra k (stendhalQ Q Λ) μ
local notation "P" => projection Q Λ row
local notation "κ" => L.map Prod.fst ++ f 0 :: f 1 :: M.map Prod.fst
local notation "α" => fun r i => boundaryCount (cut (f 0) (f 1) r) i row
local notation "J" => blockUpperIdeal k Q Λ ν (f 0) (f 1) α κ
local notation "q" => RingCon.mkₐ k (TwoSidedIdeal.ringCon J)
local notation "F" => AlgHom.comp (violMk k Q Λ ν) (ofKLR k Q Λ ν)
local notation "π" => AlgHom.comp q F

/-- On a one-letter incoming shuffle the intermediate corner element in
`returnBraidCut_blackPass_slide` has only the extended coordinate. At a matching
loading, that coordinate is the idempotent of its exterior block tuple. -/
theorem quotientCoordinate_returnBlackPass_short
    (h : weightSum row = μ) {n : ℕ} (index : Fin n ≃ ShuffleIndex row)
    (w : Fin n → R) (G : Fin n → (J).ringCon.Quotient →ₗ[k] quotients Q Λ row)
    (bottom : Fin n → Seq μ → diagrams Q Λ row)
    (hw : ∀ i, w i = (affineStackBlocks Q Λ L M f β h) 1 * ψw (shuffleWord row (index i)))
    (hfilt : ∀ i y n, y ∈ filt k (stendhalQ Q Λ) μ n →
      G i (π y) ∈ (blockShuffleFilt Q Λ row (index i) n).map (P).toLinearMap)
    (hmul : ∀ i x y, G i (π ((affineStackBlocks Q Λ L M f β h) x * y)) = P x * G i (π y))
    (hbottom : ∀ i y s, G i (π (y * e s)) = G i (π y) * P (bottom i s))
    (hself : ∀ i, G i (π (w i)) = 1)
    (hother : ∀ d i, d ≠ i → G d (π (w i)) = 0)
    (i v d : Fin n) (j : ℕ) (hj : j + 1 < (weightSum row).card)
    (hi : shuffleWord row (index i) = [j + 1])
    (ha : shufflePerm row (index i) ⟨j, by omega⟩ < shufflePerm row (index i) ⟨j + 1, hj⟩)
    (hv : shufflePerm row (index v) = shufflePerm row (index i) * sadj _ j)
    (s : Seq μ) (hs : redWord s = κ)
    (ht : redWord (sadj m (j + 1) • (sadj m j • s)) = κ)
    (hp : IndexedLoadingProjector Q Λ row (index v) (Seq.cast h.symm s) (bottom v s))
    (l : Loadings row)
    (hl : wordProd (weightSum row).card (shuffleWord row (index v)) • (Seq.cast h.symm s) =
      place row l) :
    G d (q ((returnBlackPassCorner Q Λ (ν := ν) κ j).1 * F (e s))) =
      if d = v then P (loadingIdem Q Λ row l) else 0 := by
  let r : R := redIdem k Q Λ κ
  let A : R := ψ (j + 1) * ψ j
  have he : r * e s = e s := by rw [redIdem_mul_e, ite_eq_left hs]
  have hr : (e s : R) * r = e s := by rw [e_mul_redIdem, ite_eq_left hs]
  have hpin : r * (A * e s) * r = A * e s := by
    have htop : redWord (wordProd m [j + 1, j] • s) = κ := by
      simpa only [wordProd_cons, wordProd_nil, mul_one, mul_smul] using ht
    have hp := redIdem_mul_std (k := k) (Q := Q) (Λ := Λ) κ κ [j + 1, j] 1 s
    simpa only [htop, hs, and_self, ↓reduceIte, ψw_cons, ψw_nil, mul_one, map_one, A, r] using hp
  have hcut : ((returnBlackPassCorner Q Λ (ν := ν) κ j).1) * F (e s) = F (A * e s) := by
    have hl : r * (A * e s) = A * e s := by
      rwa [mul_assoc r (A * e s) r, mul_assoc A (e s) r, hr] at hpin
    change (F r * F A * F r) * F (e s) = F (A * e s)
    rw [← map_mul, ← map_mul, ← map_mul, mul_assoc (r * A) r, he, mul_assoc r A, hl]
  have hw' : w i = (affineStackBlocks Q Λ L M f β h) 1 * ψ (j + 1) := by
    rw [hw i, hi, ψw_cons, ψw_nil, mul_one]
  have hred : G d (π (w i * ψ j * e s)) = G d (π (A * e s)) := by
    rw [hw', mul_assoc ((affineStackBlocks Q Λ L M f β h) 1) (ψ (j + 1)),
      mul_assoc ((affineStackBlocks Q Λ L M f β h) 1), hmul, map_one, one_mul]
  rw [hcut]
  change G d (π (A * e s)) = _
  rw [← hred]
  have hstep := quotientCoordinate_external_right_ascent Q Λ L M f β h index w G bottom hw
    hfilt hmul hbottom hself hother i v d j hj ha hv s (Or.inl (by simp [hi]))
  by_cases hd : d = v
  · subst d
    simpa only [ite_eq_left rfl, hp.matched l hl] using hstep
  · simpa only [ite_eq_right hd] using hstep

end Categorification.Stendhal.RedBlock
