/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutBotCorner

/-!
# Black strands entering the window in a lower Mackey layer

In the head-strand filtration for the trace half of Webster, arXiv:1309.3796v3, §7.3,
Lemma 7.19, the first top block consists of the prefix of the loading followed by the window.
Refining this block at the start of the window gives a second Mackey datum. In a lower layer,
fewer strands from the original second block reach the first top block than there are strands
in the window. Therefore the part of the window from the original first block is nonempty.
It consists entirely of black strands, since the first block and the window have disjoint red
labels. This is the black content for the induced-module comparison on a lower layer.
-/

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra

variable {I : Type} {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ} {θ ν₀ : Multiset I}

local notation "C" => I ⊕ Fin (j + (2 + (ℓ - j)))
local notation "A" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
local notation "W" => Multiset.map (windowColour j hj) (stendhalWeight 2 ν₀)

private theorem headLayerMackey_windowBlack {ν ν' δ p : Multiset C}
    (q : MackeyQuad ν ν' A δ) (r : MackeyQuad p W q.α q.β)
    (hc : Multiset.card q.β < Multiset.card (stendhalWeight 2 ν₀)) :
    r.γ ≠ 0 ∧ ∀ x ∈ r.γ, x.isLeft := by
  constructor
  · intro hn
    have hδ : r.δ ≤ q.β := le_of_le_of_eq (Multiset.le_add_left _ _) r.h₄
    have hcard := Multiset.card_le_card hδ
    have hsum := congrArg Multiset.card r.h₂
    rw [hn, zero_add, Multiset.card_map] at hsum
    omega
  · intro x hx
    rcases x with i | i
    · rfl
    · have hγA : r.γ ≤ A :=
        (le_of_le_of_eq (Multiset.le_add_left _ _) r.h₃).trans
          (le_of_le_of_eq (Multiset.le_add_right _ _) q.h₃)
      have hγW : r.γ ≤ W := le_of_le_of_eq (Multiset.le_add_right _ _) r.h₂
      have hA := Multiset.mem_of_le hγA hx
      have hW := Multiset.mem_of_le hγW hx
      have hiA : i.val < j := by
        obtain ⟨a, _, ha⟩ := Multiset.mem_map.1 hA
        rcases a with a | a
        · cases ha
        · have h := congrArg Fin.val (Sum.inr.inj ha)
          exact h ▸ a.isLt
      have hiW : j ≤ i.val := by
        rw [windowWeight_eq_map] at hW
        obtain ⟨a, _, ha⟩ := Multiset.mem_map.1 hW
        rcases a with a | a
        · cases ha
        · have h := congrArg Fin.val (Sum.inr.inj ha)
          change j + a.val = i.val at h
          omega
      exact False.elim ((Nat.not_lt_of_ge hiW) hiA)

private theorem map_leftContent {R : Type} (m : Multiset (I ⊕ R))
    (hm : ∀ x ∈ m, x.isLeft) : (m.filterMap Sum.getLeft?).map Sum.inl = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons x m ih =>
    have hx := hm x (Multiset.mem_cons_self _ _)
    rcases x with i | r
    · rw [Multiset.filterMap_cons_some Sum.getLeft? (.inl i) m rfl, Multiset.map_cons,
        ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)]
    · exact Bool.noConfusion hx

private theorem filterMap_none {α β : Type} (m : Multiset α) :
    Multiset.filterMap (fun _ : α => (none : Option β)) m = 0 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons x m ih => rw [Multiset.filterMap_cons_none x m rfl, ih]

private theorem windowWeight_eq_leftContent_add (η : Multiset I) :
    (stendhalWeight 2 η).map (windowColour j hj) =
      η.map (Sum.inl : I → C) + (Finset.univ.val : Multiset (Fin 2)).map
        (windowColour j hj ∘ Sum.inr) := by
  rw [stendhalWeight, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

/-- In a lower head-strand layer, the part of the window from the first bottom block is a
nonempty black block of weight `b`. The other part carries both red labels and the remaining
black weight `η`. These are the weights used for induction from the two window factors. -/
theorem headLayerMackey_windowWeights {ν ν' δ p : Multiset C}
    (q : MackeyQuad ν ν' A δ) (r : MackeyQuad p W q.α q.β)
    (hc : Multiset.card q.β < Multiset.card (stendhalWeight 2 ν₀)) :
    ∃ b η : Multiset I, b ≠ 0 ∧ b + η = ν₀ ∧
      r.γ = b.map Sum.inl ∧ r.δ = (stendhalWeight 2 η).map (windowColour j hj) := by
  obtain ⟨hne, hleft⟩ := headLayerMackey_windowBlack q r hc
  let b := r.γ.filterMap Sum.getLeft?
  let η := r.δ.filterMap Sum.getLeft?
  have hb : b.map (Sum.inl : I → C) = r.γ := map_leftContent r.γ hleft
  have hsum : b + η = ν₀ := by
    have hw : Multiset.filterMap (Sum.getLeft? : C → Option I) W = ν₀ := by
      rw [windowWeight_eq_leftContent_add, Multiset.filterMap_add,
        Multiset.filterMap_map, Multiset.filterMap_map]
      simp [Function.comp_def, windowColour_eq_comp, filterMap_none]
    have h := congrArg (Multiset.filterMap (Sum.getLeft? : C → Option I)) r.h₂
    rwa [Multiset.filterMap_add, hw] at h
  refine ⟨b, η, fun he => hne (by rw [← hb, he, Multiset.map_zero]), hsum, hb.symm, ?_⟩
  apply add_left_cancel (a := r.γ)
  calc
    r.γ + r.δ = W := r.h₂
    _ = (stendhalWeight 2 (b + η)).map (windowColour j hj) :=
      congrArg (fun u => (stendhalWeight 2 u).map (windowColour j hj)) hsum.symm
    _ = r.γ + (stendhalWeight 2 η).map (windowColour j hj) := by
      rw [windowWeight_eq_leftContent_add (hj := hj) (b + η),
        windowWeight_eq_leftContent_add (hj := hj) η, Multiset.map_add, add_assoc, hb]

end Categorification.Stendhal.CupCap
