/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.BlockSumCrossing

/-!
# Crossings of block sums with block restrictions, with zero blocks off the image

A variant of `TwoRep.blockResCrossIso`: the map of fibres `fibreMap` need only be injective,
provided that the blocks outside its image are killed, i.e. `L a (r' d') ⋙ P' d'` has zero values
for every `a` with `s a = r' d'` not of the form `r a'` with `s' a' = d'`. Then the crossing
`blockRes r P ⋙ blockSum s' L' ⟶ blockSum s L ⋙ blockRes r' P'` assembled from blockwise
isomorphisms is still an isomorphism (`blockResCrossIsoOfZero`).

In the proof of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, Proposition 7.22, this assembles the commutation `𝕂 𝔈_i ≅ 𝔈⁺_i 𝕂` of the
coevaluation functor with restriction on weight spaces: on the blocks `γ` of `λ⁺` with
`{i} + γ = β + ν₀` and `i ∉ β` both sides vanish.
-/

open CategoryTheory CategoryTheory.Limits

namespace Categorification.TwoRep

noncomputable section

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄

variable {A : Type w₁} {Dd : Type w₂} {A' : Type w₃} {Dd' : Type w₄}
  (s : A → Dd) (s' : A' → Dd') (r : A' → A) (r' : Dd' → Dd)
  (hc : ∀ a', s (r a') = r' (s' a'))
  {C : A → Type u₁} [∀ a, Category.{v₁} (C a)]
  {D : Dd → Type u₂} [∀ d, Category.{v₂} (D d)]
  {C' : A' → Type u₃} [∀ a, Category.{v₃} (C' a)]
  {D' : Dd' → Type u₄} [∀ d, Category.{v₄} (D' d)]
  [∀ d, Finite {a // s a = d}] [∀ d, Preadditive (D d)] [∀ d, HasFiniteBiproducts (D d)]
  [∀ d, Finite {a // s' a = d}] [∀ d, Preadditive (D' d)] [∀ d, HasFiniteBiproducts (D' d)]
  (L : ∀ (a : A) (d : Dd), s a = d → C a ⥤ D d)
  (L' : ∀ (a : A') (d : Dd'), s' a = d → C' a ⥤ D' d)
  (P : ∀ (a' : A') (a : A), r a' = a → C a ⥤ C' a')
  (P' : ∀ (d' : Dd') (d : Dd), r' d' = d → D d ⥤ D' d')
  [∀ d' d h, (P' d' d h).Additive]

/-- **The crossing is invertible** when the blockwise crossings are invertible, the map of
fibres is injective, and the blocks outside its image are killed by `P'`; the inverse is the
reverse crossing. -/
def blockResCrossIsoOfZero
    (hinj : ∀ d', Function.Injective (fibreMap s s' r r' hc (d' := d')))
    (hzero : ∀ (d' : Dd') (q : {a // s a = r' d'}),
      (∀ p : {a' // s' a' = d'}, fibreMap s s' r r' hc p ≠ q) →
        ∀ X : C q.1, IsZero ((P' d' (r' d') rfl).obj ((L q.1 (r' d') q.2).obj X)))
    (e : ∀ (a' : A') (d' : Dd') (h : s' a' = d'),
      P a' (r a') rfl ⋙ L' a' d' h ≅
        L (r a') (r' d') ((hc a').trans (congrArg r' h)) ⋙ P' d' (r' d') rfl) :
    blockRes r P ⋙ blockSum s' L' ≅ blockSum s L ⋙ blockRes r' P' where
  hom := blockResCross s s' r r' hc L L' P P' fun a' d' h => (e a' d' h).hom
  inv := blockResCrossRev s s' r r' hc L L' P P' fun a' d' h => (e a' d' h).inv
  hom_inv_id := NatTrans.ext <| funext fun N => funext fun d' => by
    change blockResCrossApp s s' r r' hc L L' P P' (fun a' d' h => (e a' d' h).hom) N d' ≫
      blockResCrossRevApp s s' r r' hc L L' P P' (fun a' d' h => (e a' d' h).inv) N d' = 𝟙 _
    rw [blockResCross_blockResCrossRev_app s s' r r' hc L L' P P' _ _
      hinj (fun _ _ _ => 𝟙 _) (fun a' d' h => (e a' d' h).hom_inv_id)]
    exact biproduct.hom_ext _ _ fun p => by simp
  inv_hom_id := NatTrans.ext <| funext fun N => funext fun d' => by
    change blockResCrossRevApp s s' r r' hc L L' P P' (fun a' d' h => (e a' d' h).inv) N d' ≫
      blockResCrossApp s s' r r' hc L L' P P' (fun a' d' h => (e a' d' h).hom) N d' = 𝟙 _
    refine map_biproduct_hom_ext (P' d' (r' d') rfl) _ fun q => ?_
    by_cases hq : ∃ p : {a' // s' a' = d'}, fibreMap s s' r r' hc p = q
    · obtain ⟨p, rfl⟩ := hq
      rw [map_ι_blockResCrossRevApp_assoc s s' r r' hc L L' P P' _ hinj,
        blockι_blockResCrossApp, ← NatTrans.comp_app_assoc, (e p.1 d' p.2).inv_hom_id,
        NatTrans.id_app, Category.id_comp, Category.comp_id]
    · exact (hzero d' q (fun p hp => hq ⟨p, hp⟩) (N q.1)).eq_of_src _ _

end

end Categorification.TwoRep
