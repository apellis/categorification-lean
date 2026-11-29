/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.BlockSum
import Categorification.TwoRep.BlockSumComp
import Categorification.TwoRep.BlockSumCrossing

/-!
# The counit of a block-sum adjunction under a strong transformation

Let `blockSum s L ⊣ blockRes s R` and `blockSum s' L' ⊣ blockRes s' R'` be block-sum
adjunctions (`blockAdjunction`) assembled from blockwise adjunctions `L ⊣ R`, `L' ⊣ R'`, and
let `blockSum r K`, `blockSum r' Km` be block sums along maps of index sets with
`r' ∘ s = s' ∘ r`. Blockwise isomorphisms `Km ∘ L ≅ L' ∘ K` assemble to
`blockSum s L ⋙ blockSum r' Km ≅ blockSum r K ⋙ blockSum s' L'` (`blockSumCompCongrIso`), and
blockwise transformations `R ⋙ K ⟶ Km ⋙ R'` to the crossing
`blockRes s R ⋙ blockSum r K ⟶ blockSum r' Km ⋙ blockRes s' R'` (`blockResCross`). If the
blockwise data are compatible with the blockwise counits, the assembled data are compatible with
the counits of the block-sum adjunctions (`blockSum_counit_paste`).

In the proof of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, Proposition 7.22, this is the compatibility of the coevaluation functor with
the counit of `𝔉_i ⊣ 𝔈_i` on weight spaces, from that on blocks (Proposition 7.21).
-/

open CategoryTheory CategoryTheory.Limits

namespace Categorification.TwoRep

noncomputable section

variable {A B A' B' : Type*} (s : A → B) (s' : A' → B') (r : A → A') (r' : B → B')
  (hc : ∀ a, r' (s a) = s' (r a))
  [∀ b, Finite {a // s a = b}] [∀ b, Finite {a // s' a = b}] [∀ a, Finite {x // r x = a}]
  [∀ b, Finite {x // r' x = b}] [∀ b, Finite {a // r' (s a) = b}]
  [∀ b, Finite {a // s' (r a) = b}]
  {C : A → Type*} [∀ a, Category (C a)]
  {Cm : B → Type*} [∀ b, Category (Cm b)] [∀ b, Preadditive (Cm b)]
  [∀ b, HasFiniteBiproducts (Cm b)]
  {C' : A' → Type*} [∀ a, Category (C' a)] [∀ a, Preadditive (C' a)]
  [∀ a, HasFiniteBiproducts (C' a)]
  {D' : B' → Type*} [∀ b, Category (D' b)] [∀ b, Preadditive (D' b)]
  [∀ b, HasFiniteBiproducts (D' b)]
  {L : ∀ (a : A) (b : B), s a = b → C a ⥤ Cm b} {R : ∀ (a : A) (b : B), s a = b → Cm b ⥤ C a}
  (adj : ∀ (a : A) (b : B) (h : s a = b), L a b h ⊣ R a b h)
  {L' : ∀ (a : A') (b : B'), s' a = b → C' a ⥤ D' b}
  {R' : ∀ (a : A') (b : B'), s' a = b → D' b ⥤ C' a}
  (adj' : ∀ (a : A') (b : B') (h : s' a = b), L' a b h ⊣ R' a b h)
  (K : ∀ (a : A) (a' : A'), r a = a' → C a ⥤ C' a')
  (Km : ∀ (b : B) (b' : B'), r' b = b' → Cm b ⥤ D' b')
  [∀ b b' h, (Km b b' h).Additive] [∀ a b h, (L' a b h).Additive]
  (eF : ∀ (a : A) (b' : B') (h : r' (s a) = b'),
    compBlock s r' L Km a b' h ≅ compBlock r s' K L' a b' ((hc a).symm.trans h))
  (α : ∀ (a : A) (a' : A') (h : r a = a'),
    R a (s a) rfl ⋙ K a a' h ⟶ Km (s a) (s' a') ((hc a).trans (congrArg s' h)) ⋙
      R' a' (s' a') rfl)

/-- **Compatibility with the counits of block-sum adjunctions**: if on each block `a` the
isomorphism `eF` followed by `α` and the counit of `L' ⊣ R'` is `Km` of the counit of `L ⊣ R`,
then the same holds for the assembled isomorphism `blockSumCompCongrIso`, the crossing
`blockResCross` and the counits of `blockAdjunction`. -/
theorem blockSum_counit_paste
    (hε : ∀ (a : A) (X : Cm (s a)),
      (Km (s a) (s' (r a)) (hc a)).map ((adj a (s a) rfl).counit.app X) =
        (eF a (s' (r a)) (hc a)).hom.app ((R a (s a) rfl).obj X) ≫
          (L' (r a) (s' (r a)) rfl).map ((α a (r a) rfl).app X) ≫
            (adj' (r a) (s' (r a)) rfl).counit.app ((Km (s a) (s' (r a)) (hc a)).obj X))
    (N : ∀ b, Cm b) :
    (blockSum r' Km).map ((blockAdjunction s adj).counit.app N) =
      (blockSumCompCongrIso s r' r s' hc L Km K L' eF).hom.app ((blockRes s R).obj N) ≫
        (blockSum s' L').map ((blockResCross r' r s s' hc Km K R R' α).app N) ≫
          (blockAdjunction s' adj').counit.app ((blockSum r' Km).obj N) := by
  refine gen₂_ext s r' L Km fun a b d h₁ h₂ => ?_
  subst h₁
  obtain rfl : s' (r a) = d := (hc a).symm.trans h₂
  change gen₂ s r' L Km ((blockRes s R).obj N) a rfl h₂ ≫
      (blockSum r' Km).map ((blockAdjunction s adj).counit.app N) (s' (r a)) =
    gen₂ s r' L Km ((blockRes s R).obj N) a rfl h₂ ≫
      (blockSumCompCongrIso s r' r s' hc L Km K L' eF).hom.app ((blockRes s R).obj N)
        (s' (r a)) ≫
      (blockSum s' L').map ((blockResCross r' r s s' hc Km K R R' α).app N) (s' (r a)) ≫
        (blockAdjunction s' adj').counit.app ((blockSum r' Km).obj N) (s' (r a))
  rw [gen₂_blockSumCompCongrIso_hom_assoc]
  have hL : gen₂ s r' L Km ((blockRes s R).obj N) a rfl h₂ ≫
      (blockSum r' Km).map ((blockAdjunction s adj).counit.app N) (s' (r a)) =
      (Km (s a) (s' (r a)) h₂).map ((adj a (s a) rfl).counit.app (N (s a))) ≫
        blockι r' Km N ⟨s a, h₂⟩ := by
    rw [gen₂, Category.assoc, blockι_map, ← Functor.map_comp_assoc]
    congr 2
    exact biproduct.ι_desc _ _
  rw [hL, hε a (N (s a))]
  simp only [Category.assoc]
  congr 1
  rw [gen₂, Category.assoc, reassoc_of% blockι_map, ← Functor.map_comp_assoc]
  erw [blockι_blockResCrossApp]
  erw [biproduct.ι_desc]
  rw [Functor.map_comp, Category.assoc]
  erw [blockCounit_rfl]
  congr 1
  exact ((adj' (r a) (s' (r a)) rfl).counit.naturality
    (blockι r' Km N (fibreMap r' r s s' hc ⟨a, rfl⟩))).symm

end

end Categorification.TwoRep
