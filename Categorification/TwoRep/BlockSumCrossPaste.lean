/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.BlockSumComp
import Categorification.TwoRep.BlockSumTriple

/-!
# Pasting blockwise squares of block sums, and blockwise crossings

Two blockwise comparisons of composites of block sums (`blockSumCompCongrIso`), one from the
blocks along `s₁ : A → B` to those along `t₁ : A' → B'`, and one from the blocks along
`s₂ : B → Dd` to those along `t₂ : B' → Dd'`, paste to a comparison
`(blockSum s₁ L₁ ⋙ blockSum s₂ L₂) ⋙ blockSum qd Kd ⟶ blockSum qa Ka ⋙ (blockSum t₁ L₁' ⋙
blockSum t₂ L₂')`. On the generators `gen₃` it is the pasting of the blockwise isomorphisms
(`gen₃_paste`). Hence two such pastings, along two paths `A → B → Dd` and `A → Cc → Dd`,
intertwine the blockwise crossings `blockCross` of the source and of the target if they do so
on each block (`blockCross_paste`).

In the proof of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, Proposition 7.22, this reduces the compatibility of the coevaluation functor
`𝕂` with the crossings on weight spaces to its compatibility on blocks (Proposition 7.21).
-/

open CategoryTheory CategoryTheory.Limits

namespace Categorification.TwoRep

noncomputable section

section Paste

variable {A B Dd A' B' Dd' : Type*} (s₁ : A → B) (s₂ : B → Dd) (qa : A → A') (qb : B → B')
  (qd : Dd → Dd') (t₁ : A' → B') (t₂ : B' → Dd')
  [∀ b, Finite {a // s₁ a = b}] [∀ d, Finite {b // s₂ b = d}] [∀ a', Finite {a // qa a = a'}]
  [∀ b', Finite {b // qb b = b'}] [∀ d', Finite {d // qd d = d'}]
  [∀ b', Finite {a' // t₁ a' = b'}] [∀ d', Finite {b' // t₂ b' = d'}]
  [∀ b', Finite {a // qb (s₁ a) = b'}] [∀ b', Finite {a // t₁ (qa a) = b'}]
  [∀ d', Finite {b // qd (s₂ b) = d'}] [∀ d', Finite {b // t₂ (qb b) = d'}]
  (hfg₁ : ∀ a, qb (s₁ a) = t₁ (qa a)) (hfg₂ : ∀ b, qd (s₂ b) = t₂ (qb b))
  {C : A → Type*} [∀ a, Category (C a)]
  {M₁ : B → Type*} [∀ b, Category (M₁ b)] [∀ b, Preadditive (M₁ b)]
  [∀ b, HasFiniteBiproducts (M₁ b)]
  {D : Dd → Type*} [∀ d, Category (D d)] [∀ d, Preadditive (D d)]
  [∀ d, HasFiniteBiproducts (D d)]
  {C' : A' → Type*} [∀ a, Category (C' a)] [∀ a, Preadditive (C' a)]
  [∀ a, HasFiniteBiproducts (C' a)]
  {M₁' : B' → Type*} [∀ b, Category (M₁' b)] [∀ b, Preadditive (M₁' b)]
  [∀ b, HasFiniteBiproducts (M₁' b)]
  {D' : Dd' → Type*} [∀ d, Category (D' d)] [∀ d, Preadditive (D' d)]
  [∀ d, HasFiniteBiproducts (D' d)]
  (L₁ : ∀ (a : A) (b : B), s₁ a = b → C a ⥤ M₁ b)
  (L₂ : ∀ (b : B) (d : Dd), s₂ b = d → M₁ b ⥤ D d) [∀ b d h, (L₂ b d h).Additive]
  (Ka : ∀ (a : A) (a' : A'), qa a = a' → C a ⥤ C' a')
  (Kb : ∀ (b : B) (b' : B'), qb b = b' → M₁ b ⥤ M₁' b') [∀ b b' h, (Kb b b' h).Additive]
  (Kd : ∀ (d : Dd) (d' : Dd'), qd d = d' → D d ⥤ D' d') [∀ d d' h, (Kd d d' h).Additive]
  (L₁' : ∀ (a : A') (b : B'), t₁ a = b → C' a ⥤ M₁' b) [∀ a b h, (L₁' a b h).Additive]
  (L₂' : ∀ (b : B') (d : Dd'), t₂ b = d → M₁' b ⥤ D' d) [∀ b d h, (L₂' b d h).Additive]
  (e₁ : ∀ (a : A) (b' : B') (h : qb (s₁ a) = b'),
    compBlock s₁ qb L₁ Kb a b' h ≅ compBlock qa t₁ Ka L₁' a b' ((hfg₁ a).symm.trans h))
  (e₂ : ∀ (b : B) (d' : Dd') (h : qd (s₂ b) = d'),
    compBlock s₂ qd L₂ Kd b d' h ≅ compBlock qb t₂ Kb L₂' b d' ((hfg₂ b).symm.trans h))

/-- The blockwise isomorphism `e₂` at an intermediate block `d` given by an equality. -/
def compBlockIsoOfEq (b : B) (d : Dd) (d' : Dd') (h₂ : s₂ b = d) (h₅ : qd d = d') :
    L₂ b d h₂ ⋙ Kd d d' h₅ ≅
      Kb b (qb b) rfl ⋙ L₂' (qb b) d' ((hfg₂ b).symm.trans ((congrArg qd h₂).trans h₅)) := by
  subst h₂
  exact e₂ b d' h₅

omit [∀ b d h, (L₂ b d h).Additive] in
/-- **The pasting of two blockwise comparisons of composites of block sums on generators**:
it is the pasting of the blockwise isomorphisms. -/
theorem gen₃_paste (M : ∀ a, C a) (a : A) {d : Dd} {d' : Dd'} (h₂ : s₂ (s₁ a) = d)
    (h₅ : qd d = d') :
    gen₃ s₁ s₂ qd L₁ L₂ Kd M a rfl h₂ h₅ ≫
        ((blockSumCompCongrIso s₂ qd qb t₂ hfg₂ L₂ Kd Kb L₂' e₂).hom.app
            ((blockSum s₁ L₁).obj M) d' ≫
          (blockSum t₂ L₂').map ((blockSumCompCongrIso s₁ qb qa t₁ hfg₁ L₁ Kb Ka L₁' e₁).hom.app M)
            d') =
      (compBlockIsoOfEq s₂ qb qd t₂ hfg₂ L₂ Kb Kd L₂' e₂ (s₁ a) d d' h₂ h₅).hom.app
          ((L₁ a (s₁ a) rfl).obj (M a)) ≫
        (L₂' (qb (s₁ a)) d' _).map ((e₁ a (qb (s₁ a)) rfl).hom.app (M a)) ≫
        gen₃ qa t₁ t₂ Ka L₁' L₂' M a rfl (hfg₁ a).symm
          ((hfg₂ (s₁ a)).symm.trans ((congrArg qd h₂).trans h₅)) := by
  subst h₂ h₅
  rw [gen₃_eq, Category.assoc, gen₂_blockSumCompCongrIso_hom_assoc]
  have hn := (e₂ (s₁ a) (qd (s₂ (s₁ a))) rfl).hom.naturality
    (blockι s₁ L₁ M (⟨a, rfl⟩ : {a' // s₁ a' = s₁ a}))
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn]
  change _ ≫ _ ≫ ((L₂' _ _ _).map (blockι qb Kb ((blockSum s₁ L₁).obj M) ⟨s₁ a, rfl⟩) ≫
      blockι t₂ L₂' ((blockSum s₁ L₁ ⋙ blockSum qb Kb).obj M) ⟨qb (s₁ a), _⟩) ≫
      (blockSum t₂ L₂').map _ _ = _
  rw [Category.assoc, blockι_map, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  have hg := gen₂_blockSumCompCongrIso_hom s₁ qb qa t₁ hfg₁ L₁ Kb Ka L₁' e₁ M a
    (rfl : qb (s₁ a) = qb (s₁ a))
  rw [gen₂, Category.assoc] at hg
  simp only [Category.assoc]
  erw [hg]
  rw [Functor.map_comp, Category.assoc]
  rfl

section Cross

variable {Cc Cc' : Type*} (s₃ : A → Cc) (s₄ : Cc → Dd) (qc : Cc → Cc') (t₃ : A' → Cc')
  (t₄ : Cc' → Dd')
  [∀ c, Finite {a // s₃ a = c}] [∀ d, Finite {c // s₄ c = d}] [∀ c', Finite {c // qc c = c'}]
  [∀ c', Finite {a' // t₃ a' = c'}] [∀ d', Finite {c' // t₄ c' = d'}]
  [∀ c', Finite {a // qc (s₃ a) = c'}] [∀ c', Finite {a // t₃ (qa a) = c'}]
  [∀ d', Finite {c // qd (s₄ c) = d'}] [∀ d', Finite {c // t₄ (qc c) = d'}]
  (hfg₃ : ∀ a, qc (s₃ a) = t₃ (qa a)) (hfg₄ : ∀ c, qd (s₄ c) = t₄ (qc c))
  {N₁ : Cc → Type*} [∀ c, Category (N₁ c)] [∀ c, Preadditive (N₁ c)]
  [∀ c, HasFiniteBiproducts (N₁ c)]
  {N₁' : Cc' → Type*} [∀ c, Category (N₁' c)] [∀ c, Preadditive (N₁' c)]
  [∀ c, HasFiniteBiproducts (N₁' c)]
  (L₃ : ∀ (a : A) (c : Cc), s₃ a = c → C a ⥤ N₁ c)
  (L₄ : ∀ (c : Cc) (d : Dd), s₄ c = d → N₁ c ⥤ D d) [∀ c d h, (L₄ c d h).Additive]
  (Kc : ∀ (c : Cc) (c' : Cc'), qc c = c' → N₁ c ⥤ N₁' c') [∀ c c' h, (Kc c c' h).Additive]
  (L₃' : ∀ (a : A') (c : Cc'), t₃ a = c → C' a ⥤ N₁' c) [∀ a c h, (L₃' a c h).Additive]
  (L₄' : ∀ (c : Cc') (d : Dd'), t₄ c = d → N₁' c ⥤ D' d) [∀ c d h, (L₄' c d h).Additive]
  (e₃ : ∀ (a : A) (c' : Cc') (h : qc (s₃ a) = c'),
    compBlock s₃ qc L₃ Kc a c' h ≅ compBlock qa t₃ Ka L₃' a c' ((hfg₃ a).symm.trans h))
  (e₄ : ∀ (c : Cc) (d' : Dd') (h : qd (s₄ c) = d'),
    compBlock s₄ qd L₄ Kd c d' h ≅ compBlock qc t₄ Kc L₄' c d' ((hfg₄ c).symm.trans h))
  (hc : ∀ a, s₂ (s₁ a) = s₄ (s₃ a))
  (τ : ∀ (a : A) (b : B) (c : Cc) (d : Dd) (h₁ : s₁ a = b) (h₂ : s₂ b = d) (h₃ : s₃ a = c)
    (h₄ : s₄ c = d), L₁ a b h₁ ⋙ L₂ b d h₂ ⟶ L₃ a c h₃ ⋙ L₄ c d h₄)
  (hc' : ∀ a, t₂ (t₁ a) = t₄ (t₃ a))
  (τ' : ∀ (a : A') (b : B') (c : Cc') (d : Dd') (h₁ : t₁ a = b) (h₂ : t₂ b = d) (h₃ : t₃ a = c)
    (h₄ : t₄ c = d), L₁' a b h₁ ⋙ L₂' b d h₂ ⟶ L₃' a c h₃ ⋙ L₄' c d h₄)

omit [∀ c d h, (L₄ c d h).Additive] in
/-- **Blockwise crossings intertwined blockwise by two pastings are intertwined by the
pastings of the block sums.** For two paths `A → B → Dd` and `A → Cc → Dd`, blockwise
comparisons `e₁`, `e₂` and `e₃`, `e₄` of the four squares to block sums along `t₁, t₂, t₃, t₄`,
and blockwise crossings `τ`, `τ'` of the source and of the target, the pastings of the four
`blockSumCompCongrIso` intertwine `blockCross … τ` and `blockCross … τ'` if the pastings of the
blockwise isomorphisms intertwine `τ` and `τ'` on each block (`H`). -/
theorem blockCross_paste
    (H : ∀ (a : A) (d : Dd) (d' : Dd') (h₂ : s₂ (s₁ a) = d) (h₄ : s₄ (s₃ a) = d)
      (h₅ : qd d = d') (X : C a),
      (Kd d d' h₅).map ((τ a (s₁ a) (s₃ a) d rfl h₂ rfl h₄).app X) ≫
          (compBlockIsoOfEq s₄ qc qd t₄ hfg₄ L₄ Kc Kd L₄' e₄ (s₃ a) d d' h₄ h₅).hom.app
            ((L₃ a (s₃ a) rfl).obj X) ≫
          (L₄' (qc (s₃ a)) d' _).map ((e₃ a (qc (s₃ a)) rfl).hom.app X) =
        (compBlockIsoOfEq s₂ qb qd t₂ hfg₂ L₂ Kb Kd L₂' e₂ (s₁ a) d d' h₂ h₅).hom.app
            ((L₁ a (s₁ a) rfl).obj X) ≫
          (L₂' (qb (s₁ a)) d' _).map ((e₁ a (qb (s₁ a)) rfl).hom.app X) ≫
          (τ' (qa a) (qb (s₁ a)) (qc (s₃ a)) d' (hfg₁ a).symm
            ((hfg₂ (s₁ a)).symm.trans ((congrArg qd h₂).trans h₅)) (hfg₃ a).symm
            ((hfg₄ (s₃ a)).symm.trans ((congrArg qd h₄).trans h₅))).app
            ((Ka a (qa a) rfl).obj X))
    (M : ∀ a, C a) :
    (blockSum qd Kd).map ((blockCross s₁ s₂ L₁ L₂ s₃ s₄ L₃ L₄ hc τ).app M) ≫
        (blockSumCompCongrIso s₄ qd qc t₄ hfg₄ L₄ Kd Kc L₄' e₄).hom.app
          ((blockSum s₃ L₃).obj M) ≫
        (blockSum t₄ L₄').map ((blockSumCompCongrIso s₃ qc qa t₃ hfg₃ L₃ Kc Ka L₃' e₃).hom.app M) =
      (blockSumCompCongrIso s₂ qd qb t₂ hfg₂ L₂ Kd Kb L₂' e₂).hom.app
          ((blockSum s₁ L₁).obj M) ≫
        (blockSum t₂ L₂').map ((blockSumCompCongrIso s₁ qb qa t₁ hfg₁ L₁ Kb Ka L₁' e₁).hom.app M) ≫
        (blockCross t₁ t₂ L₁' L₂' t₃ t₄ L₃' L₄' hc' τ').app ((blockSum qa Ka).obj M) := by
  refine gen₃_ext s₁ s₂ qd L₁ L₂ Kd fun a b d d' h₁ h₂ h₅ => ?_
  subst h₁
  have h₄ : s₄ (s₃ a) = d := (hc a).symm.trans h₂
  change gen₃ s₁ s₂ qd L₁ L₂ Kd M a rfl h₂ h₅ ≫
      ((blockSum qd Kd).map ((blockCross s₁ s₂ L₁ L₂ s₃ s₄ L₃ L₄ hc τ).app M) d' ≫
        (blockSumCompCongrIso s₄ qd qc t₄ hfg₄ L₄ Kd Kc L₄' e₄).hom.app
          ((blockSum s₃ L₃).obj M) d' ≫
        (blockSum t₄ L₄').map
          ((blockSumCompCongrIso s₃ qc qa t₃ hfg₃ L₃ Kc Ka L₃' e₃).hom.app M) d') =
    gen₃ s₁ s₂ qd L₁ L₂ Kd M a rfl h₂ h₅ ≫
      ((blockSumCompCongrIso s₂ qd qb t₂ hfg₂ L₂ Kd Kb L₂' e₂).hom.app
          ((blockSum s₁ L₁).obj M) d' ≫
        (blockSum t₂ L₂').map
          ((blockSumCompCongrIso s₁ qb qa t₁ hfg₁ L₁ Kb Ka L₁' e₁).hom.app M) d' ≫
        (blockCross t₁ t₂ L₁' L₂' t₃ t₄ L₃' L₄' hc' τ').app ((blockSum qa Ka).obj M) d')
  have hR := gen₃_whiskerRight s₁ s₂ qd L₁ L₂ Kd
    (blockCross s₁ s₂ L₁ L₂ s₃ s₄ L₃ L₄ hc τ) M a rfl h₂ rfl h₄ h₅
    (τ a (s₁ a) (s₃ a) d rfl h₂ rfl h₄)
    (gen₂_blockCross s₁ s₂ L₁ L₂ s₃ s₄ L₃ L₄ hc τ M a rfl h₂ rfl h₄)
  have hP₃₄ := gen₃_paste s₃ s₄ qa qc qd t₃ t₄ hfg₃ hfg₄ L₃ L₄ Ka Kc Kd L₃' L₄' e₃ e₄ M a h₄ h₅
  have hP₁₂ := gen₃_paste s₁ s₂ qa qb qd t₁ t₂ hfg₁ hfg₂ L₁ L₂ Ka Kb Kd L₁' L₂' e₁ e₂ M a h₂ h₅
  have hL := gen₃_whiskerLeft qa t₁ t₂ Ka L₁' L₂'
    (blockCross t₁ t₂ L₁' L₂' t₃ t₄ L₃' L₄' hc' τ') M a rfl (hfg₁ a).symm
    ((hfg₂ (s₁ a)).symm.trans ((congrArg qd h₂).trans h₅)) (hfg₃ a).symm
    ((hfg₄ (s₃ a)).symm.trans ((congrArg qd h₄).trans h₅))
    (τ' (qa a) (qb (s₁ a)) (qc (s₃ a)) d' (hfg₁ a).symm
      ((hfg₂ (s₁ a)).symm.trans ((congrArg qd h₂).trans h₅)) (hfg₃ a).symm
      ((hfg₄ (s₃ a)).symm.trans ((congrArg qd h₄).trans h₅)))
    (gen₂_blockCross t₁ t₂ L₁' L₂' t₃ t₄ L₃' L₄' hc' τ' _ _ _ _ _ _)
  rw [← Category.assoc, hR, Category.assoc, hP₃₄, reassoc_of% (H a d d' h₂ h₄ h₅ (M a))]
  conv_rhs => rw [← Category.assoc ((blockSumCompCongrIso s₂ qd qb t₂ hfg₂ L₂ Kd Kb L₂'
    e₂).hom.app ((blockSum s₁ L₁).obj M) d'), ← Category.assoc, hP₁₂]
  simp only [Category.assoc]
  rw [hL]

end Cross

end Paste

end

end Categorification.TwoRep
