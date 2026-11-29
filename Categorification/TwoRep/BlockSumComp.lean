/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.BlockSumCross

/-!
# Composites of two block sums as one block sum

For index maps `s₁ : A → B`, `s₂ : B → Dd` and additive outer blocks, the composite
`blockSum s₁ L₁ ⋙ blockSum s₂ L₂` is the block sum along `s₂ ∘ s₁` of the composites
`L₁ a (s₁ a) ⋙ L₂ (s₁ a) d` (`blockSumCompIso`), the generator `gen₂` of the composite
corresponding to the inclusion of the block (`gen₂_blockSumCompIso_hom`). Together with a
reindexing along a pointwise equality of index maps (`blockSumCongrIso`) this compares two
composites of block sums with the same composite index map.

In the proof of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, Proposition 7.22, this assembles the commutation `𝕂 𝔉_i ≅ 𝔉⁺_i 𝕂` of the
coevaluation functor with induction on weight spaces from its blocks (Proposition 7.21).
-/

open CategoryTheory CategoryTheory.Limits

namespace Categorification.TwoRep

noncomputable section

section Comp

variable {A B Dd : Type*} (s₁ : A → B) (s₂ : B → Dd) [∀ b, Finite {a // s₁ a = b}]
  [∀ d, Finite {b // s₂ b = d}] [∀ d, Finite {a // s₂ (s₁ a) = d}]
  {C : A → Type*} [∀ a, Category (C a)]
  {Mid : B → Type*} [∀ b, Category (Mid b)] [∀ b, Preadditive (Mid b)]
  [∀ b, HasFiniteBiproducts (Mid b)]
  {D : Dd → Type*} [∀ d, Category (D d)] [∀ d, Preadditive (D d)]
  [∀ d, HasFiniteBiproducts (D d)]
  (L₁ : ∀ (a : A) (b : B), s₁ a = b → C a ⥤ Mid b)
  (L₂ : ∀ (b : B) (d : Dd), s₂ b = d → Mid b ⥤ D d) [∀ b d h, (L₂ b d h).Additive]

/-- The blocks of the composite: `L₁ a (s₁ a) ⋙ L₂ (s₁ a) d`. -/
abbrev compBlock (a : A) (d : Dd) (h : s₂ (s₁ a) = d) : C a ⥤ D d :=
  L₁ a (s₁ a) rfl ⋙ L₂ (s₁ a) d h

/-- The inclusion of the block `a` into the block sum along `s₂ ∘ s₁`, for an intermediate
block `b` given by an equality. -/
def compInc (M : ∀ a, C a) (a : A) {b : B} {d : Dd} (h₁ : s₁ a = b) (h₂ : s₂ b = d) :
    (L₂ b d h₂).obj ((L₁ a b h₁).obj (M a)) ⟶
      (blockSum (fun a => s₂ (s₁ a)) (compBlock s₁ s₂ L₁ L₂)).obj M d := by
  subst h₁
  exact blockι (fun a => s₂ (s₁ a)) (compBlock s₁ s₂ L₁ L₂) M ⟨a, h₂⟩

/-- The component of `blockSumCompIso` at `M` and `d`. -/
def blockSumCompHomApp (M : ∀ a, C a) (d : Dd) :
    (blockSum s₁ L₁ ⋙ blockSum s₂ L₂).obj M d ⟶
      (blockSum (fun a => s₂ (s₁ a)) (compBlock s₁ s₂ L₁ L₂)).obj M d :=
  biproduct.desc fun p : {b // s₂ b = d} =>
    letI := Fintype.ofFinite {a // s₁ a = p.1}
    ∑ q : {a // s₁ a = p.1}, (L₂ p.1 d p.2).map (biproduct.π _ q) ≫
      compInc s₁ s₂ L₁ L₂ M q.1 q.2 p.2

theorem gen₂_blockSumCompHomApp (M : ∀ a, C a) (a : A) {b : B} {d : Dd} (h₁ : s₁ a = b)
    (h₂ : s₂ b = d) :
    gen₂ s₁ s₂ L₁ L₂ M a h₁ h₂ ≫ blockSumCompHomApp s₁ s₂ L₁ L₂ M d =
      compInc s₁ s₂ L₁ L₂ M a h₁ h₂ := by
  let := Fintype.ofFinite {a // s₁ a = b}
  rw [gen₂, Category.assoc, blockSumCompHomApp, biproduct.ι_desc, Preadditive.comp_sum]
  rw [Finset.sum_eq_single (⟨a, h₁⟩ : {a' // s₁ a' = b})]
  · rw [← Category.assoc, ← Functor.map_comp, biproduct.ι_π_self,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · intro q _ hq
    rw [← Category.assoc, ← Functor.map_comp, biproduct.ι_π_ne _ (Ne.symm hq),
      Functor.map_zero, Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [∀ b d h, (L₂ b d h).Additive] in
theorem compInc_gen₂ (M : ∀ a, C a) (a : A) {b : B} {d : Dd} (h₁ : s₁ a = b)
    (h₂ : s₂ b = d) :
    compInc s₁ s₂ L₁ L₂ M a h₁ h₂ ≫
        biproduct.desc (fun r : {a' // s₂ (s₁ a') = d} => gen₂ s₁ s₂ L₁ L₂ M r.1 rfl r.2) =
      gen₂ s₁ s₂ L₁ L₂ M a h₁ h₂ := by
  subst h₁
  exact biproduct.ι_desc _ _

/-- **A composite of two block sums is a block sum** along the composite index map. -/
def blockSumCompIso :
    blockSum s₁ L₁ ⋙ blockSum s₂ L₂ ≅
      blockSum (fun a => s₂ (s₁ a)) (compBlock s₁ s₂ L₁ L₂) :=
  NatIso.ofComponents (fun M =>
    { hom := fun d => blockSumCompHomApp s₁ s₂ L₁ L₂ M d
      inv := fun d => biproduct.desc fun r : {a // s₂ (s₁ a) = d} =>
        gen₂ s₁ s₂ L₁ L₂ M r.1 rfl r.2
      hom_inv_id := gen₂_ext s₁ s₂ L₁ L₂ fun a b d h₁ h₂ => by
        change gen₂ s₁ s₂ L₁ L₂ M a h₁ h₂ ≫ blockSumCompHomApp s₁ s₂ L₁ L₂ M d ≫ _ =
          gen₂ s₁ s₂ L₁ L₂ M a h₁ h₂ ≫ 𝟙 _
        rw [reassoc_of% gen₂_blockSumCompHomApp, compInc_gen₂, Category.comp_id]
      inv_hom_id := funext fun d => biproduct.hom_ext' _ _ fun r => by
        change biproduct.ι _ r ≫ biproduct.desc _ ≫ blockSumCompHomApp s₁ s₂ L₁ L₂ M d =
          biproduct.ι _ r ≫ 𝟙 _
        rw [biproduct.ι_desc_assoc, gen₂_blockSumCompHomApp, Category.comp_id]
        rfl })
    fun {M M'} f => gen₂_ext s₁ s₂ L₁ L₂ fun a b d h₁ h₂ => by
      change gen₂ s₁ s₂ L₁ L₂ M a h₁ h₂ ≫ (blockSum s₂ L₂).map ((blockSum s₁ L₁).map f) d ≫
          blockSumCompHomApp s₁ s₂ L₁ L₂ M' d =
        gen₂ s₁ s₂ L₁ L₂ M a h₁ h₂ ≫ blockSumCompHomApp s₁ s₂ L₁ L₂ M d ≫
          (blockSum (fun a => s₂ (s₁ a)) (compBlock s₁ s₂ L₁ L₂)).map f d
      rw [reassoc_of% gen₂_blockSumCompHomApp]
      subst h₁
      have hg := gen₂_blockSumCompHomApp s₁ s₂ L₁ L₂ M' a rfl h₂
      rw [gen₂, Category.assoc] at hg
      rw [gen₂, Category.assoc, reassoc_of% blockι_map, ← Functor.map_comp_assoc, blockι_map,
        Functor.map_comp, Category.assoc, hg]
      exact (blockι_map (fun a => s₂ (s₁ a)) (compBlock s₁ s₂ L₁ L₂) f
        (⟨a, h₂⟩ : {a' // s₂ (s₁ a') = d})).symm

theorem gen₂_blockSumCompIso_hom (M : ∀ a, C a) (a : A) {d : Dd} (h₂ : s₂ (s₁ a) = d) :
    gen₂ s₁ s₂ L₁ L₂ M a rfl h₂ ≫ (blockSumCompIso s₁ s₂ L₁ L₂).hom.app M d =
      blockι (fun a => s₂ (s₁ a)) (compBlock s₁ s₂ L₁ L₂) M ⟨a, h₂⟩ :=
  gen₂_blockSumCompHomApp s₁ s₂ L₁ L₂ M a rfl h₂

end Comp

section Congr

variable {A Dd : Type*} {f g : A → Dd} (hfg : ∀ a, f a = g a) [∀ d, Finite {a // f a = d}]
  [∀ d, Finite {a // g a = d}]
  {C : A → Type*} [∀ a, Category (C a)]
  {D : Dd → Type*} [∀ d, Category (D d)] [∀ d, Preadditive (D d)]
  [∀ d, HasFiniteBiproducts (D d)]
  (K : ∀ (a : A) (d : Dd), f a = d → C a ⥤ D d) (K' : ∀ (a : A) (d : Dd), g a = d → C a ⥤ D d)
  (e : ∀ (a : A) (d : Dd) (h : f a = d), K a d h ≅ K' a d ((hfg a).symm.trans h))

/-- **Block sums along pointwise equal index maps**, with blockwise isomorphisms. -/
def blockSumCongrIso : blockSum f K ≅ blockSum g K' :=
  NatIso.ofComponents (fun M =>
    { hom := fun d => biproduct.desc fun p : {a // f a = d} =>
        (e p.1 d p.2).hom.app (M p.1) ≫ blockι g K' M ⟨p.1, (hfg p.1).symm.trans p.2⟩
      inv := fun d => biproduct.desc fun p : {a // g a = d} =>
        (e p.1 d ((hfg p.1).trans p.2)).inv.app (M p.1) ≫
          blockι f K M ⟨p.1, (hfg p.1).trans p.2⟩
      hom_inv_id := funext fun d => biproduct.hom_ext' _ _ fun p => by
        change biproduct.ι _ p ≫ biproduct.desc _ ≫ biproduct.desc _ = biproduct.ι _ p ≫ 𝟙 _
        rw [biproduct.ι_desc_assoc]
        erw [Category.assoc, biproduct.ι_desc]
        erw [Iso.hom_inv_id_app_assoc]
        exact (Category.comp_id _).symm
      inv_hom_id := funext fun d => biproduct.hom_ext' _ _ fun p => by
        change biproduct.ι _ p ≫ biproduct.desc _ ≫ biproduct.desc _ = biproduct.ι _ p ≫ 𝟙 _
        rw [biproduct.ι_desc_assoc]
        erw [Category.assoc, biproduct.ι_desc]
        erw [Iso.inv_hom_id_app_assoc]
        exact (Category.comp_id _).symm })
    fun {M M'} φ => funext fun d => biproduct.hom_ext' _ _ fun p => by
      change blockι f K M p ≫ (blockSum f K).map φ d ≫ biproduct.desc _ =
        blockι f K M p ≫ biproduct.desc _ ≫ (blockSum g K').map φ d
      rw [← Category.assoc, blockι_map, biproduct.ι_desc_assoc, Category.assoc,
        biproduct.ι_desc, Category.assoc, blockι_map, NatTrans.naturality_assoc]

theorem blockι_blockSumCongrIso_hom (M : ∀ a, C a) {d : Dd} (p : {a // f a = d}) :
    blockι f K M p ≫ (blockSumCongrIso hfg K K' e).hom.app M d =
      (e p.1 d p.2).hom.app (M p.1) ≫ blockι g K' M ⟨p.1, (hfg p.1).symm.trans p.2⟩ :=
  biproduct.ι_desc _ _

end Congr

section CompCongr

variable {A B B' Dd : Type*} (s₁ : A → B) (s₂ : B → Dd) (s₁' : A → B') (s₂' : B' → Dd)
  [∀ b, Finite {a // s₁ a = b}] [∀ d, Finite {b // s₂ b = d}]
  [∀ d, Finite {a // s₂ (s₁ a) = d}] [∀ b, Finite {a // s₁' a = b}]
  [∀ d, Finite {b // s₂' b = d}] [∀ d, Finite {a // s₂' (s₁' a) = d}]
  (hfg : ∀ a, s₂ (s₁ a) = s₂' (s₁' a))
  {C : A → Type*} [∀ a, Category (C a)]
  {Mid : B → Type*} [∀ b, Category (Mid b)] [∀ b, Preadditive (Mid b)]
  [∀ b, HasFiniteBiproducts (Mid b)]
  {Mid' : B' → Type*} [∀ b, Category (Mid' b)] [∀ b, Preadditive (Mid' b)]
  [∀ b, HasFiniteBiproducts (Mid' b)]
  {D : Dd → Type*} [∀ d, Category (D d)] [∀ d, Preadditive (D d)]
  [∀ d, HasFiniteBiproducts (D d)]
  (L₁ : ∀ (a : A) (b : B), s₁ a = b → C a ⥤ Mid b)
  (L₂ : ∀ (b : B) (d : Dd), s₂ b = d → Mid b ⥤ D d) [∀ b d h, (L₂ b d h).Additive]
  (L₁' : ∀ (a : A) (b : B'), s₁' a = b → C a ⥤ Mid' b)
  (L₂' : ∀ (b : B') (d : Dd), s₂' b = d → Mid' b ⥤ D d) [∀ b d h, (L₂' b d h).Additive]
  (e : ∀ (a : A) (d : Dd) (h : s₂ (s₁ a) = d),
    compBlock s₁ s₂ L₁ L₂ a d h ≅ compBlock s₁' s₂' L₁' L₂' a d ((hfg a).symm.trans h))

/-- **Two composites of block sums with the same composite index map**, compared blockwise:
`blockSumCompIso`, then `blockSumCongrIso` along `e`, then `blockSumCompIso` back. -/
def blockSumCompCongrIso :
    blockSum s₁ L₁ ⋙ blockSum s₂ L₂ ≅ blockSum s₁' L₁' ⋙ blockSum s₂' L₂' :=
  blockSumCompIso s₁ s₂ L₁ L₂ ≪≫
    blockSumCongrIso hfg (compBlock s₁ s₂ L₁ L₂) (compBlock s₁' s₂' L₁' L₂') e ≪≫
    (blockSumCompIso s₁' s₂' L₁' L₂').symm

@[reassoc]
theorem gen₂_blockSumCompCongrIso_hom (M : ∀ a, C a) (a : A) {d : Dd} (h₂ : s₂ (s₁ a) = d) :
    gen₂ s₁ s₂ L₁ L₂ M a rfl h₂ ≫ (blockSumCompCongrIso s₁ s₂ s₁' s₂' hfg L₁ L₂ L₁' L₂' e).hom.app
        M d =
      (e a d h₂).hom.app (M a) ≫ gen₂ s₁' s₂' L₁' L₂' M a rfl ((hfg a).symm.trans h₂) := by
  change gen₂ s₁ s₂ L₁ L₂ M a rfl h₂ ≫ (blockSumCompIso s₁ s₂ L₁ L₂).hom.app M d ≫
      (blockSumCongrIso hfg _ _ e).hom.app M d ≫ (blockSumCompIso s₁' s₂' L₁' L₂').inv.app M d = _
  rw [reassoc_of% gen₂_blockSumCompIso_hom, reassoc_of% blockι_blockSumCongrIso_hom]
  exact congrArg _ (biproduct.ι_desc _ _)

variable {s₁ s₂ s₁' s₂' hfg L₁ L₂ L₁' L₂' e} in
/-- **`blockSumCompCongrIso` carries blockwise 2-morphisms on the inner and outer blocks**, if
the blockwise isomorphisms do. -/
theorem blockSumCompCongrIso_whisker (α : ∀ a b h, L₁ a b h ⟶ L₁ a b h)
    (α' : ∀ b d h, L₂' b d h ⟶ L₂' b d h)
    (he : ∀ (a : A) (d : Dd) (h : s₂ (s₁ a) = d),
      Functor.whiskerRight (α a (s₁ a) rfl) (L₂ (s₁ a) d h) ≫ (e a d h).hom =
        (e a d h).hom ≫
          Functor.whiskerLeft (L₁' a (s₁' a) rfl) (α' (s₁' a) d ((hfg a).symm.trans h))) :
    Functor.whiskerRight (blockSumMap s₁ α) (blockSum s₂ L₂) ≫
        (blockSumCompCongrIso s₁ s₂ s₁' s₂' hfg L₁ L₂ L₁' L₂' e).hom =
      (blockSumCompCongrIso s₁ s₂ s₁' s₂' hfg L₁ L₂ L₁' L₂' e).hom ≫
        Functor.whiskerLeft (blockSum s₁' L₁') (blockSumMap s₂' α') := by
  ext M : 2
  refine gen₂_ext s₁ s₂ L₁ L₂ fun a b d h₁ h₂ => ?_
  subst h₁
  change gen₂ s₁ s₂ L₁ L₂ M a rfl h₂ ≫ (blockSum s₂ L₂).map ((blockSumMap s₁ α).app M) d ≫
      (blockSumCompCongrIso s₁ s₂ s₁' s₂' hfg L₁ L₂ L₁' L₂' e).hom.app M d =
    gen₂ s₁ s₂ L₁ L₂ M a rfl h₂ ≫
      (blockSumCompCongrIso s₁ s₂ s₁' s₂' hfg L₁ L₂ L₁' L₂' e).hom.app M d ≫
        (blockSumMap s₂' α').app ((blockSum s₁' L₁').obj M) d
  have h1 : gen₂ s₁ s₂ L₁ L₂ M a rfl h₂ ≫ (blockSum s₂ L₂).map ((blockSumMap s₁ α).app M) d =
      (L₂ (s₁ a) d h₂).map ((α a (s₁ a) rfl).app (M a)) ≫ gen₂ s₁ s₂ L₁ L₂ M a rfl h₂ := by
    rw [gen₂, Category.assoc, blockι_map, ← Functor.map_comp_assoc]
    erw [blockι_blockSumMap]
    rw [Functor.map_comp, Category.assoc]
  have h2 : gen₂ s₁' s₂' L₁' L₂' M a rfl ((hfg a).symm.trans h₂) ≫
      (blockSumMap s₂' α').app ((blockSum s₁' L₁').obj M) d =
      (α' (s₁' a) d ((hfg a).symm.trans h₂)).app ((L₁' a (s₁' a) rfl).obj (M a)) ≫
        gen₂ s₁' s₂' L₁' L₂' M a rfl ((hfg a).symm.trans h₂) := by
    rw [gen₂, Category.assoc]
    erw [blockι_blockSumMap]
    rw [← Category.assoc]
    erw [(α' (s₁' a) d _).naturality]
    rw [Category.assoc]
  have h3 := congrArg (fun t => NatTrans.app t (M a)) (he a d h₂)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h3
  rw [reassoc_of% h1, gen₂_blockSumCompCongrIso_hom, gen₂_blockSumCompCongrIso_hom_assoc, h2]
  exact (reassoc_of% h3) _

end CompCongr

end

end Categorification.TwoRep
