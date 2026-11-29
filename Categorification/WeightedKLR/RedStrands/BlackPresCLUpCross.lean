/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackPresCLUpDot

set_option backward.isDefEq.respectTransparency false

/-!
# The crossing of the derived action on two upward strands, block by block

Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31:
the derived action `blackPresCL` of Cautis–Lauda's presentation sends the crossing of two upward
strands `F_i F_j ⟶ F_j F_i` to the derived crossing on inductions (`blackRouqCross`, the derived
functor of the mate `indCrossOfEq` of the crossing on restrictions).

* `upCrossOfWord`: the crossing generator on a 1-morphism whose word is `F_i F_j`;
* `blackRouqCross_app_blockIso`: on blocks with one summand, the crossing `blackRouqCross`
  acts through the two applications of `blackRouqEBlockIso` as the derived crossing;
* **`blackPresCL_map₂_upCrossOfWord_block`**: at the block `δ`, through two applications of
  `blackPresCLMapUpBlockIso`, the action of the crossing on `F_i F_j M` is the derived crossing
  of the block `γ` of `M`.

The hypotheses are those of `blackPresCL`, including the route hypothesis `hΛ₀` of
`blackRouqFamily`.
-/

namespace Categorification.Stendhal

open CategoryTheory CategoryTheory.Limits KLR TwoRep QuantumGroup KL3.Diagram CyclotomicAction
  DoubleDiagram StringDiagrams
open scoped Classical

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u w u₁

noncomputable section

variable {I : Type u} {k : Type u} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {hQ : IsRouquierQ C Q}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}

variable (hQ) in
/-- The upward crossing `F_i F_j ⟶ F_j F_i` on 1-morphisms whose words are `F_i F_j` and
`F_j F_i`, with rightmost region `r`. -/
def upCrossOfWord {a b : RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat} (x y : a ⟶ b)
    (i j : I) (r : X)
    (hx : (LinearCat.revHom x).obj.word = wd RD r [((true, i) : Letter I), (true, j)])
    (hy : (LinearCat.revHom y).obj.word = wd RD r [((true, j) : Letter I), (true, i)]) :
    x ⟶ y := by
  obtain ⟨⟨ra⟩⟩ := a
  obtain ⟨⟨rb⟩⟩ := b
  obtain ⟨⟨st, w'⟩, h1, h2, h3⟩ := x
  obtain ⟨⟨st', w''⟩, h1', h2', h3'⟩ := y
  change w' = _ at hx
  change w'' = _ at hy
  subst hx hy
  change st = rb at h1
  change st' = rb at h1'
  subst h1
  subst h1'
  exact (CL.presCL RD k (univScalars hQ RD)).lin (LinDiagram.of (Diagram.ofLayer
    ⟨st', [], .gen (.cross true i j r), []⟩
    ⟨trivial, h2.1.symm, ⟨rfl, rfl, trivial⟩, rfl,
      ⟨(add_left_comm (sh RD (true, i)) (sh RD (true, j)) r).symm, rfl, trivial⟩, rfl,
      trivial⟩))

section Blocks

variable [∀ β : Multiset I,
    _root_.HasDerivedCategory.{u} (ModuleCat.{u} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]

variable (Λ hQ RD Λ₀) in
/-- On blocks with one summand, the generator of `F_i F_j M` at the blocks `γ → β → δ` inverts
the two applications of `blackRouqEBlockIso`. -/
theorem gen₂_comp_blackRouqEBlockIso (i j : I) {x y t : X} (h₁ : x + RD.iX j = y)
    (h₂ : y + RD.iX i = t) (M : ∀ γ : WeightBlocks RD Λ₀ x,
      _root_.DerivedCategory (ModuleCat.{u} (TensorProductAlgebra k Q Λ γ.1)ᵐᵒᵖ))
    {γ : WeightBlocks RD Λ₀ x} {β : WeightBlocks RD Λ₀ y} {δ : WeightBlocks RD Λ₀ t}
    (hb : blockSucc RD Λ₀ j h₁ γ = β) (hd : blockSucc RD Λ₀ i h₂ β = δ) :
    gen₂ (blockSucc RD Λ₀ j h₁) (blockSucc RD Λ₀ i h₂) (derivedFBlock Λ hQ RD Λ₀ j h₁)
        (derivedFBlock Λ hQ RD Λ₀ i h₂) M γ hb hd ≫
      (blackRouqEBlockIso Λ hQ RD Λ₀ i h₂ ((blackRouqE Λ hQ RD Λ₀ j h₁).obj.obj M) hd).hom ≫
      (derivedFOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hd)).map
        (blackRouqEBlockIso Λ hQ RD Λ₀ j h₁ M hb).hom = 𝟙 _ := by
  let _ := blockSuccFibreUnique RD Λ₀ i h₂ hd
  let _ := blockSuccFibreUnique RD Λ₀ j h₁ hb
  simp only [blackRouqEBlockIso, biproductUniqueIso_hom_eq, gen₂, Category.assoc]
  erw [biproduct.ι_π_self_assoc]
  rw [← Functor.map_comp]
  erw [biproduct.ι_π_self]
  exact CategoryTheory.Functor.map_id _ _

variable (Λ hQ RD Λ₀) in
/-- **The crossing on weight spaces, through the blocks**: on blocks with one summand,
`blackRouqCross` acts as the derived crossing `derivedIndCrossOfEq` of the block `γ`. -/
theorem blackRouqCross_app_blockIso (hsym : KLRSymm Q) (i j : I) {x y z t : X}
    (h₁ : x + RD.iX j = y) (h₂ : y + RD.iX i = t) (h₃ : x + RD.iX i = z) (h₄ : z + RD.iX j = t)
    (M : ∀ γ : WeightBlocks RD Λ₀ x,
      _root_.DerivedCategory (ModuleCat.{u} (TensorProductAlgebra k Q Λ γ.1)ᵐᵒᵖ))
    {γ : WeightBlocks RD Λ₀ x} {β : WeightBlocks RD Λ₀ y} {β' : WeightBlocks RD Λ₀ z}
    {δ : WeightBlocks RD Λ₀ t} (hb : blockSucc RD Λ₀ j h₁ γ = β)
    (hd : blockSucc RD Λ₀ i h₂ β = δ) (hb' : blockSucc RD Λ₀ i h₃ γ = β')
    (hd' : blockSucc RD Λ₀ j h₄ β' = δ) :
    (blackRouqCross Λ hQ RD Λ₀ hsym i j h₁ h₂ h₃ h₄).hom.app M δ ≫
        (blackRouqEBlockIso Λ hQ RD Λ₀ j h₄ ((blackRouqE Λ hQ RD Λ₀ i h₃).obj.obj M) hd').hom ≫
        (derivedFOfEq Λ hQ j (blockSucc_eq RD Λ₀ j hd')).map
          (blackRouqEBlockIso Λ hQ RD Λ₀ i h₃ M hb').hom =
      ((blackRouqEBlockIso Λ hQ RD Λ₀ i h₂ ((blackRouqE Λ hQ RD Λ₀ j h₁).obj.obj M) hd).hom ≫
        (derivedFOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hd)).map
          (blackRouqEBlockIso Λ hQ RD Λ₀ j h₁ M hb).hom) ≫
        (derivedIndCrossOfEq Λ hQ hsym i j (blockSucc_eq RD Λ₀ j hb) (blockSucc_eq RD Λ₀ i hd)
          (blockSucc_eq RD Λ₀ i hb') (blockSucc_eq RD Λ₀ j hd')).app (M γ) := by
  let E : (blackRouqE Λ hQ RD Λ₀ i h₂).obj.obj ((blackRouqE Λ hQ RD Λ₀ j h₁).obj.obj M) δ ≅ _ :=
    blackRouqEBlockIso Λ hQ RD Λ₀ i h₂ ((blackRouqE Λ hQ RD Λ₀ j h₁).obj.obj M) hd ≪≫
      (derivedFOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hd)).mapIso
        (blackRouqEBlockIso Λ hQ RD Λ₀ j h₁ M hb)
  have hE : gen₂ (blockSucc RD Λ₀ j h₁) (blockSucc RD Λ₀ i h₂) (derivedFBlock Λ hQ RD Λ₀ j h₁)
      (derivedFBlock Λ hQ RD Λ₀ i h₂) M γ hb hd = E.inv := by
    rw [← Iso.comp_hom_eq_id]
    exact gen₂_comp_blackRouqEBlockIso Λ hQ RD Λ₀ i j h₁ h₂ M hb hd
  change _ = E.hom ≫ _
  rw [← Iso.inv_comp_eq, ← hE, reassoc_of% (gen₂_blackRouqCross Λ hQ RD Λ₀ hsym i j h₁ h₂ h₃ h₄
    M γ hb hd hb' hd'), gen₂_comp_blackRouqEBlockIso Λ hQ RD Λ₀ j i h₃ h₄ M hb' hd',
    Category.comp_id]

end Blocks

variable {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)
  [∀ β : Multiset I,
    _root_.HasDerivedCategory.{u} (ModuleCat.{u} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))
  (hsym : KLRSymm Q)

set_option hygiene false in
local notation "𝔹" => RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat

set_option hygiene false in
local notation "𝔽" => blackPresCL hP hwf hΛ₀ hsym

/-- `blackPresCLMapUpBlockIso` without the transport along the left region of the strand:
for a 1-morphism with word `F_i`, the action of `F_i` is `blackRouqE` along the region equation
read off the word, and the block `δ` is `blackRouqEBlockIso`. -/
def blackPresCLMapUpBlockIso' {a b : 𝔹} (x : a ⟶ b) (i : I) (r : X)
    (hx : (LinearCat.revHom x).obj.word = [⟨(true, i), r⟩])
    (M : ((𝔽).obj a).carrier) (β : WeightBlocks RD Λ₀ a.as.region)
    (δ : WeightBlocks RD Λ₀ b.as.region) (hβ : ({i} : Multiset I) + β.1 = δ.1) :
    (blackBlockEval hP hwf hΛ₀ hsym b δ).obj (((𝔽).map x).obj.obj M) ≅
      (derivedFOfEq Λ hQ i hβ).obj ((blackBlockEval hP hwf hΛ₀ hsym a β).obj M) := by
  obtain ⟨⟨ra⟩⟩ := a
  obtain ⟨⟨rb⟩⟩ := b
  obtain ⟨⟨st, w'⟩, h1, h2, h3⟩ := x
  change w' = _ at hx
  subst hx
  change r = ra at h3
  subst h3
  change st = rb at h1
  subst h1
  exact blackRouqEBlockIso Λ hQ RD Λ₀ i (RouqFamily.up_reg i rfl h2.1) M (Subtype.ext hβ)

theorem blackPresCLMapUpBlockIso_eq' {a b : 𝔹} (x : a ⟶ b) (i : I) (r : X)
    (hx : (LinearCat.revHom x).obj.word = [⟨(true, i), r⟩])
    (M : ((𝔽).obj a).carrier) (β : WeightBlocks RD Λ₀ a.as.region)
    (δ : WeightBlocks RD Λ₀ b.as.region) (hβ : ({i} : Multiset I) + β.1 = δ.1) :
    blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym x i r hx M β δ hβ =
      blackPresCLMapUpBlockIso' hP hwf hΛ₀ hsym x i r hx M β δ hβ := by
  obtain ⟨⟨ra⟩⟩ := a
  obtain ⟨⟨rb⟩⟩ := b
  obtain ⟨⟨st, w'⟩, h1, h2, h3⟩ := x
  change w' = _ at hx
  subst hx
  change r = ra at h3
  subst h3
  change st = rb at h1
  subst h1
  have hst : sh RD ((true, i) : Letter I) + r = st := h2.1
  subst hst
  rfl

theorem blackPresCL_map₂_upCrossOfWord_block {r r₁ r₂ c : X}
    (hd' : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨r₁⟩⟩) (hd : (⟨⟨r₁⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩)
    (hd₂' : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨r₂⟩⟩) (hd₂ : (⟨⟨r₂⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩) (i j : I)
    (hw' : (LinearCat.revHom hd').obj.word = [⟨(true, j), r⟩])
    (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), r₁⟩])
    (hw₂' : (LinearCat.revHom hd₂').obj.word = [⟨(true, i), r⟩])
    (hw₂ : (LinearCat.revHom hd₂).obj.word = [⟨(true, j), r₂⟩])
    (hx : (LinearCat.revHom (hd' ≫ hd)).obj.word = wd RD r [((true, i) : Letter I), (true, j)])
    (hy : (LinearCat.revHom (hd₂' ≫ hd₂)).obj.word = wd RD r [((true, j) : Letter I), (true, i)])
    (N : ((𝔽).obj ⟨⟨r⟩⟩).carrier) (γ : WeightBlocks RD Λ₀ r) (β₁ : WeightBlocks RD Λ₀ r₁)
    (β₂ : WeightBlocks RD Λ₀ r₂) (δ : WeightBlocks RD Λ₀ c)
    (hb₁ : ({j} : Multiset I) + γ.1 = β₁.1) (hδ₁ : ({i} : Multiset I) + β₁.1 = δ.1)
    (hb₂ : ({i} : Multiset I) + γ.1 = β₂.1) (hδ₂ : ({j} : Multiset I) + β₂.1 = δ.1) :
    (blackBlockEval hP hwf hΛ₀ hsym ⟨⟨c⟩⟩ δ).map (((𝔽).mapComp hd' hd).inv.hom.app N ≫
        ((𝔽).map₂ (upCrossOfWord hQ _ _ i j r hx hy)).hom.app N ≫
        ((𝔽).mapComp hd₂' hd₂).hom.hom.app N) ≫
      (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym hd₂ j r₂ hw₂ _ β₂ δ hδ₂).hom ≫
      (derivedFOfEq Λ hQ j hδ₂).map
        (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym hd₂' i r hw₂' N γ β₂ hb₂).hom =
    (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym hd i r₁ hw _ β₁ δ hδ₁).hom ≫
      (derivedFOfEq Λ hQ i hδ₁).map
        (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym hd' j r hw' N γ β₁ hb₁).hom ≫
      (derivedIndCrossOfEq Λ hQ hsym i j hb₁ hδ₁ hb₂ hδ₂).app
        ((blackBlockEval hP hwf hΛ₀ hsym ⟨⟨r⟩⟩ γ).obj N) := by
  obtain ⟨⟨s₁, w₁⟩, a1, a2, a3⟩ := hd'
  obtain ⟨⟨s₂, w₂⟩, b1, b2, b3⟩ := hd
  obtain ⟨⟨s₃, w₃⟩, c1, c2, c3⟩ := hd₂'
  obtain ⟨⟨s₄, w₄⟩, d1, d2, d3⟩ := hd₂
  change w₁ = _ at hw'
  change w₂ = _ at hw
  change w₃ = _ at hw₂'
  change w₄ = _ at hw₂
  subst w₁ w₂ w₃ w₄
  change s₁ = r₁ at a1
  change s₂ = c at b1
  change s₃ = r₂ at c1
  change s₄ = c at d1
  subst s₁ s₂ s₃ s₄
  have e1 : sh RD ((true, j) : Letter I) + r = r₁ := a2.1
  have e3 : sh RD ((true, i) : Letter I) + r = r₂ := c2.1
  subst r₁ r₂
  have e2 : sh RD ((true, i) : Letter I) + (sh RD ((true, j) : Letter I) + r) = c := b2.1
  subst c
  have hX : ((𝔽).map₂ (upCrossOfWord hQ _ _ i j r hx hy)).hom.app N =
      (blackRouqCross Λ hQ RD Λ₀ hsym i j (RouqFamily.cross_up_reg j r)
        (RouqFamily.cross_up_reg' i j rfl) (RouqFamily.cross_up_reg i r)
        (RouqFamily.cross_up_swap i j rfl)).hom.app N := by
    dsimp only [upCrossOfWord, blackPresCL, blackPresCLPseudofunctorOfUpKLR,
      blackPresCLPseudofunctorOf]
    erw [RouqFamily.presCLPseudofunctor_map₂_lin]
    rw [Diagrams.BicatInterp.admissibleMap_of, Diagrams.BicatInterp.admissibleInterp_layer,
      Diagrams.BicatInterp.coreC_eq]
    unfold Diagrams.BicatInterp.core
    refine (LinearCat.freeLift_conj_app (blackRouqFamily hP hwf hsym hΛ₀).model.pre
      _ _ _ _).trans ?_
    refine Eq.symm ((conj_eqToHom_iff_heq' _ _ _ _).2 ?_)
    exact HEq.rfl
  obtain ⟨e₁, he₁⟩ := blackPresCL_mapComp_inv_app_eqToHom hP hwf hΛ₀ hsym _ _ N
  obtain ⟨e₂, he₂⟩ := blackPresCL_mapComp_hom_app_eqToHom hP hwf hΛ₀ hsym _ _ N
  rw [he₁, he₂, hX]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, blackPresCLMapUpBlockIso_eq']
  dsimp only [blackPresCLMapUpBlockIso', id]
  have key := blackRouqCross_app_blockIso Λ hQ RD Λ₀ hsym i j (RouqFamily.cross_up_reg j r)
    (RouqFamily.cross_up_reg' i j rfl) (RouqFamily.cross_up_reg i r)
    (RouqFamily.cross_up_swap i j rfl) N (γ := γ) (β := β₁) (β' := β₂) (δ := δ) (Subtype.ext hb₁)
    (Subtype.ext hδ₁) (Subtype.ext hb₂) (Subtype.ext hδ₂)
  exact key.trans (Category.assoc _ _ _)


end

end Categorification.Stendhal
