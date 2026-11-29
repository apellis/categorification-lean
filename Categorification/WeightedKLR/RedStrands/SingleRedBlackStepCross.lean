/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedBlackStepDots
import Categorification.WeightedKLR.RedStrands.BlackPresCLUpCross
import Categorification.WeightedKLR.RedStrands.SingleRedBlackCrossModule

set_option backward.isDefEq.respectTransparency false

/-!
# Two black strands of the derived action on the projectives `e(𝐢) T^λ`, one red strand

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and
proof of Proposition 7.22 (b), one red strand. Let `y = (tl ≫ hd') ≫ hd` be a 1-morphism of
Cautis–Lauda's presentation whose last two letters are upward strands `F_i F_j`, and suppose the
block `μ` of `tl M` is `e(𝐬) T^λ_μ` in degree `0`. Two applications of `SingleRed.blackStepIso`
identify the block `δ` of `y M` with `e(𝐬 j i) T^λ_δ`. Then
(`SingleRed.blackStepIso_cross`) the crossing of the two head strands acts as the right
multiplication by `c`, whenever the derived crossing on inductions of `e(𝐬) T^λ_μ` does
(`SingleRed.derivedIndCrossOfEq_self_app_single`, `SingleRed.derivedIndCrossOfEq_ne_app_single`).

The coherence step is `Pseudofunctor.map₂_associator_whiskerLeft`: the image of a 2-morphism
`f ◁ η` of the last two letters, conjugated by associators.

The hypotheses are those of `blackPresCL`, including the route hypothesis `hΛ₀` of
`blackRouqFamily`.
-/

namespace CategoryTheory.Pseudofunctor

open _root_.CategoryTheory.Bicategory _root_.CategoryTheory.Category

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] (F : Pseudofunctor B C)

/-- The image of a 2-morphism `η` of the last two 1-morphisms of `f ≫ g ≫ h`, conjugated by
associators, composed with the composition constraints, is `F.map f ◁ F.map₂ η` up to the
composition constraints of `g ≫ h`. -/
theorem map₂_associator_whiskerLeft {a b c c' d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (g' : b ⟶ c') (h' : c' ⟶ d) (η : g ≫ h ⟶ g' ≫ h') :
    F.map₂ ((α_ f g h).hom ≫ f ◁ η ≫ (α_ f g' h').inv) ≫ (F.mapComp (f ≫ g') h').hom ≫
        (F.mapComp f g').hom ▷ F.map h' =
      (F.mapComp (f ≫ g) h).hom ≫ (F.mapComp f g).hom ▷ F.map h ≫
        (α_ (F.map f) (F.map g) (F.map h)).hom ≫
        F.map f ◁ ((F.mapComp g h).inv ≫ F.map₂ η ≫ (F.mapComp g' h').hom) ≫
        (α_ (F.map f) (F.map g') (F.map h')).inv := by
  rw [mapComp_assoc_left_hom, mapComp_assoc_left_hom_assoc]
  simp only [PrelaxFunctor.map₂_comp, assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    whiskerLeft_hom_inv_assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc F.toPrelaxFunctor (α_ f g' h').inv, Iso.inv_hom_id,
    PrelaxFunctor.map₂_id, id_comp, map₂_whisker_left, assoc, assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Pseudofunctor

noncomputable section

namespace Categorification.Stendhal.SingleRed

open CategoryTheory CategoryTheory.Limits MulOpposite KLR KLRAlgebra TwoRep QuantumGroup
  KL3.Diagram CyclotomicAction DoubleDiagram StringDiagrams InductionAlong
open scoped Classical
open Bicategory

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe w u₁

variable {I : Type} {k : Type} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 1 → I →₀ ℕ}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {hQ : IsRouquierQ C Q}
  {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{0, 0, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := 1)) 0 :
      I ⊕ Fin 1 → ℤ) P)
  (hwf : P.WFDom)
  [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin 1, (Λ r i : ℤ))
  (hsym : KLRSymm Q)

set_option hygiene false in
local notation "𝕊" β => (DerivedCategory.singleFunctor
  (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ) 0)

set_option hygiene false in
local notation "𝔹" => RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat

set_option hygiene false in
local notation "𝔽" => Stendhal.blackPresCL hP hwf hΛ₀ hsym

section Step

variable {a : 𝔹} {r r₁ r₂ c : X} (tl : a ⟶ (⟨⟨r⟩⟩ : 𝔹))
  (hd' : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨r₁⟩⟩) (hd : (⟨⟨r₁⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩)
  (hd₂' : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨r₂⟩⟩) (hd₂ : (⟨⟨r₂⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩) (i j : I)
  (hw' : (LinearCat.revHom hd').obj.word = [⟨(true, j), r⟩])
  (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), r₁⟩])
  (hw₂' : (LinearCat.revHom hd₂').obj.word = [⟨(true, i), r⟩])
  (hw₂ : (LinearCat.revHom hd₂).obj.word = [⟨(true, j), r₂⟩])
  (hx : (LinearCat.revHom (hd' ≫ hd)).obj.word = wd RD r [((true, i) : Letter I), (true, j)])
  (hy : (LinearCat.revHom (hd₂' ≫ hd₂)).obj.word = wd RD r [((true, j) : Letter I), (true, i)])
  (M : ((𝔽).obj a).carrier) {μ β₁ β₂ δ : Multiset I} (pμ : blockWeight RD Λ₀ μ = r)
  (pβ₁ : blockWeight RD Λ₀ β₁ = r₁) (pβ₂ : blockWeight RD Λ₀ β₂ = r₂)
  (pδ : blockWeight RD Λ₀ δ = c)
  (hb₁ : ({j} : Multiset I) + μ = β₁) (hδ₁ : ({i} : Multiset I) + β₁ = δ)
  (hb₂ : ({i} : Multiset I) + μ = β₂) (hδ₂ : ({j} : Multiset I) + β₂ = δ)

/-- The composite crossing on `tl ≫ (hd' ≫ hd)`, through the composition constraints, at `M`. -/
theorem blackPresCL_map₂_cross_app :
    ((𝔽).map₂ ((α_ tl hd' hd).hom ≫ tl ◁ upCrossOfWord hQ _ _ i j r hx hy ≫
        (α_ tl hd₂' hd₂).inv)).hom.app M ≫ ((𝔽).mapComp (tl ≫ hd₂') hd₂).hom.hom.app M ≫
        ((𝔽).map hd₂).obj.map (((𝔽).mapComp tl hd₂').hom.hom.app M) =
      ((𝔽).mapComp (tl ≫ hd') hd).hom.hom.app M ≫
        ((𝔽).map hd).obj.map (((𝔽).mapComp tl hd').hom.hom.app M) ≫
        (((𝔽).mapComp hd' hd).inv.hom.app (((𝔽).map tl).obj.obj M) ≫
          ((𝔽).map₂ (upCrossOfWord hQ _ _ i j r hx hy)).hom.app (((𝔽).map tl).obj.obj M) ≫
          ((𝔽).mapComp hd₂' hd₂).hom.hom.app (((𝔽).map tl).obj.obj M)) := by
  have h := congrArg (fun θ => θ.hom.app M)
    (Pseudofunctor.map₂_associator_whiskerLeft (𝔽) tl hd' hd hd₂' hd₂
      (upCrossOfWord hQ _ _ i j r hx hy))
  simp only [LinearCat.vcomp_hom_app] at h
  refine h.trans ?_
  have e₁ : (α_ ((𝔽).map tl) ((𝔽).map hd') ((𝔽).map hd)).hom.hom.app M = 𝟙 _ := rfl
  have e₂ : (α_ ((𝔽).map tl) ((𝔽).map hd₂') ((𝔽).map hd₂)).inv.hom.app M = 𝟙 _ := rfl
  rw [e₁, e₂, Category.id_comp, Category.comp_id]
  rfl

/-- **The crossing of the two head strands** (Webster, arXiv:1309.3796v3, Theorem 4.31 and
§4.6): if the block `μ` of `tl M` is `e(𝐬) T^λ_μ` and the derived crossing on inductions of
`e(𝐬) T^λ_μ` acts as the right multiplication by `c₀` (`hc`), then the crossing of the head
strands `F_i F_j ⟶ F_j F_i` acts on the block `δ` of `(tl ≫ hd') ≫ hd` as the right
multiplication by `c₀`, through two applications of `SingleRed.blackStepIso`. -/
theorem blackStepIso_cross (s : Seq μ)
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s))))
    (c₀ : (TensorProductAlgebra k Q Λ δ)ᵐᵒᵖ)
    (hc : (derivedIndCrossOfEq Λ hQ hsym i j hb₁ hδ₁ hb₂ hδ₂).app ((𝕊 μ).obj
        (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) ≫
        (derivedFFSingleRedFirstIdealIso Q Λ hQ j i hb₂ hδ₂ s).hom =
      (derivedFFSingleRedFirstIdealIso Q Λ hQ i j hb₁ hδ₁ s).hom ≫
        (𝕊 δ).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ δ (appendSeq i hδ₁ (appendSeq j hb₁ s)))
          (redFirstIdem Q Λ δ (appendSeq j hδ₂ (appendSeq i hb₂ s))) c₀
          (redFirstIdem_isIdempotentElem Q Λ δ _)))) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨δ, pδ⟩).map (((𝔽).map₂
        ((α_ tl hd' hd).hom ≫ tl ◁ upCrossOfWord hQ _ _ i j r hx hy ≫
          (α_ tl hd₂' hd₂).inv)).hom.app M) ≫
        (blackStepIso hP hwf hΛ₀ hsym (tl ≫ hd₂') hd₂ j hw₂ M pβ₂ pδ hδ₂ _ rfl
          (appendSeq i hb₂ s)
          (blackStepIso hP hwf hΛ₀ hsym tl hd₂' i hw₂' M pμ pβ₂ hb₂ _ rfl s W)).hom =
      (blackStepIso hP hwf hΛ₀ hsym (tl ≫ hd') hd i hw M pβ₁ pδ hδ₁ _ rfl
          (appendSeq j hb₁ s)
          (blackStepIso hP hwf hΛ₀ hsym tl hd' j hw' M pμ pβ₁ hb₁ _ rfl s W)).hom ≫
        (𝕊 δ).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ δ (appendSeq i hδ₁ (appendSeq j hb₁ s)))
          (redFirstIdem Q Λ δ (appendSeq j hδ₂ (appendSeq i hb₂ s))) c₀
          (redFirstIdem_isIdempotentElem Q Λ δ _))) := by
  have hB := congrArg (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨δ, pδ⟩).map
    (blackPresCL_map₂_cross_app hP hwf hΛ₀ hsym tl hd' hd hd₂' hd₂ i j hx hy M)
  simp only [Functor.map_comp] at hB
  have hmain := blackPresCL_map₂_upCrossOfWord_block hP hwf hΛ₀ hsym hd' hd hd₂' hd₂ i j hw' hw
    hw₂' hw₂ hx hy (((𝔽).map tl).obj.obj M) ⟨μ, pμ⟩ ⟨β₁, pβ₁⟩ ⟨β₂, pβ₂⟩ ⟨δ, pδ⟩ hb₁ hδ₁ hb₂ hδ₂
  simp only [Functor.map_comp, Category.assoc] at hmain
  have hmain' := reassoc_of% hmain
  have hnat := ((derivedIndCrossOfEq Λ hQ hsym i j hb₁ hδ₁ hb₂ hδ₂).naturality W.hom).symm
  have hc' := hc
  simp only [derivedFFSingleRedFirstIdealIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc] at hc'
  simp only [blackStepIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Functor.mapIso_hom, Iso.app_hom, ObjectProperty.ι_map, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% (blackPresCLMapUpBlockIso_hom_naturality hP hwf hΛ₀ hsym hd₂ j r₂ hw₂
      (M' := ((𝔽).map hd₂').obj.obj (((𝔽).map tl).obj.obj M))
      (((𝔽).mapComp tl hd₂').hom.hom.app M) ⟨β₂, pβ₂⟩ ⟨δ, pδ⟩ hδ₂),
    ← reassoc_of% (blackPresCLMapUpBlockIso_hom_naturality hP hwf hΛ₀ hsym hd i r₁ hw
      (M' := ((𝔽).map hd').obj.obj (((𝔽).map tl).obj.obj M))
      (((𝔽).mapComp tl hd').hom.hom.app M) ⟨β₁, pβ₁⟩ ⟨δ, pδ⟩ hδ₁)]
  rw [reassoc_of% hB]
  simp only [hmain']
  simp only [Functor.comp_map] at hnat
  simp only [reassoc_of% hnat]
  exact congrArg (fun g => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ g) hc'

end Step

end Categorification.Stendhal.SingleRed
