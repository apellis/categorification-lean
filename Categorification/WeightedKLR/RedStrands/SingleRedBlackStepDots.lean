/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackPresCLUpDot
import Categorification.WeightedKLR.RedStrands.SingleRedBlackAppendGenerators

set_option backward.isDefEq.respectTransparency false

/-!
# One black strand of the derived action on the projectives `e(𝐢) T^λ`, one red strand

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and
proof of Proposition 7.22 (b), one red strand. Let `y = tl ≫ hd` be a 1-morphism of
Cautis–Lauda's presentation whose head `hd` is one upward strand `F_i`, and suppose the block
`μ` of `tl M` is `e(𝐬) T^λ_μ` in degree `0`. Then the block `β = {i} + μ` of `y M` is
`e(𝐬 i) T^λ_β` (`SingleRed.blackStepIso`, the step of `SingleRed.upWordBlockIso`), and:

* `SingleRed.blackStepIso_dot`: the dot on the head strand acts as the right multiplication by
  the dot on the appended strand;
* `SingleRed.blackStepIso_whiskerRight`: a 2-morphism of the tail acting as the right
  multiplication by `c` acts, whiskered by the head, as the right multiplication by the image of
  `c` under the black-strand map.

The hypotheses are those of `blackPresCL`, including the route hypothesis `hΛ₀` of
`blackRouqFamily`.
-/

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

omit [Field k] in
theorem _root_.Categorification.TwoRep.LinearCat.inv_hom_app {k : Type*} [CommRing k]
    {A B : LinearCat k} {f g : A ⟶ B} (e : f ≅ g) (M : A.carrier) :
    e.inv.hom.app M ≫ e.hom.hom.app M = 𝟙 _ := by
  rw [← LinearCat.vcomp_hom_app, e.inv_hom_id]
  rfl

section Step

variable {a : 𝔹} {r c : X} (tl : a ⟶ (⟨⟨r⟩⟩ : 𝔹)) (hd : (⟨⟨r⟩⟩ : 𝔹) ⟶ ⟨⟨c⟩⟩) (i : I)
  (hw : (LinearCat.revHom hd).obj.word = [⟨(true, i), r⟩])
  (M : ((𝔽).obj a).carrier) {μ β : Multiset I} (pμ : blockWeight RD Λ₀ μ = r)
  (pβ : blockWeight RD Λ₀ β = c) (hβ : ({i} : Multiset I) + μ = β)

/-- **One black strand, one red strand** (Webster, arXiv:1309.3796v3, §4.6): if the block `μ`
of `tl M` is `e(𝐬) T^λ_μ` (`W`), the block `β = {i} + μ` of `y M`, for `y = tl ≫ hd` with
`hd = F_i`, is `e(𝐬 i) T^λ_β`. -/
def blackStepIso (y : a ⟶ ⟨⟨c⟩⟩) (hy : y = tl ≫ hd) (s : Seq μ)
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨β, pβ⟩).obj (((𝔽).map y).obj.obj M) ≅
      (𝕊 β).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ β (appendSeq i hβ s)))) :=
  eqToIso (congrArg (fun y' : a ⟶ ⟨⟨c⟩⟩ =>
      (blackBlockEval hP hwf hΛ₀ hsym _ ⟨β, pβ⟩).obj (((𝔽).map y').obj.obj M)) hy) ≪≫
    (blackBlockEval hP hwf hΛ₀ hsym _ _).mapIso
      (((ObjectProperty.ι _).mapIso ((𝔽).mapComp tl hd)).app _) ≪≫
    blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym hd i r hw _ ⟨μ, pμ⟩ ⟨β, pβ⟩ hβ ≪≫
    (derivedFOfEq Λ hQ i hβ).mapIso W ≪≫
    derivedFOfEqSingleRedFirstIdealIso Q Λ hQ i hβ s

/-- **The dot on the head strand** acts on `e(𝐬 i) T^λ_β` as the right multiplication by the dot
on the appended strand (Webster, arXiv:1309.3796v3, Theorem 4.31 and §4.6). -/
theorem blackStepIso_dot (y : a ⟶ ⟨⟨c⟩⟩) (hy : y = tl ≫ hd) (s : Seq μ)
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨β, pβ⟩).map (((𝔽).map₂
        (eqToHom hy ≫ (tl ◁ upDotOfWord hQ hd i r hw) ≫ eqToHom hy.symm)).hom.app M) ≫
        (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W).hom =
      (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W).hom ≫
        (𝕊 β).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ β (appendSeq i hβ s))
          (redFirstIdem Q Λ β (appendSeq i hβ s)) (castOp Q Λ hβ (op (appendedDot Q Λ i μ)))
          (redFirstIdem_isIdempotentElem Q Λ β _))) := by
  subst hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, blackStepIso, Iso.trans_hom,
    eqToIso_refl, Iso.refl_hom, Pseudofunctor.map₂_whisker_left, LinearCat.vcomp_hom_app,
    Category.assoc, Functor.mapIso_hom, Iso.app_hom, ObjectProperty.ι_map]
  simp only [Functor.map_comp, Category.assoc]
  have hcancel : (blackBlockEval hP hwf hΛ₀ hsym _ ⟨β, pβ⟩).map
      (((𝔽).mapComp tl hd).inv.hom.app M) ≫ (blackBlockEval hP hwf hΛ₀ hsym _ ⟨β, pβ⟩).map
      (((𝔽).mapComp tl hd).hom.hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, LinearCat.inv_hom_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hcancel]
  refine congrArg (fun g => _ ≫ g) ?_
  have h1 := blackPresCL_map₂_upDotOfWord_block hP hwf hΛ₀ hsym hd i r hw
    (((𝔽).map tl).obj.obj M) ⟨μ, pμ⟩ ⟨β, pβ⟩ hβ
  erw [reassoc_of% h1]
  refine congrArg (fun g => _ ≫ g) ?_
  rw [← (derivedIndDotOfEq Λ hQ i hβ).naturality_assoc]
  refine congrArg (fun g => _ ≫ g) ?_
  exact derivedIndDotOfEq_app_single_redFirstIdeal Q Λ hQ i hβ s

/-- **A 2-morphism of the tail, whiskered by the head strand**: if `θ : tl ⟶ tl'` acts as the
right multiplication by `c` from `e(𝐬) T^λ_μ` to `e(𝐬') T^λ_μ`, then `θ ▷ hd` acts as the right
multiplication by the image of `c` under the black-strand map (Webster, arXiv:1309.3796v3,
§4.6). -/
theorem blackStepIso_whiskerRight (tl' : a ⟶ (⟨⟨r⟩⟩ : 𝔹)) (θ : tl ⟶ tl') (y y' : a ⟶ ⟨⟨c⟩⟩)
    (hy : y = tl ≫ hd) (hy' : y' = tl' ≫ hd) (s s' : Seq μ)
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s))))
    (W' : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl').obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s'))))
    (c₀ : (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ)
    (hθ : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).map
        (((𝔽).map₂ θ).hom.app M) ≫ W'.hom =
      W.hom ≫ (𝕊 μ).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ μ s)
        (redFirstIdem Q Λ μ s') c₀ (redFirstIdem_isIdempotentElem Q Λ μ s')))) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨β, pβ⟩).map (((𝔽).map₂
        (eqToHom hy ≫ (θ ▷ hd) ≫ eqToHom hy'.symm)).hom.app M) ≫
        (blackStepIso hP hwf hΛ₀ hsym tl' hd i hw M pμ pβ hβ y' hy' s' W').hom =
      (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W).hom ≫
        (𝕊 β).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ β (appendSeq i hβ s))
          (redFirstIdem Q Λ β (appendSeq i hβ s')) (appendBlackOpOfEq Q Λ i hβ c₀)
          (redFirstIdem_isIdempotentElem Q Λ β _))) := by
  subst hy hy'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, blackStepIso, Iso.trans_hom,
    eqToIso_refl, Iso.refl_hom, Pseudofunctor.map₂_whisker_right, LinearCat.vcomp_hom_app,
    Category.assoc, Functor.mapIso_hom, Iso.app_hom, ObjectProperty.ι_map]
  simp only [Functor.map_comp, Category.assoc]
  have hcancel : (blackBlockEval hP hwf hΛ₀ hsym _ ⟨β, pβ⟩).map
      (((𝔽).mapComp tl' hd).inv.hom.app M) ≫ (blackBlockEval hP hwf hΛ₀ hsym _ ⟨β, pβ⟩).map
      (((𝔽).mapComp tl' hd).hom.hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, LinearCat.inv_hom_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hcancel]
  refine congrArg (fun g => _ ≫ g) ?_
  have h1 := blackPresCLMapUpBlockIso_hom_naturality hP hwf hΛ₀ hsym hd i r hw
    (((𝔽).map₂ θ).hom.app M) ⟨μ, pμ⟩ ⟨β, pβ⟩ hβ
  erw [reassoc_of% h1]
  refine congrArg (fun g => _ ≫ g) ?_
  rw [← Functor.map_comp_assoc, hθ, Functor.map_comp_assoc]
  refine congrArg (fun g => _ ≫ g) ?_
  exact derivedFOfEq_map_single_idemRightMul Q Λ hQ i hβ s s' c₀

omit [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)] in
/-- Right multiplications between the projectives `e(𝐬) T`, transported along equalities of
the sequences. -/
theorem idemRightMul_eqToHom {ν : Multiset I} {s₁ s₂ s₁' s₂' : Seq ν} (h : s₁ = s₁')
    (h' : s₂ = s₂') (y : (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ) :
    ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁) (redFirstIdem Q Λ ν s₂) y
        (redFirstIdem_isIdempotentElem Q Λ ν s₂)) ≫
        eqToHom (congrArg (fun s => ModuleCat.of (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ ν s))) h') =
      eqToHom (congrArg (fun s => ModuleCat.of (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ
          (idemLeftIdeal (redFirstIdem Q Λ ν s))) h) ≫
        ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν s₁') (redFirstIdem Q Λ ν s₂') y
          (redFirstIdem_isIdempotentElem Q Λ ν s₂')) := by
  subst h h'
  simp

/-- `blackStepIso_dot` followed by a relabelling `s' = 𝐬 i` of the sequence, with the dot on the
appended strand written as the dot `x_b` on the last strand `b`. -/
theorem blackStepIso_dot_eqToIso (y : a ⟶ ⟨⟨c⟩⟩) (hy : y = tl ≫ hd) (s : Seq μ) (s' : Seq β)
    (hs : appendSeq i hβ s = s')
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s))))
    (b : Fin (Multiset.card β)) (hb : (b : ℕ) = Multiset.card μ) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨β, pβ⟩).map (((𝔽).map₂
        (eqToHom hy ≫ (tl ◁ upDotOfWord hQ hd i r hw) ≫ eqToHom hy.symm)).hom.app M) ≫
        (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W ≪≫
          (𝕊 β).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
            (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ β s))) hs))).hom =
      (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W ≪≫
          (𝕊 β).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
            (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ β s))) hs))).hom ≫
        (𝕊 β).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ β s')
          (redFirstIdem Q Λ β s') (op (insertRed Q Λ β (KLRAlgebra.x b)))
          (redFirstIdem_isIdempotentElem Q Λ β _))) := by
  rw [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom,
    reassoc_of% (blackStepIso_dot hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W),
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, idemRightMul_castOp_appendedDot,
    idemRightMul_eqToHom hs hs]
  obtain rfl : b = ⟨Multiset.card μ, by rw [← hβ]; simp⟩ := Fin.ext hb
  rfl

/-- `blackStepIso_whiskerRight` for an old dot `x_b`, followed by relabellings of the sequences:
the whiskered dot is the dot `x_b` at the same position. -/
theorem blackStepIso_whiskerRight_eqToIso (tl' : a ⟶ (⟨⟨r⟩⟩ : 𝔹)) (θ : tl ⟶ tl')
    (y y' : a ⟶ ⟨⟨c⟩⟩) (hy : y = tl ≫ hd) (hy' : y' = tl' ≫ hd) (s s₂ : Seq μ)
    (s' s₂' : Seq β) (hs : appendSeq i hβ s = s') (hs₂ : appendSeq i hβ s₂ = s₂')
    (W : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl).obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s))))
    (W' : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).obj (((𝔽).map tl').obj.obj M) ≅
      (𝕊 μ).obj (ModuleCat.of _ (idemLeftIdeal (redFirstIdem Q Λ μ s₂))))
    (b : Fin (Multiset.card μ)) (b' : Fin (Multiset.card β)) (hb : (b' : ℕ) = b)
    (hθ : (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨r⟩⟩ : 𝔹) ⟨μ, pμ⟩).map
        (((𝔽).map₂ θ).hom.app M) ≫ W'.hom =
      W.hom ≫ (𝕊 μ).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ μ s)
        (redFirstIdem Q Λ μ s₂) (op (insertRed Q Λ μ (KLRAlgebra.x b)))
        (redFirstIdem_isIdempotentElem Q Λ μ s₂)))) :
    (blackBlockEval hP hwf hΛ₀ hsym (⟨⟨c⟩⟩ : 𝔹) ⟨β, pβ⟩).map (((𝔽).map₂
        (eqToHom hy ≫ (θ ▷ hd) ≫ eqToHom hy'.symm)).hom.app M) ≫
        (blackStepIso hP hwf hΛ₀ hsym tl' hd i hw M pμ pβ hβ y' hy' s₂ W' ≪≫
          (𝕊 β).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
            (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ β s))) hs₂))).hom =
      (blackStepIso hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ y hy s W ≪≫
          (𝕊 β).mapIso (eqToIso (congrArg (fun s => ModuleCat.of
            (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ β s))) hs))).hom ≫
        (𝕊 β).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ β s')
          (redFirstIdem Q Λ β s₂') (op (insertRed Q Λ β (KLRAlgebra.x b')))
          (redFirstIdem_isIdempotentElem Q Λ β _))) := by
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, eqToIso.hom,
    eqToIso.hom, reassoc_of% (blackStepIso_whiskerRight hP hwf hΛ₀ hsym tl hd i hw M pμ pβ hβ
      tl' θ y y' hy hy' s s₂ W W' _ hθ),
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    idemRightMul_appendBlackOpOfEq_insertRed_x, idemRightMul_eqToHom hs hs₂]
  obtain rfl : b' = ⟨b.val, by rw [← hβ]; simp⟩ := Fin.ext hb
  rfl

end Step

end Categorification.Stendhal.SingleRed
