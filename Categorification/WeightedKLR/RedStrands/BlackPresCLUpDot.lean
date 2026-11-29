/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.LinearCatFreeLift
import Categorification.WeightedKLR.RedStrands.BlackRouqWordBlocks

set_option backward.isDefEq.respectTransparency false

/-!
# The dot of the derived action on one upward strand, block by block

Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31:
the derived action `blackPresCL` of Cautis–Lauda's presentation sends the dot on an upward
strand `F_i` to the derived dot on induction (`blackRouqDot`, the derived functor of the mate
`indDotOfEq` of the dot on restriction).

* `upDotOfWord`: the dot generator on a 1-morphism whose word is the single letter `F_i`;
* **`blackPresCL_map₂_upDotOfWord_block`**: at the block `δ = {i} + β`, through
  `blackPresCLMapUpBlockIso`, its action on `M` is the derived dot of the block `β` of `M`;
* `blackPresCLMapUpBlockIso_hom_naturality`: `blackPresCLMapUpBlockIso` is natural in `M`;
* `blackPresCL_mapComp_hom_app_eqToHom`, `_inv_`: the composition constraints of the derived
  action act on objects by `eqToHom` (they are images of free coherence 2-cells).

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
/-- The upward dot on a 1-morphism whose word is the single letter `F_i`. -/
def upDotOfWord {a b : RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat} (x : a ⟶ b) (i : I)
    (r : X) (hx : (LinearCat.revHom x).obj.word = [⟨(true, i), r⟩]) : x ⟶ x := by
  obtain ⟨⟨ra⟩⟩ := a
  obtain ⟨⟨rb⟩⟩ := b
  obtain ⟨⟨st, w'⟩, h1, h2, h3⟩ := x
  change w' = _ at hx
  subst hx
  exact (CL.presCL RD k (univScalars hQ RD)).lin (LinDiagram.of (Diagram.ofLayer
    ⟨st, [], .gen (.dot ⟨(true, i), r⟩), []⟩
    ⟨trivial, h2.1.symm, ⟨rfl, trivial⟩, rfl, ⟨rfl, trivial⟩, rfl, trivial⟩))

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

/-- The composition constraint of the derived action acts on objects by `eqToHom`. -/
theorem blackPresCL_mapComp_hom_app_eqToHom
    {a b c : RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat} (f : a ⟶ b) (g : b ⟶ c)
    (M : ((blackPresCL hP hwf hΛ₀ hsym).obj a).carrier) :
    ∃ h, ((blackPresCL hP hwf hΛ₀ hsym).mapComp f g).hom.hom.app M = eqToHom h :=
  LinearCat.freeLift_map₂_app_eqToHom (blackRouqFamily hP hwf hsym hΛ₀).model.pre
    (Diagrams.BicatInterp.PresPseudo.splitR f g).hom M

/-- The inverse composition constraint of the derived action acts on objects by `eqToHom`. -/
theorem blackPresCL_mapComp_inv_app_eqToHom
    {a b c : RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat} (f : a ⟶ b) (g : b ⟶ c)
    (M : ((blackPresCL hP hwf hΛ₀ hsym).obj a).carrier) :
    ∃ h, ((blackPresCL hP hwf hΛ₀ hsym).mapComp f g).inv.hom.app M = eqToHom h :=
  LinearCat.freeLift_map₂_app_eqToHom (blackRouqFamily hP hwf hsym hΛ₀).model.pre
    (Diagrams.BicatInterp.PresPseudo.splitR f g).inv M

/-- **`blackPresCLMapUpBlockIso` is natural** in the object of the weight space. -/
theorem blackPresCLMapUpBlockIso_hom_naturality
    {a b : RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat} (x : a ⟶ b) (i : I) (r : X)
    (hx : (LinearCat.revHom x).obj.word = [⟨(true, i), r⟩])
    {M M' : ((blackPresCL hP hwf hΛ₀ hsym).obj a).carrier} (φ : M ⟶ M')
    (β : WeightBlocks RD Λ₀ a.as.region) (δ : WeightBlocks RD Λ₀ b.as.region)
    (hβ : ({i} : Multiset I) + β.1 = δ.1) :
    (blackBlockEval hP hwf hΛ₀ hsym b δ).map (((blackPresCL hP hwf hΛ₀ hsym).map x).obj.map φ) ≫
        (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym x i r hx M' β δ hβ).hom =
      (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym x i r hx M β δ hβ).hom ≫
        (derivedFOfEq Λ hQ i hβ).map ((blackBlockEval hP hwf hΛ₀ hsym a β).map φ) := by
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
  dsimp only [blackPresCLMapUpBlockIso, blackRouqEBlockIso, id]
  let _ := blockSuccFibreUnique RD Λ₀ i (RouqFamily.up_reg i rfl h2.1) (δ := δ) (Subtype.ext hβ)
  exact blockSum_map_comp_uniqueIso (blockSucc RD Λ₀ i (RouqFamily.up_reg i rfl h2.1)) _ φ δ

/-- **The dot on one upward strand of the derived action, at one block** (Webster,
arXiv:1309.3796v3, Theorem 4.31): through `blackPresCLMapUpBlockIso`, the action of the dot
generator on `F_i M` at the block `δ = {i} + β` is the derived dot on induction of the block
`β` of `M`. -/
theorem blackPresCL_map₂_upDotOfWord_block
    {a b : RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat} (x : a ⟶ b) (i : I) (r : X)
    (hx : (LinearCat.revHom x).obj.word = [⟨(true, i), r⟩])
    (M : ((blackPresCL hP hwf hΛ₀ hsym).obj a).carrier) (β : WeightBlocks RD Λ₀ a.as.region)
    (δ : WeightBlocks RD Λ₀ b.as.region) (hβ : ({i} : Multiset I) + β.1 = δ.1) :
    (blackBlockEval hP hwf hΛ₀ hsym b δ).map
        (((blackPresCL hP hwf hΛ₀ hsym).map₂ (upDotOfWord hQ x i r hx)).hom.app M) ≫
      (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym x i r hx M β δ hβ).hom =
    (blackPresCLMapUpBlockIso hP hwf hΛ₀ hsym x i r hx M β δ hβ).hom ≫
      (derivedIndDotOfEq Λ hQ i hβ).app ((blackBlockEval hP hwf hΛ₀ hsym a β).obj M) := by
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
  refine (congrArg (· ≫ _) (congrArg (blackBlockEval hP hwf hΛ₀ hsym _ δ).map
    (?_ : _ = (blackRouqDot Λ hQ RD Λ₀ i (RouqFamily.up_reg i rfl h2.1)).hom.app M))).trans ?_
  · dsimp only [upDotOfWord, blackPresCL, blackPresCLPseudofunctorOfUpKLR,
      blackPresCLPseudofunctorOf]
    erw [RouqFamily.presCLPseudofunctor_map₂_lin]
    rw [Diagrams.BicatInterp.admissibleMap_of, Diagrams.BicatInterp.admissibleInterp_layer,
      Diagrams.BicatInterp.coreC_eq]
    unfold Diagrams.BicatInterp.core
    refine (LinearCat.freeLift_conj_app (blackRouqFamily hP hwf hsym hΛ₀).model.pre
      _ _ _ _).trans ?_
    exact eqToHom_comp_comp_eqToHom_self
      (C := (blackWeightSpace Q Λ RD Λ₀ (sh RD ((true, i) : Letter I) + r)).carrier) _ _ _
  · dsimp only [blackPresCLMapUpBlockIso, blackRouqEBlockIso, id]
    let _ := blockSuccFibreUnique RD Λ₀ i (RouqFamily.up_reg i rfl h2.1) (δ := δ) (Subtype.ext hβ)
    exact blockSumMap_app_comp_uniqueIso (blockSucc RD Λ₀ i (RouqFamily.up_reg i rfl h2.1))
      (fun _ _ hβ' => derivedIndDotOfEq Λ hQ i (blockSucc_eq RD Λ₀ i hβ')) M δ

end

end Categorification.Stendhal
