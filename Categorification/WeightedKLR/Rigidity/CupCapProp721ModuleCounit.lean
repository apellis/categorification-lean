/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721ModuleDot
import Categorification.WeightedKLR.Rigidity.CupCapProp721CapMateTrace
import Categorification.WeightedKLR.Rigidity.CupCapProp721MixedCrossMateDirect

/-!
# Proposition 7.21 on Mathlib's derived categories: compatibility with the counit

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Proposition 7.21. On derived categories of dg modules the mate of `𝕂 ⋙ 𝔉⁺_i ≅ 𝔉_i ⋙ 𝕂` along
`𝔉_i ⊣ 𝔈_i` is the inverse of `𝕂 ⋙ 𝔈⁺_i ≅ 𝔈_i ⋙ 𝕂` (`CupCap.capFDerivedIso_hom_mate`), that is,
the two isomorphisms are compatible with the counits. Both isomorphisms are transported to
Mathlib's derived categories (`CupCap.moduleCapFIso`, `CupCap.moduleCapEIso`) along the
comparison equivalences, which carry the dg counits to the derived counits of induction and
restriction (`CupCap.derivedBlackFEAdjunctionOfEq_counit_comparison`,
`CupCap.derivedPlusFEAdjunctionOfEq_counit_comparison`). Hence the transported isomorphisms are
compatible with the counits of `derivedAdjOfEq` (`CupCap.moduleCapFIso_counit`).

## Main results

* `CupCap.transportSquareIso_counit`: transport of a counit compatibility along
  `CupCap.transportSquareIso`.
* `CupCap.moduleCapFIso_counit`.

Route hypotheses (tracked): those of `CupCap.moduleCapFIso`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra MulOpposite InductionAlong DG.DegreeZero

section Transport

variable {𝒟₁ 𝒟₂ 𝒟₃ 𝒟₄ D₁ D₂ D₃ D₄ : Type*} [Category* 𝒟₁] [Category* 𝒟₂] [Category* 𝒟₃]
  [Category* 𝒟₄] [Category* D₁] [Category* D₂] [Category* D₃] [Category* D₄]
  (E₁ : 𝒟₁ ≌ D₁) (E₂ : 𝒟₂ ≌ D₂) (E₃ : 𝒟₃ ≌ D₃) (E₄ : 𝒟₄ ≌ D₄)
  {A : 𝒟₁ ⥤ 𝒟₂} {B : 𝒟₂ ⥤ 𝒟₃} {C : 𝒟₁ ⥤ 𝒟₄} {D : 𝒟₄ ⥤ 𝒟₃} {B' : 𝒟₃ ⥤ 𝒟₂}
  {C' : 𝒟₄ ⥤ 𝒟₁} {Ah : D₁ ⥤ D₂} {Bh : D₂ ⥤ D₃} {Ch : D₁ ⥤ D₄} {Dh : D₄ ⥤ D₃}
  {Bh' : D₃ ⥤ D₂} {Ch' : D₄ ⥤ D₁}
  (cA : A ⋙ E₂.functor ≅ E₁.functor ⋙ Ah) (cB : B ⋙ E₃.functor ≅ E₂.functor ⋙ Bh)
  (cC : C ⋙ E₄.functor ≅ E₁.functor ⋙ Ch) (cD : D ⋙ E₃.functor ≅ E₄.functor ⋙ Dh)
  (cB' : B' ⋙ E₂.functor ≅ E₃.functor ⋙ Bh') (cC' : C' ⋙ E₁.functor ≅ E₄.functor ⋙ Ch')
  (eF : A ⋙ B ≅ C ⋙ D) (eE : D ⋙ B' ≅ C' ⋙ A)
  {adj : C ⊣ C'} {adjP : B ⊣ B'} {adjh : Ch ⊣ Ch'} {adjPh : Bh ⊣ Bh'}

/-- The inverse of `CupCap.transportSquareIso` at objects in the image of `E₁`. -/
theorem transportSquareIso_inv_app_functor (x : 𝒟₄) :
    (transportSquareIso E₄ E₃ E₂ E₁ cD cB' cC' cA eE).inv.app (E₄.functor.obj x) =
      Ah.map (cC'.inv.app x) ≫ cA.inv.app (C'.obj x) ≫ E₂.functor.map (eE.inv.app x) ≫
        cB'.hom.app (D.obj x) ≫ Bh'.map (cD.hom.app x) := by
  refine Iso.inv_ext
    (f := (transportSquareIso E₄ E₃ E₂ E₁ cD cB' cC' cA eE).app (E₄.functor.obj x)) ?_
  rw [Iso.app_hom, transportSquareIso_hom_app_functor]
  simp

include adj adjP in
/-- **A counit compatibility passes along `CupCap.transportSquareIso`**: if `eF : A ⋙ B ≅ C ⋙ D`
and `eE : D ⋙ B' ≅ C' ⋙ A` are compatible with the counits of `C ⊣ C'` and `B ⊣ B'`, and the
comparisons carry these counits to those of `Ch ⊣ Ch'` and `Bh ⊣ Bh'`, then the transported
isomorphisms are compatible with the counits of `Ch ⊣ Ch'` and `Bh ⊣ Bh'`. -/
theorem transportSquareIso_counit
    (hε : ∀ d, E₄.functor.map (adj.counit.app d) =
      cC.hom.app (C'.obj d) ≫ Ch.map (cC'.hom.app d) ≫ adjh.counit.app (E₄.functor.obj d))
    (hεP : ∀ d, E₃.functor.map (adjP.counit.app d) =
      cB.hom.app (B'.obj d) ≫ Bh.map (cB'.hom.app d) ≫ adjPh.counit.app (E₃.functor.obj d))
    (hm : ∀ d, B.map (eE.inv.app d) ≫ adjP.counit.app (D.obj d) =
      eF.hom.app (C'.obj d) ≫ D.map (adj.counit.app d)) (N : D₄) :
    Bh.map ((transportSquareIso E₄ E₃ E₂ E₁ cD cB' cC' cA eE).inv.app N) ≫
        adjPh.counit.app (Dh.obj N) =
      (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD eF).hom.app (Ch'.obj N) ≫
        Dh.map (adjh.counit.app N) := by
  set tF := transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD eF
  set tE := transportSquareIso E₄ E₃ E₂ E₁ cD cB' cC' cA eE
  have key : ∀ d, Bh.map (tE.inv.app (E₄.functor.obj d)) ≫
      adjPh.counit.app (Dh.obj (E₄.functor.obj d)) =
      tF.hom.app (Ch'.obj (E₄.functor.obj d)) ≫ Dh.map (adjh.counit.app (E₄.functor.obj d)) := by
    intro d
    have nF := tF.hom.naturality (cC'.hom.app d)
    simp only [Functor.comp_map, Functor.comp_obj] at nF
    have hF := transportSquareIso_hom_app_functor E₁ E₂ E₃ E₄ cA cB cC cD eF (C'.obj d)
    have hE := transportSquareIso_inv_app_functor E₁ E₂ E₃ E₄ cA cD cB' cC' eE d
    have nP := adjPh.counit.naturality (cD.hom.app d)
    simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at nP
    have nB := cB.inv.naturality (eE.inv.app d)
    simp only [Functor.comp_map, Functor.comp_obj] at nB
    have nD := cD.hom.naturality (adj.counit.app d)
    simp only [Functor.comp_map, Functor.comp_obj] at nD
    have hεP' := hεP (D.obj d)
    have hε' := hε d
    have hm' := hm d
    -- RHS: move `tF` to the image of `E₁`
    have hR : tF.hom.app (Ch'.obj (E₄.functor.obj d)) =
        Bh.map (Ah.map (cC'.inv.app d)) ≫ tF.hom.app (E₁.functor.obj (C'.obj d)) ≫
          Dh.map (Ch.map (cC'.hom.app d)) := by
      rw [← nF, ← Bh.map_comp_assoc, ← Ah.map_comp]
      erw [Iso.inv_hom_id_app]
      rw [Ah.map_id, Bh.map_id, Category.id_comp]
    rw [hR, hF, hE]
    simp only [Functor.map_comp, Category.assoc]
    rw [nP]
    have hP2 : Bh.map (cB'.hom.app (D.obj d)) ≫ adjPh.counit.app (E₃.functor.obj (D.obj d)) =
        cB.inv.app (B'.obj (D.obj d)) ≫ E₃.functor.map (adjP.counit.app (D.obj d)) := by
      rw [hεP', Iso.inv_hom_id_app_assoc]
    rw [reassoc_of% hP2, reassoc_of% nB, ← E₃.functor.map_comp_assoc, hm',
      E₃.functor.map_comp, Category.assoc]
    have hD : E₃.functor.map (D.map (adj.counit.app d)) ≫ cD.hom.app d =
        cD.hom.app (C.obj (C'.obj d)) ≫ Dh.map (cC.hom.app (C'.obj d)) ≫
          Dh.map (Ch.map (cC'.hom.app d)) ≫ Dh.map (adjh.counit.app (E₄.functor.obj d)) := by
      rw [← Dh.map_comp, ← Dh.map_comp, ← hε']
      exact nD
    rw [hD]
  let φ := E₄.counitIso.app N
  have hK := key (E₄.inverse.obj N)
  have n1 := tE.inv.naturality φ.hom
  have n2 := adjPh.counit.naturality (Dh.map φ.hom)
  have n3 := tF.hom.naturality (Ch'.map φ.hom)
  have n4 := adjh.counit.naturality φ.hom
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2 n3 n4
  rw [← cancel_epi (Bh.map (Ah.map (Ch'.map φ.hom))), ← Bh.map_comp_assoc, n1, Bh.map_comp,
    Category.assoc, n2, reassoc_of% hK, ← Dh.map_comp, ← n4, Dh.map_comp, reassoc_of% n3]

end Transport

/-! ### The counit -/

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {j : ℕ} {hj : j ≤ ℓ} {ν₀ : Multiset I}
  {L : Type} [AddCommGroup L] [Module (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  [∀ β : Multiset I, DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ]
  [∀ β : Multiset I,
    DG.HasDerivedCategory.{0, 0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ]
  [∀ β : Multiset I, HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  [∀ β : Multiset I, HasDerivedCategory.{0}
    (ModuleCat.{0} (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) β)ᵐᵒᵖ)]
  [Module k L] [IsScalarTower k (StendhalAlgebra k Q Λc ν₀)ᵐᵒᵖ L]
  (hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : L), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0)
  (hQ : KLRSymm Q) (hκ : ∀ i', IsUnit (cupScalar Q ν₀ i')) (hP : PullOff k Q Λc ν₀ L)
  (hPL : PullOffLeft k Q Λc ν₀ L)
  (hfin : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Finite k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  (hproj : ∀ (t : Seq (stendhalWeight 2 ν₀)) (ht : IsRedOrdered t), Module.Projective k
    (BalancedTensor.idemPart k L (op (StendhalAlgebra.e (k := k) (Q := Q) (Λ := Λc) t ht))))
  {C : QuantumGroup.CartanDatum I} (hRq : IsRouquierQ C Q)
  {ν β : Multiset I} {i : I}

/-- **`CupCap.moduleCapFIso` and `CupCap.moduleCapEIso` are compatible with the counits of
`𝔉_i ⊣ 𝔈_i`** (Webster, arXiv:1309.3796v3, §7.3, proof of Proposition 7.21), on Mathlib's
derived categories, with the derived adjunctions `derivedAdjOfEq` for `λ` and `λ⁺`: `𝕂` of the
counit at `X` is `𝕂 𝔉 𝔈 X ≅ 𝔉⁺ 𝕂 𝔈 X ≅ 𝔉⁺ 𝔈⁺ 𝕂 X` followed by the counit at `𝕂 X`. This is the
transport of `CupCap.capFDerivedIso_hom_mate`. Route hypotheses (tracked): those of
`CupCap.moduleCapFIso`. -/
theorem moduleCapFIso_counit (h : ({i} : Multiset I) + ν = β)
    (hp : ({i} : Multiset I) + (ν + ν₀) = β + ν₀)
    (X : DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)) :
    (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β).map
        ((derivedAdjOfEq Λ hRq i h).counit.app X) =
      (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp).inv.app
          ((derivedEOfEq Q Λ i h).obj X) ≫
        (derivedFOfEq (plusLabels Λ Λc j hj) hRq i hp).map
          ((moduleCapEIso hL hQ hκ hP hPL hfin hproj h hp).inv.app X) ≫
        (derivedAdjOfEq (plusLabels Λ Λc j hj) hRq i hp).counit.app
          ((moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β).obj X) := by
  subst h
  have hm : ∀ d, (derivedPlusF.{0} k Q Λ Λc j hj ν₀ ν i).map
      ((capEDerivedIso ν i hL hQ hκ hP hPL hfin hproj).inv.app d) ≫
        (derivedPlusFEAdjunction ν i C hRq).counit.app
          ((coevaluationFunctor.{0, 0} k Q Λ Λc j hj _ ν₀ L).obj d) =
      (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).hom.app
          ((derivedBlackE.{0} Q Λ i ν).obj d) ≫
        (coevaluationFunctor.{0, 0} k Q Λ Λc j hj _ ν₀ L).map
          ((derivedBlackFEAdjunction ν i C hRq).counit.app d) := fun d => by
    have h1 := mateEquiv_counit (derivedBlackFEAdjunction (Λ := Λ) ν i C hRq)
      (derivedPlusFEAdjunction (Λc := Λc) (j := j) (hj := hj) (ν₀ := ν₀) ν i C hRq)
      (TwoSquare.mk _ _ _ _ (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq).hom) d
    have h2 := congrArg (fun t => NatTrans.app t d)
      (capFDerivedIso_hom_mate (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (ν₀ := ν₀) (L := L) ν i
        hL hQ hκ hP hPL hfin hproj C hRq)
    erw [h2] at h1
    exact h1
  have := blackFOfEq_preservesFiniteLimits Λ hRq i (rfl : ({i} : Multiset I) + ν = _)
  have := blackFOfEq_preservesFiniteColimits Λ hRq i (rfl : ({i} : Multiset I) + ν = _)
  have := blackFOfEq_preservesFiniteLimits (plusLabels Λ Λc j hj) hRq i hp
  have := blackFOfEq_preservesFiniteColimits (plusLabels Λ Λc j hj) hRq i hp
  have H := transportSquareIso_counit
    (derivedComparisonEquivalence.{0, 0} (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ)
    (derivedComparisonEquivalence.{0, 0}
      (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (ν + ν₀))ᵐᵒᵖ)
    (derivedComparisonEquivalence.{0, 0}
      (TensorProductAlgebra k Q (plusLabels Λ Λc j hj) (({i} : Multiset I) + ν + ν₀))ᵐᵒᵖ)
    (derivedComparisonEquivalence.{0, 0}
      (TensorProductAlgebra k Q Λ (({i} : Multiset I) + ν))ᵐᵒᵖ)
    (moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L ν)
    (derivedPlusFOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀
      (rfl : ({i} : Multiset I) + ν = _) C hRq hp)
    (derivedBlackFOfEqComparisonIso.{0, 0} Q Λ (rfl : ({i} : Multiset I) + ν = _) C hRq)
    (moduleCoevaluationComparisonIso k Q Λ Λc j hj ν₀ L (({i} : Multiset I) + ν))
    (derivedPlusEOfEqComparisonIso.{0, 0} k Q Λ Λc j hj ν₀
      (rfl : ({i} : Multiset I) + ν = _) hp)
    (derivedBlackEOfEqComparisonIso.{0, 0} Q Λ (rfl : ({i} : Multiset I) + ν = _))
    (capFDerivedIso ν i hL hQ hκ hP hPL hfin hproj C hRq)
    (capEDerivedIso ν i hL hQ hκ hP hPL hfin hproj)
    (adj := derivedBlackFEAdjunction ν i C hRq) (adjP := derivedPlusFEAdjunction ν i C hRq)
    (adjh := derivedAdjOfEq Λ hRq i (rfl : ({i} : Multiset I) + ν = _))
    (adjPh := derivedAdjOfEq (plusLabels Λ Λc j hj) hRq i hp)
    (fun d => derivedBlackFEAdjunctionOfEq_counit_comparison
      (rfl : ({i} : Multiset I) + ν = _) C hRq d)
    (fun d => derivedPlusFEAdjunctionOfEq_counit_comparison
      (rfl : ({i} : Multiset I) + ν = _) C hRq hp d) hm X
  unfold moduleCapFIso moduleCapEIso
  erw [H, Iso.inv_hom_id_app_assoc]

end Categorification.Stendhal.CupCap
