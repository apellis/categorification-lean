/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721ModuleCategories
import Categorification.WeightedKLR.Rigidity.CupCapProp721ComparisonSquare

/-!
# Proposition 7.21 on Mathlib's derived categories: compatibility with the dots

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.3,
Proposition 7.21. The isomorphism `CupCap.moduleCapFIso : 𝕂_ν ⋙ 𝔉⁺_i ≅ 𝔉_i ⋙ 𝕂_β` on Mathlib's
derived categories is the transport (`CupCap.transportSquareIso`) of `CupCap.capFDerivedIso` on
derived categories of dg modules. The dots on the dg side are the conjugates of the derived dots
along the comparison isomorphisms used in this transport, so the compatibility of
`CupCap.capFDerivedIso` with the dots (`CupCap.capFDerivedIso_dot`) passes to
`CupCap.moduleCapFIso` (`CupCap.moduleCapFIso_dot`), with the derived dots `derivedIndDotOfEq`
of the weight-space functors of `blackRouqData` for `λ` and `λ⁺`.

## Main results

* `CupCap.transportSquareIso_whisker`: transport of a 2-morphism identity along
  `CupCap.transportSquareIso`.
* `CupCap.moduleCapFIso_dot`.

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
  {A : 𝒟₁ ⥤ 𝒟₂} {B : 𝒟₂ ⥤ 𝒟₃} {C : 𝒟₁ ⥤ 𝒟₄} {D : 𝒟₄ ⥤ 𝒟₃} {Ah : D₁ ⥤ D₂}
  {Bh : D₂ ⥤ D₃} {Ch : D₁ ⥤ D₄} {Dh : D₄ ⥤ D₃} (cA : A ⋙ E₂.functor ≅ E₁.functor ⋙ Ah)
  (cB : B ⋙ E₃.functor ≅ E₂.functor ⋙ Bh) (cC : C ⋙ E₄.functor ≅ E₁.functor ⋙ Ch)
  (cD : D ⋙ E₃.functor ≅ E₄.functor ⋙ Dh) (e : A ⋙ B ≅ C ⋙ D)

/-- The components of `CupCap.transportSquareIso` at objects in the image of `E₁`. -/
theorem transportSquareIso_hom_app_functor (x : 𝒟₁) :
    (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).hom.app (E₁.functor.obj x) =
      Bh.map (cA.inv.app x) ≫ cB.inv.app (A.obj x) ≫ E₃.functor.map (e.hom.app x) ≫
        cD.hom.app (C.obj x) ≫ Dh.map (cC.hom.app x) := by
  have h := congrArg (fun t => NatTrans.app t x)
    ((E₁.symm.congrLeft (E := D₃)).fullyFaithfulFunctor.map_preimage
      ((Functor.associator _ _ _).symm.hom ≫ (Functor.isoWhiskerRight cA.symm Bh).hom ≫
        (Functor.associator _ _ _).hom ≫ (Functor.isoWhiskerLeft A cB.symm).hom ≫
        (Functor.associator _ _ _).symm.hom ≫ (Functor.isoWhiskerRight e E₃.functor).hom ≫
        (Functor.associator _ _ _).hom ≫ (Functor.isoWhiskerLeft C cD).hom ≫
        (Functor.associator _ _ _).symm.hom ≫ (Functor.isoWhiskerRight cC Dh).hom ≫
        (Functor.associator _ _ _).hom))
  refine h.trans ?_
  simp only [Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact (Category.id_comp _).trans (by simp)

variable {β : B ⟶ B} {α : C ⟶ C} {βh : Bh ⟶ Bh} {αh : Ch ⟶ Ch}

/-- **A 2-morphism identity passes along `CupCap.transportSquareIso`**: if `e` carries `β` on
`B` to `α` on `C`, and `βh`, `αh` are conjugate to `β`, `α` along the comparisons `cB`, `cC`,
then the transported square carries `βh` to `αh`. -/
theorem transportSquareIso_whisker
    (hβ : IsComparisonConj (Φ₁ := E₂.functor) (Φ₂ := E₃.functor) cB cB βh β)
    (hα : IsComparisonConj (Φ₁ := E₁.functor) (Φ₂ := E₄.functor) cC cC αh α)
    (he : Functor.whiskerLeft A β ≫ e.hom = e.hom ≫ Functor.whiskerRight α D) :
    Functor.whiskerLeft Ah βh ≫ (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).hom =
      (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).hom ≫ Functor.whiskerRight αh Dh := by
  apply (E₁.symm.congrLeft (E := D₃)).functor.map_injective
  ext x
  change βh.app (Ah.obj (E₁.functor.obj x)) ≫
      (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).hom.app (E₁.functor.obj x) =
    (transportSquareIso E₁ E₂ E₃ E₄ cA cB cC cD e).hom.app (E₁.functor.obj x) ≫
      Dh.map (αh.app (E₁.functor.obj x))
  rw [transportSquareIso_hom_app_functor]
  simp only [Category.assoc]
  have he' := congrArg (fun t => NatTrans.app t x) he
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at he'
  have hβ' : βh.app (E₂.functor.obj (A.obj x)) ≫ cB.inv.app (A.obj x) =
      cB.inv.app (A.obj x) ≫ E₃.functor.map (β.app (A.obj x)) := by
    rw [hβ (A.obj x)]; simp
  have hα' : E₄.functor.map (α.app x) ≫ cC.hom.app x = cC.hom.app x ≫ αh.app (E₁.functor.obj x) :=
    by rw [hα x]; simp
  have hcD := cD.hom.naturality (α.app x)
  simp only [Functor.comp_map] at hcD
  rw [← Category.assoc, ← βh.naturality, Category.assoc]
  erw [reassoc_of% hβ']
  rw [← E₃.functor.map_comp_assoc, he', E₃.functor.map_comp, Category.assoc,
    reassoc_of% hcD, ← Dh.map_comp, hα', Dh.map_comp]

end Transport

/-! ### The dots -/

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

/-- **`CupCap.moduleCapFIso` carries the dot to the dot** (Webster, arXiv:1309.3796v3,
Proposition 7.21): with the derived dots `derivedIndDotOfEq` on `𝔉⁺_i` and `𝔉_i`, the transport
of `CupCap.capFDerivedIso_dot`. Route hypotheses (tracked): those of `CupCap.moduleCapFIso`. -/
theorem moduleCapFIso_dot (h : ({i} : Multiset I) + ν = β)
    (hp : ({i} : Multiset I) + (ν + ν₀) = β + ν₀) :
    Functor.whiskerLeft (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L ν)
        (derivedIndDotOfEq (plusLabels Λ Λc j hj) hRq i hp) ≫
        (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp).hom =
      (moduleCapFIso hL hQ hκ hP hPL hfin hproj hRq h hp).hom ≫
        Functor.whiskerRight (derivedIndDotOfEq Λ hRq i h)
          (moduleCoevaluationFunctor k Q Λ Λc j hj ν₀ L β) := by
  subst h
  unfold moduleCapFIso
  refine transportSquareIso_whisker _ _ _ _ _ _ _ _ _ ?_ ?_
    (capFDerivedIso_dot ν i hL hQ hκ hP hPL hfin hproj C hRq)
  · unfold dgPlusFDot
    exact isComparisonConj_comparisonConj _ _ _ _
  · unfold dgBlackFDot
    exact isComparisonConj_comparisonConj _ _ _ _

end Categorification.Stendhal.CupCap
