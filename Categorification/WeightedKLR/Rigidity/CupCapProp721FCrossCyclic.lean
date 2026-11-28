/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Diagrams.CLQ.CyclicCross
import Categorification.WeightedKLR.Rigidity.CupCapProp721FDotCyclic
import Categorification.WeightedKLR.Rigidity.CupCapProp721TraceCyclicMatTwo
import Categorification.WeightedKLR.RedStrands.BlackRouqCrossingQ

/-!
# The crossing of the completed black action is cyclic for the composite adjunctions

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorems
4.28 and 4.31, as used in §7.3, proof of Proposition 7.21. The same-colour downward crossing of
Cautis–Lauda's `U_Q(g)` (arXiv:1111.1431v3, Definition 1.1, `r = 1`) is cyclic for the
biadjunction of its word (`CLQ.downcross_same_isCyclic`), that is, for the composite of the
biadjunctions of the two downward strands (`Presentation.isCyclic_biadj_comp`,
`Presentation.isCyclic_biadj_single`). The completed black action (`blackActionCompletedQ`) is a
strict pseudofunctor from the 1-cell dual; it carries composites of adjunctions to composites
(`Diagrams.BicatInterp.sp_mapAdjunction_comp_heq`, `Bicategory.Adjunction.ofCat_comp`). So the
completed black-action crossing (`crossNatQ`) is cyclic for the composites of the adjunctions
`blackCompletedAdjunctionQ` and `blackCompletedAdjunctionOpQ`
(`DoubleDiagram.blackCompleted_cross_isCyclicQ`). This is the hypothesis of
`KLR.Diagram.MatEnd.resIndTrace₂_cyclic` for the two-step trace of Theorem 4.31.

## Main results

* `RevBicat.adjunction_comp`: composites of adjunctions in the 1-cell dual.
* `CupCap.conjugate_cyclic_of_heq`: cyclicity transports along equal functors and adjunctions.
* `DoubleDiagram.downCrossTwoQ_isCyclic`: the crossing on the composite of two downward strands
  is cyclic for the composite biadjunction.
* `DoubleDiagram.blackCompleted_cross_isCyclicQ`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.RevBicat

open CategoryTheory Bicategory

variable {B : Type*} [Bicategory B] {x y z : B} {f : x ⟶ y} {g : y ⟶ x} {f' : y ⟶ z}
  {g' : z ⟶ y}

/-- **Composites of adjunctions in the 1-cell dual**: the adjunction of `RevBicat B` read from a
composite `A.comp A'` of `B` is the composite of those read from `A` and `A'`. -/
theorem adjunction_comp (A : f ⊣ g) (A' : f' ⊣ g') :
    RevBicat.adjunction (A.comp A') = (RevBicat.adjunction A).comp (RevBicat.adjunction A') := by
  apply Bicategory.Adjunction.ext
  · change Adjunction.compUnit A A' =
      Adjunction.compUnit (RevBicat.adjunction A) (RevBicat.adjunction A')
    rw [Diagrams.BicatInterp.compUnit_eq, Diagrams.BicatInterp.compUnit_eq]
    simp only [RevBicat.whiskerLeft_def, RevBicat.whiskerRight_def, RevBicat.associator_inv_def,
      RevBicat.associator_hom_def, RevBicat.leftUnitor_inv_def]
    change A.unit ≫ f ◁ (λ_ g).inv ≫ f ◁ A'.unit ▷ g ≫ (α_ f (f' ≫ g') g).inv ≫
        (α_ f f' g').inv ▷ g ≫ (α_ (f ≫ f') g' g).hom =
      A.unit ≫ (ρ_ f).inv ▷ g ≫ (f ◁ A'.unit) ▷ g ≫ (α_ f (f' ≫ g') g).hom ≫
        f ◁ (α_ f' g' g).hom ≫ (α_ f f' (g' ≫ g)).inv
    bicategory
  · change Adjunction.compCounit A A' =
      Adjunction.compCounit (RevBicat.adjunction A) (RevBicat.adjunction A')
    rw [Diagrams.BicatInterp.compCounit_eq, Diagrams.BicatInterp.compCounit_eq]
    simp only [RevBicat.whiskerLeft_def, RevBicat.whiskerRight_def, RevBicat.associator_inv_def,
      RevBicat.associator_hom_def, RevBicat.leftUnitor_hom_def]
    change _ = (α_ (g' ≫ g) f f').inv ≫ (α_ g' g f).hom ▷ f' ≫ (g' ◁ A.counit) ▷ f' ≫
      (ρ_ g').hom ▷ f' ≫ A'.counit
    bicategory

end Categorification.RevBicat

namespace Categorification.Stendhal.CupCap

open CategoryTheory

/-- **Cyclicity transports along equal functors and adjunctions**: if `θ` is cyclic for `A`
and `B` (the conjugate along `A` conjugated back along `B` is `θ`), and `A`, `B`, `θ` agree with
`A'`, `B'`, `θ'` along equalities of the functors, then `θ'` is cyclic for `A'` and `B'`. -/
theorem conjugate_cyclic_of_heq {C D : Type*} [Category C] [Category D] {L L' : C ⥤ D}
    {R R' : D ⥤ C} (hL : L = L') (hR : R = R') {A : L ⊣ R} {A' : L' ⊣ R'} {B : R ⊣ L}
    {B' : R' ⊣ L'} (hA : A ≍ A') (hB : B ≍ B') {θ : L ⟶ L} {θ' : L' ⟶ L'} (hθ : θ ≍ θ')
    (h : conjugateEquiv B B (conjugateEquiv A A θ) = θ) :
    conjugateEquiv B' B' (conjugateEquiv A' A' θ') = θ' := by
  subst hL hR
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hθ
  exact h

/-- The adjunction of functors read from adjunctions in `Cat` that agree along equalities of
1-morphisms. -/
theorem ofCat_heq {C D : Cat} {F F' : C ⟶ D} {G G' : D ⟶ C} (hF : F = F') (hG : G = G')
    {X : Bicategory.Adjunction F G} {Y : Bicategory.Adjunction F' G'} (h : X ≍ Y) :
    Adjunction.ofCat X ≍ Adjunction.ofCat Y := by
  subst hF hG
  obtain rfl := eq_of_heq h
  rfl

/-- A natural transformation framed by `eqToHom` of equalities of functors agrees with the
transformation up to `HEq`. -/
theorem eqToHom_conj_heq {C D : Type*} [Category C] [Category D] {L L' : C ⥤ D} (e : L = L')
    (θ : L ⟶ L) : θ ≍ (eqToHom e.symm ≫ θ ≫ eqToHom e : L' ⟶ L') := by
  subst e
  simp

/-- A natural transformation of `Cat`, framed by `eqToHom` of an equality of 1-morphisms,
agrees with its underlying transformation up to `HEq`. -/
theorem toNatTrans_eqToHom_conj_heq {C D : Cat} {F G : C ⟶ D} (e : F = G) (η : F ⟶ F) :
    η.toNatTrans ≍ (eqToHom e.symm ≫ η ≫ eqToHom e).toNatTrans := by
  subst e
  simp

end Categorification.Stendhal.CupCap

namespace Categorification.Stendhal.DoubleDiagram

open CategoryTheory Bicategory CategoryTheory.Idempotents QuantumGroup QuantumGroup.UDot
  StringDiagrams KLR TwoRep KL3.Diagram Diagrams.BicatInterp

universe w u v

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I} {X Y : Type v}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y}
  {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}} {k : Type w} [CommRing k]
  {sc : KL3.Diagram.CL.CLScalars C k}

/-- The biadjunction of the word `F_i F_i` read as the composite of the biadjunctions of the
two downward strands: the identity is cyclic from the biadjunction of the word to it. -/
theorem isCyclic_biadj_downStrandTwoQ (i : I) {μ ν ν₂ : X} (h₁ : wt RD μ [(false, i)] = ν)
    (h₂ : wt RD ν [(false, i)] = ν₂) :
    Biadjunction.IsCyclic
      (Presentation.biadj (CLQ.biadjColour RD k sc)
        (downStrandHomQ (k := k) (sc := sc) i h₂ ≫ downStrandHomQ i h₁))
      ((CLQ.biadjColour RD k sc (downStrandHomQ i h₂) ⟨dn i, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl)) (𝟙 _) := by
  have e := Presentation.isCyclic_biadj_comp_symm (CLQ.biadjColour RD k sc)
    (downStrandHomQ (k := k) (sc := sc) i h₂) (downStrandHomQ i h₁)
  have s₂ := Presentation.isCyclic_biadj_single (CLQ.biadjColour RD k sc)
    (downStrandHomQ (k := k) (sc := sc) i h₂) ⟨dn i, ν⟩ rfl
  have s₁ := Presentation.isCyclic_biadj_single (CLQ.biadjColour RD k sc)
    (downStrandHomQ (k := k) (sc := sc) i h₁) ⟨dn i, μ⟩ rfl
  simpa using e.comp (s₂.hcomp s₁)

/-- **The crossing of two downward strands is cyclic** for the composite of the biadjunctions
of the strands (Cautis–Lauda, arXiv:1111.1431v3, Definition 1.1, `eq_cyclic_cross-gen`, with
`CLQ.downcross_same_isCyclic`). -/
theorem dnCrossCellQ_isCyclic (i : I) {μ ν ν₂ : X} (h₁ : wt RD μ [(false, i)] = ν)
    (h₂ : wt RD ν [(false, i)] = ν₂) :
    Biadjunction.IsCyclic
      ((CLQ.biadjColour RD k sc (downStrandHomQ i h₂) ⟨dn i, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl))
      ((CLQ.biadjColour RD k sc (downStrandHomQ i h₂) ⟨dn i, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl))
      (dnCrossCellQ k sc i h₁ h₂ : downStrandHomQ (k := k) (sc := sc) i h₂ ≫
        downStrandHomQ i h₁ ⟶ _) := by
  have e := isCyclic_biadj_downStrandTwoQ (k := k) (sc := sc) i h₁ h₂
  subst h₁ h₂
  have hg := genValid_downcross RD i i μ
  have hc : Biadjunction.IsCyclic
      (Presentation.biadj (CLQ.biadjColour RD k sc)
        (downStrandHomQ (k := k) (sc := sc) i
            (rfl : wt RD (wt RD μ [(false, i)]) [(false, i)] = _) ≫
          downStrandHomQ i (rfl : wt RD μ [(false, i)] = _)))
      (Presentation.biadj (CLQ.biadjColour RD k sc)
        (downStrandHomQ (k := k) (sc := sc) i
            (rfl : wt RD (wt RD μ [(false, i)]) [(false, i)] = _) ≫
          downStrandHomQ i (rfl : wt RD μ [(false, i)] = _)))
      ((CLQ.pres RD k sc).gen2 _ hg) :=
    CLQ.downcross_same_isCyclic RD k sc i μ hg
  have he : (dnCrossCellQ k sc i (rfl : wt RD μ [(false, i)] = _)
      (rfl : wt RD (wt RD μ [(false, i)]) [(false, i)] = _) :
        downStrandHomQ (k := k) (sc := sc) i
          (rfl : wt RD (wt RD μ [(false, i)]) [(false, i)] = _) ≫
          downStrandHomQ i (rfl : wt RD μ [(false, i)] = _) ⟶ _) =
      (CLQ.pres RD k sc).gen2 _ hg := by
    refine (Stendhal.DoubleDiagram.eqToHom_conj_self (D := (CLQ.pres RD k sc).Presented) _
      (dnCrossQ i μ)).trans ?_
    exact (CLQ.pres RD k sc).diag_eq_of_layers_eq rfl
  rw [he]
  simpa using (e.inv.comp hc).comp e

variable (P : Presentation (signature RD (fun r => (Λ r).val)) k)
  (hP : ∀ r : (CLQ.pres RD k sc).Rel,
    P.lin (blackMirrorLinear RD (fun r => (Λ r).val) ((CLQ.pres RD k sc).rel r)) = 0)

section Two

variable (i : I) {μ ν ν₂ : X} (h₁ : wt RD μ [(false, i)] = ν) (h₁' : wt RD ν [(true, i)] = μ)
  (h₂ : wt RD ν [(false, i)] = ν₂) (h₂' : wt RD ν₂ [(true, i)] = ν)

/-- The image of the composite adjunction `F_i F_i ⊣ E_i E_i` of `U_Q(g)` is the composite of
the completed adjunctions `blackCompletedAdjunctionQ`. -/
theorem ofCat_mapAdjunction_downTwoQ :
    Adjunction.ofCat ((blackActionCompletedQ sc P hP).mapAdjunction
      (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ i h₂) ⟨dn i, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl)).right)) ≍
      (blackCompletedAdjunctionQ P hP i h₁ h₁').comp (blackCompletedAdjunctionQ P hP i h₂ h₂') := by
  rw [Biadjunction.comp_right, RevBicat.adjunction_comp]
  refine (Stendhal.CupCap.ofCat_heq
    ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc i h₁)
      (downStrandRevQ k sc i h₂))
    ((blackActionCompletedQ sc P hP).map_comp (downStrandDualRevQ k sc i h₂)
      (downStrandDualRevQ k sc i h₁))
    (sp_mapAdjunction_comp_heq (blackActionCompletedQ sc P hP) _ _)).trans ?_
  rw [Adjunction.ofCat_comp]
  rfl

/-- The image of the composite adjunction `E_i E_i ⊣ F_i F_i` of `U_Q(g)` is the composite of
the completed adjunctions `blackCompletedAdjunctionOpQ`. -/
theorem ofCat_mapAdjunction_downTwoOpQ :
    Adjunction.ofCat ((blackActionCompletedQ sc P hP).mapAdjunction
      (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ i h₂) ⟨dn i, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl)).left)) ≍
      (blackCompletedAdjunctionOpQ P hP i h₂ h₂').comp
        (blackCompletedAdjunctionOpQ P hP i h₁ h₁') := by
  rw [Biadjunction.comp_left, RevBicat.adjunction_comp]
  refine (Stendhal.CupCap.ofCat_heq
    ((blackActionCompletedQ sc P hP).map_comp (downStrandDualRevQ k sc i h₂)
      (downStrandDualRevQ k sc i h₁))
    ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc i h₁)
      (downStrandRevQ k sc i h₂))
    (sp_mapAdjunction_comp_heq (blackActionCompletedQ sc P hP) _ _)).trans ?_
  rw [Adjunction.ofCat_comp]
  rfl

end Two

variable (i : I) (ν : Multiset I)

local notation "νᵢ" => (Singleton.singleton i : Multiset I) + ν

/-- **The completed black-action crossing is cyclic for the composite adjunctions**
(Webster, arXiv:1309.3796v3, Theorems 4.28 and 4.31): the conjugate of the completion of
`crossNatQ` along `Fᵢ Fᵢ ⊣ Eᵢ Eᵢ` (the composite of `blackCompletedAdjunctionQ`), conjugated
back along `Eᵢ Eᵢ ⊣ Fᵢ Fᵢ` (the composite of `blackCompletedAdjunctionOpQ`), is the completion of
`crossNatQ` again. -/
theorem blackCompleted_cross_isCyclicQ :
    conjugateEquiv
        ((blackCompletedAdjunctionOpQ P hP i (wt_downRightWeight (Λ := Λ) i (νᵢ))
            (wt_upDownRightWeight (Λ := Λ) i (νᵢ))).comp
          (blackCompletedAdjunctionOpQ P hP i (wt_downRightWeight (Λ := Λ) i ν)
            (wt_upDownRightWeight (Λ := Λ) i ν)))
        ((blackCompletedAdjunctionOpQ P hP i (wt_downRightWeight (Λ := Λ) i (νᵢ))
            (wt_upDownRightWeight (Λ := Λ) i (νᵢ))).comp
          (blackCompletedAdjunctionOpQ P hP i (wt_downRightWeight (Λ := Λ) i ν)
            (wt_upDownRightWeight (Λ := Λ) i ν)))
        (conjugateEquiv
          ((blackCompletedAdjunctionQ P hP i (wt_downRightWeight (Λ := Λ) i ν)
              (wt_upDownRightWeight (Λ := Λ) i ν)).comp
            (blackCompletedAdjunctionQ P hP i (wt_downRightWeight (Λ := Λ) i (νᵢ))
              (wt_upDownRightWeight (Λ := Λ) i (νᵢ))))
          ((blackCompletedAdjunctionQ P hP i (wt_downRightWeight (Λ := Λ) i ν)
              (wt_upDownRightWeight (Λ := Λ) i ν)).comp
            (blackCompletedAdjunctionQ P hP i (wt_downRightWeight (Λ := Λ) i (νᵢ))
              (wt_upDownRightWeight (Λ := Λ) i (νᵢ))))
          (completionMap₂ (crossNatQ P hP i ν))) =
      completionMap₂ (crossNatQ P hP i ν) := by
  have hc := Stendhal.CupCap.isCyclic_map_ofCat (blackActionCompletedQ sc P hP)
    (RevBicat.adjunction ((CLQ.biadjColour RD k sc
        (downStrandHomQ i (wt_downRightWeight (Λ := Λ) i (νᵢ))) ⟨dn i, _⟩ rfl).comp
      (CLQ.biadjColour RD k sc
        (downStrandHomQ i (wt_downRightWeight (Λ := Λ) i ν)) ⟨dn i, _⟩ rfl)).right)
    (RevBicat.adjunction ((CLQ.biadjColour RD k sc
        (downStrandHomQ i (wt_downRightWeight (Λ := Λ) i (νᵢ))) ⟨dn i, _⟩ rfl).comp
      (CLQ.biadjColour RD k sc
        (downStrandHomQ i (wt_downRightWeight (Λ := Λ) i ν)) ⟨dn i, _⟩ rfl)).left)
    (dnCrossCellQ k sc i (wt_downRightWeight (Λ := Λ) i ν)
      (wt_downRightWeight (Λ := Λ) i (νᵢ)))
    (Stendhal.CupCap.isCyclic_rev_of_biadjunction _ _ (dnCrossCellQ_isCyclic i _ _))
  have key := Stendhal.CupCap.conjugate_cyclic_of_heq
    (congrArg Cat.Hom.toFunctor ((blackActionCompletedQ sc P hP).map_comp
      (downStrandRevQ k sc i (wt_downRightWeight (Λ := Λ) i ν))
      (downStrandRevQ k sc i (wt_downRightWeight (Λ := Λ) i (νᵢ)))))
    (congrArg Cat.Hom.toFunctor ((blackActionCompletedQ sc P hP).map_comp
      (downStrandDualRevQ k sc i (wt_downRightWeight (Λ := Λ) i (νᵢ)))
      (downStrandDualRevQ k sc i (wt_downRightWeight (Λ := Λ) i ν))))
    (ofCat_mapAdjunction_downTwoQ P hP i _ (wt_upDownRightWeight (Λ := Λ) i ν) _
      (wt_upDownRightWeight (Λ := Λ) i (νᵢ)))
    (ofCat_mapAdjunction_downTwoOpQ P hP i _ (wt_upDownRightWeight (Λ := Λ) i ν) _
      (wt_upDownRightWeight (Λ := Λ) i (νᵢ)))
    ((Stendhal.CupCap.toNatTrans_eqToHom_conj_heq ((blackActionCompletedQ sc P hP).map_comp
      (downStrandRevQ k sc i (wt_downRightWeight (Λ := Λ) i ν))
      (downStrandRevQ k sc i (wt_downRightWeight (Λ := Λ) i (νᵢ)))) _).trans
      (heq_of_eq (toNatTrans_blackCompletedCrossQ P hP i ν))) hc
  exact key

end Categorification.Stendhal.DoubleDiagram
