/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Diagrams.CLQ.CyclicCrossMixed
import Categorification.WeightedKLR.Rigidity.CupCapProp721FCrossCyclic

/-!
# The mixed crossing of the completed black action and the composite adjunctions

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorems
4.28 and 4.31, as used in §7.3, proof of Proposition 7.21, for the crossing of two strands of
different colours. In Cautis–Lauda's `U_Q(g)` (arXiv:1111.1431v3, Definition 1.1, `r = 1`) the
right mate of the downward crossing `F_j F_i ⟶ F_i F_j` is `t_{ij} t_{ji}^{-1}` times its left
mate (`CLQ.downcross_rightMate_eq_smul_leftMate`), for the biadjunction of its words, hence for
the composites of the biadjunctions of the downward strands
(`DoubleDiagram.dnMixedCrossCellQ_rightMate_eq_smul`).

In the 1-cell dual the conjugate along the images of the right adjunctions, conjugated back
along the images of the left adjunctions, is the inverse right mate of the left mate
(`CupCap.conjugate_conjugate_rev`), so it multiplies the mixed crossing by `t_{ji} t_{ij}^{-1}`
(`CupCap.conjugate_conjugate_rev_of_eq_smul`); a strict pseudofunctor to `Cat` carries this to
the image natural transformations (`CupCap.conjugate_conjugate_map_ofCat`). For `i = j` the
scalar is `1`, the cyclicity used for the same-colour crossing.

## Main results

* `Biadjunction.rightMate_eq_smul_of_isCyclic_id`: a scalar relation between the two mates
  transfers along cyclic identities.
* `DoubleDiagram.dnMixedCrossCellQ`, `DoubleDiagram.dnMixedCrossCellQ_rightMate_eq_smul`.
* `CupCap.conjugate_conjugate_rev`, `CupCap.conjugate_conjugate_rev_of_eq_smul`,
  `CupCap.conjugate_conjugate_map_ofCat`.
* `DoubleDiagram.mixedCrossNatQ`: the black-action mixed crossing `F_b ⋙ F_a ⟶ F_a ⋙ F_b`;
  `DoubleDiagram.toNatTrans_blackCompletedMixedCrossQ` and
  `DoubleDiagram.toNatTrans_blackCompletedMixedCrossSmulQ` identify the images of the crossing
  and of its multiples under the completed black action.
* `DoubleDiagram.blackCompleted_mixedCross_conjugateQ`: the double conjugate of the completed
  mixed crossing along the composite completed adjunctions is `t_{ab} t_{ba}^{-1}` times it.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StringDiagrams.Biadjunction

open CategoryTheory Bicategory

variable {R : Type*} [Semiring R] {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear R (a ⟶ b)] {a b : B} {f f' : a ⟶ b} {g₁ g₂ g₁' g₂' : b ⟶ a}

/-- **A scalar relation between the two mates transfers along cyclic identities**: if the
identities of `f` and `f'` are cyclic from `P₂` to `P₁` and from `P₁'` to `P₂'`, and the right
mate of `α` for `P₁`, `P₁'` is `r` times its left mate, then the same holds for `P₂`, `P₂'`. -/
theorem rightMate_eq_smul_of_isCyclic_id {P₁ : f ⊣⊢ g₁} {P₂ : f ⊣⊢ g₂} {P₁' : f' ⊣⊢ g₁'}
    {P₂' : f' ⊣⊢ g₂'} (e : IsCyclic P₂ P₁ (𝟙 f)) (e' : IsCyclic P₁' P₂' (𝟙 f')) (α : f ⟶ f')
    (r : R) (h : rightMate P₁ P₁' α = r • leftMate P₁ P₁' α) :
    rightMate P₂ P₂' α = r • leftMate P₂ P₂' α := by
  have hα : α = 𝟙 f ≫ α ≫ 𝟙 f' := by simp
  rw [hα, rightMate_comp P₂ P₁ P₂', rightMate_comp P₁ P₁' P₂', leftMate_comp P₂ P₁ P₂',
    leftMate_comp P₁ P₁' P₂', h, e.eq, e'.eq, Linear.comp_smul, Linear.smul_comp]

end StringDiagrams.Biadjunction

namespace Categorification.Stendhal.CupCap

open CategoryTheory CategoryTheory.Bicategory Categorification.Diagrams.BicatInterp StringDiagrams

section Rev

variable {B : Type*} [Bicategory B] {x y : B} {f f' : x ⟶ y} {g g' : y ⟶ x}

/-- **The double conjugate in the 1-cell dual**: for biadjunctions `P : f ⊣⊢ g`,
`P' : f' ⊣⊢ g'` and `α : f ⟶ f'`, the conjugate along the adjunctions of `RevBicat B` read from
`P'.right`, `P.right`, conjugated back along those read from `P.left`, `P'.left`, is the inverse
right mate of the left mate of `α`. -/
theorem conjugate_conjugate_rev (P : f ⊣⊢ g) (P' : f' ⊣⊢ g') (α : f ⟶ f') :
    conjugateEquiv (B := RevBicat B) (RevBicat.adjunction P.left) (RevBicat.adjunction P'.left)
        (conjugateEquiv (B := RevBicat B) (RevBicat.adjunction P'.right)
          (RevBicat.adjunction P.right) α) =
      (Biadjunction.rightMate P P').symm (Biadjunction.leftMate P P' α) := by
  rw [conjugateEquiv_revAdjunction, conjugateEquiv_revAdjunction]
  rfl

variable {R : Type*} [CommRing R] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear R (a ⟶ b)] [LocallyLinear R B]

/-- **The double conjugate in the 1-cell dual multiplies by the inverse scalar**: if the right
mate of `α` is `r` times its left mate and `r' r = 1`, the double conjugate of
`CupCap.conjugate_conjugate_rev` is `r' • α`. -/
theorem conjugate_conjugate_rev_of_eq_smul (P : f ⊣⊢ g) (P' : f' ⊣⊢ g') (α : f ⟶ f')
    (r r' : R) (hr : r' * r = 1)
    (h : Biadjunction.rightMate P P' α = r • Biadjunction.leftMate P P' α) :
    conjugateEquiv (B := RevBicat B) (RevBicat.adjunction P.left) (RevBicat.adjunction P'.left)
        (conjugateEquiv (B := RevBicat B) (RevBicat.adjunction P'.right)
          (RevBicat.adjunction P.right) α) = r' • α := by
  rw [conjugate_conjugate_rev, Equiv.symm_apply_eq, Biadjunction.rightMate_smul, h, smul_smul,
    hr, one_smul]

end Rev

section Map

universe w₃ w₄ v₃ v u

variable {B : Type w₃} [Bicategory.{w₄, v₃} B] (Φ : StrictPseudofunctor B Cat.{v, u})

/-- **A strict pseudofunctor commutes with double conjugates**: the double conjugate of the
image natural transformation of `α` along the image adjunctions is the image of the double
conjugate of `α`. -/
theorem conjugate_conjugate_map_ofCat {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (A₁ : l₁ ⊣ r₁) (A₂ : l₂ ⊣ r₂) (B₁ : r₁ ⊣ l₁) (B₂ : r₂ ⊣ l₂) (α : l₂ ⟶ l₁) :
    CategoryTheory.conjugateEquiv (Adjunction.ofCat (Φ.mapAdjunction B₂))
        (Adjunction.ofCat (Φ.mapAdjunction B₁))
        (CategoryTheory.conjugateEquiv (Adjunction.ofCat (Φ.mapAdjunction A₁))
          (Adjunction.ofCat (Φ.mapAdjunction A₂)) (Φ.map₂ α).toNatTrans) =
      (Φ.map₂ (conjugateEquiv B₂ B₁ (conjugateEquiv A₁ A₂ α))).toNatTrans := by
  rw [← Bicategory.toNatTrans_conjugateEquiv, ← Bicategory.toNatTrans_conjugateEquiv,
    ← map₂_conjugateEquiv, ← map₂_conjugateEquiv]

end Map

/-- A natural transformation of `Cat`, framed by `eqToHom` of equalities of its source and
target, agrees with its underlying transformation up to `HEq`. -/
theorem toNatTrans_eqToHom_conj_heq' {C D : Cat} {F F' G G' : C ⟶ D} (e : F = F') (e' : G = G')
    (η : F ⟶ G) : η.toNatTrans ≍ (eqToHom e.symm ≫ η ≫ eqToHom e').toNatTrans := by
  subst e e'
  simp

/-- **Double conjugates transport along equal functors and adjunctions**: if the double
conjugate of `θ` along `A₁`, `A₂`, then `B₂`, `B₁` is `θ'`, and all data agree up to `HEq` with
primed data along equalities of the functors, the same holds for the primed data. -/
theorem conjugate_conjugate_of_heq {C D : Type*} [Category C] [Category D]
    {L₁ L₁' L₂ L₂' : C ⥤ D} {R₁ R₁' R₂ R₂' : D ⥤ C} (hL₁ : L₁ = L₁') (hL₂ : L₂ = L₂')
    (hR₁ : R₁ = R₁') (hR₂ : R₂ = R₂') {A₁ : L₁ ⊣ R₁} {A₁' : L₁' ⊣ R₁'} {A₂ : L₂ ⊣ R₂}
    {A₂' : L₂' ⊣ R₂'} {B₁ : R₁ ⊣ L₁} {B₁' : R₁' ⊣ L₁'} {B₂ : R₂ ⊣ L₂} {B₂' : R₂' ⊣ L₂'}
    (hA₁ : A₁ ≍ A₁') (hA₂ : A₂ ≍ A₂') (hB₁ : B₁ ≍ B₁') (hB₂ : B₂ ≍ B₂')
    {θ θ₁ : L₂ ⟶ L₁} {θ' θ₁' : L₂' ⟶ L₁'} (hθ : θ ≍ θ') (hθ₁ : θ₁ ≍ θ₁')
    (h : conjugateEquiv B₂ B₁ (conjugateEquiv A₁ A₂ θ) = θ₁) :
    conjugateEquiv B₂' B₁' (conjugateEquiv A₁' A₂' θ') = θ₁' := by
  subst hL₁ hL₂ hR₁ hR₂
  obtain rfl := eq_of_heq hA₁
  obtain rfl := eq_of_heq hA₂
  obtain rfl := eq_of_heq hB₁
  obtain rfl := eq_of_heq hB₂
  obtain rfl := eq_of_heq hθ
  obtain rfl := eq_of_heq hθ₁
  exact h

end Categorification.Stendhal.CupCap

namespace Categorification.Stendhal.DoubleDiagram

open CategoryTheory Bicategory CategoryTheory.Idempotents QuantumGroup QuantumGroup.UDot
  StringDiagrams KLR TwoRep KL3.Diagram Diagrams.BicatInterp

universe w u v

variable {I : Type u} {C : CartanDatum I} {X Y : Type v}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y} {k : Type w} [CommRing k]
  {sc : KL3.Diagram.CL.CLScalars C k} {ℓ : ℕ} {Λ : Fin ℓ → {x : X // ∀ i, 0 ≤ RD.pair (RD.iY i) x}}

/-- Conjugating by `eqToHom` of two loops. -/
theorem eqToHom_conj_loops {D : Type*} [Category D] {a b : D} (e₁ : a = a) (e₂ : b = b)
    (x : a ⟶ b) : eqToHom e₁ ≫ x ≫ eqToHom e₂.symm = x := by
  simp

/-- The biadjunction of the word `F_b F_a` read as the composite of the biadjunctions of the two
downward strands: the identity is cyclic from the biadjunction of the word to it. -/
theorem isCyclic_biadj_downStrandTwoMixedQ (a b : I) {μ ν ν₂ : X}
    (h₁ : wt RD μ [(false, a)] = ν) (h₂ : wt RD ν [(false, b)] = ν₂) :
    Biadjunction.IsCyclic
      (Presentation.biadj (CLQ.biadjColour RD k sc)
        (downStrandHomQ (k := k) (sc := sc) b h₂ ≫ downStrandHomQ a h₁))
      ((CLQ.biadjColour RD k sc (downStrandHomQ b h₂) ⟨dn b, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ a h₁) ⟨dn a, μ⟩ rfl)) (𝟙 _) := by
  have e := Presentation.isCyclic_biadj_comp_symm (CLQ.biadjColour RD k sc)
    (downStrandHomQ (k := k) (sc := sc) b h₂) (downStrandHomQ a h₁)
  have s₂ := Presentation.isCyclic_biadj_single (CLQ.biadjColour RD k sc)
    (downStrandHomQ (k := k) (sc := sc) b h₂) ⟨dn b, ν⟩ rfl
  have s₁ := Presentation.isCyclic_biadj_single (CLQ.biadjColour RD k sc)
    (downStrandHomQ (k := k) (sc := sc) a h₁) ⟨dn a, μ⟩ rfl
  simpa using e.comp (s₂.hcomp s₁)

variable (k sc) (j i : I)

/-- **The crossing of two downward strands of colours `j`, `i`**, `F_j F_i ⟶ F_i F_j`, as a
2-morphism of the 1-cell dual of `U_Q(g)`. -/
def dnMixedCrossCellQ {μ ν₁ ν₂ ν : X} (h₁ : wt RD μ [(false, i)] = ν₁)
    (h₂ : wt RD ν₁ [(false, j)] = ν) (h₁' : wt RD μ [(false, j)] = ν₂)
    (h₂' : wt RD ν₂ [(false, i)] = ν) :
    downStrandRevQ k sc i h₁ ≫ downStrandRevQ k sc j h₂ ⟶
      downStrandRevQ k sc j h₁' ≫ downStrandRevQ k sc i h₂' :=
  ofTrQ (f := downStrandHomQ (k := k) (sc := sc) j h₂ ≫ downStrandHomQ (k := k) (sc := sc) i h₁)
    (g := downStrandHomQ (k := k) (sc := sc) i h₂' ≫ downStrandHomQ (k := k) (sc := sc) j h₁')
    ((CLQ.pres RD k sc).diag (KL3.Diagram.downCross RD j i μ))

theorem homTrQ_dnMixedCrossCellQ {μ ν₁ ν₂ ν : X} (h₁ : wt RD μ [(false, i)] = ν₁)
    (h₂ : wt RD ν₁ [(false, j)] = ν) (h₁' : wt RD μ [(false, j)] = ν₂)
    (h₂' : wt RD ν₂ [(false, i)] = ν) :
    homTrQ (dnMixedCrossCellQ k sc j i h₁ h₂ h₁' h₂') =
      (CLQ.pres RD k sc).diag (KL3.Diagram.downCross RD j i μ) :=
  homTrQ_ofTrQ _

/-- A scalar multiple `r` of the crossing of two downward strands of colours `j`, `i`, as a
2-morphism of the 1-cell dual of `U_Q(g)`. -/
def dnMixedCrossCellSmulQ (r : k) {μ ν₁ ν₂ ν : X} (h₁ : wt RD μ [(false, i)] = ν₁)
    (h₂ : wt RD ν₁ [(false, j)] = ν) (h₁' : wt RD μ [(false, j)] = ν₂)
    (h₂' : wt RD ν₂ [(false, i)] = ν) :
    downStrandRevQ k sc i h₁ ≫ downStrandRevQ k sc j h₂ ⟶
      downStrandRevQ k sc j h₁' ≫ downStrandRevQ k sc i h₂' :=
  ofTrQ (f := downStrandHomQ (k := k) (sc := sc) j h₂ ≫ downStrandHomQ (k := k) (sc := sc) i h₁)
    (g := downStrandHomQ (k := k) (sc := sc) i h₂' ≫ downStrandHomQ (k := k) (sc := sc) j h₁')
    (r • (CLQ.pres RD k sc).diag (KL3.Diagram.downCross RD j i μ))

theorem homTrQ_dnMixedCrossCellSmulQ (r : k) {μ ν₁ ν₂ ν : X} (h₁ : wt RD μ [(false, i)] = ν₁)
    (h₂ : wt RD ν₁ [(false, j)] = ν) (h₁' : wt RD μ [(false, j)] = ν₂)
    (h₂' : wt RD ν₂ [(false, i)] = ν) :
    homTrQ (dnMixedCrossCellSmulQ k sc j i r h₁ h₂ h₁' h₂') =
      r • (CLQ.pres RD k sc).diag (KL3.Diagram.downCross RD j i μ) :=
  homTrQ_ofTrQ _

/-- The scaled crossing is the scalar multiple of the crossing, in `U_Q(g)`. -/
theorem dnMixedCrossCellSmulQ_eq (r : k) {μ ν₁ ν₂ ν : X} (h₁ : wt RD μ [(false, i)] = ν₁)
    (h₂ : wt RD ν₁ [(false, j)] = ν) (h₁' : wt RD μ [(false, j)] = ν₂)
    (h₂' : wt RD ν₂ [(false, i)] = ν) :
    (dnMixedCrossCellSmulQ k sc j i r h₁ h₂ h₁' h₂' : downStrandHomQ (k := k) (sc := sc) j h₂ ≫
        downStrandHomQ i h₁ ⟶ downStrandHomQ i h₂' ≫ downStrandHomQ j h₁') =
      @HSMul.hSMul k (downStrandHomQ (k := k) (sc := sc) j h₂ ≫ downStrandHomQ i h₁ ⟶
        downStrandHomQ i h₂' ≫ downStrandHomQ j h₁') _ instHSMul r
        (dnMixedCrossCellQ k sc j i h₁ h₂ h₁' h₂') := by
  simp only [dnMixedCrossCellSmulQ, dnMixedCrossCellQ, ofTrQ, Linear.smul_comp, Linear.comp_smul]

/-- **The right mate of the mixed downward crossing is `t_{ij} t_{ji}^{-1}` times its left
mate**, for the composites of the biadjunctions of the downward strands (Cautis–Lauda,
arXiv:1111.1431v3, Definition 1.1, `eq_almost_cyclic`, with
`CLQ.downcross_rightMate_eq_smul_leftMate`). -/
theorem dnMixedCrossCellQ_rightMate_eq_smul {μ ν₁ ν₂ ν : X} (h₁ : wt RD μ [(false, i)] = ν₁)
    (h₂ : wt RD ν₁ [(false, j)] = ν) (h₁' : wt RD μ [(false, j)] = ν₂)
    (h₂' : wt RD ν₂ [(false, i)] = ν) :
    Biadjunction.rightMate
        ((CLQ.biadjColour RD k sc (downStrandHomQ j h₂) ⟨dn j, ν₁⟩ rfl).comp
          (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl))
        ((CLQ.biadjColour RD k sc (downStrandHomQ i h₂') ⟨dn i, ν₂⟩ rfl).comp
          (CLQ.biadjColour RD k sc (downStrandHomQ j h₁') ⟨dn j, μ⟩ rfl))
        (dnMixedCrossCellQ k sc j i h₁ h₂ h₁' h₂' : downStrandHomQ (k := k) (sc := sc) j h₂ ≫
          downStrandHomQ i h₁ ⟶ _) =
      CLQ.mixedRatio sc j i • Biadjunction.leftMate
        ((CLQ.biadjColour RD k sc (downStrandHomQ j h₂) ⟨dn j, ν₁⟩ rfl).comp
          (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl))
        ((CLQ.biadjColour RD k sc (downStrandHomQ i h₂') ⟨dn i, ν₂⟩ rfl).comp
          (CLQ.biadjColour RD k sc (downStrandHomQ j h₁') ⟨dn j, μ⟩ rfl))
        (dnMixedCrossCellQ k sc j i h₁ h₂ h₁' h₂' : downStrandHomQ (k := k) (sc := sc) j h₂ ≫
          downStrandHomQ i h₁ ⟶ _) := by
  have e₁ : Biadjunction.IsCyclic
      ((CLQ.biadjColour RD k sc (downStrandHomQ j h₂) ⟨dn j, ν₁⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ i h₁) ⟨dn i, μ⟩ rfl))
      (Presentation.biadj (CLQ.biadjColour RD k sc)
        (downStrandHomQ (k := k) (sc := sc) j h₂ ≫ downStrandHomQ i h₁)) (𝟙 _) := by
    simpa using (isCyclic_biadj_downStrandTwoMixedQ (k := k) (sc := sc) i j h₁ h₂).inv
  have e₂ := isCyclic_biadj_downStrandTwoMixedQ (k := k) (sc := sc) j i h₁' h₂'
  subst h₁ h₂ h₁'
  have hg := genValid_downcross RD j i μ
  have hc := CLQ.downcross_rightMate_eq_smul_leftMate RD k sc j i μ hg
  have he : (dnMixedCrossCellQ k sc j i (rfl : wt RD μ [(false, i)] = _)
      (rfl : wt RD (wt RD μ [(false, i)]) [(false, j)] = _) (rfl : wt RD μ [(false, j)] = _) h₂' :
        downStrandHomQ (k := k) (sc := sc) j
            (rfl : wt RD (wt RD μ [(false, i)]) [(false, j)] = _) ≫
          downStrandHomQ i (rfl : wt RD μ [(false, i)] = _) ⟶ _) =
      (CLQ.pres RD k sc).gen2 _ hg := by
    rw [show (CLQ.pres RD k sc).gen2 _ hg =
          (CLQ.pres RD k sc).diag (Presentation.genDiag _ hg) from rfl,
      (CLQ.pres RD k sc).diag_eq_of_layers_eq' (Presentation.genDiag _ hg)
        (KL3.Diagram.downCross RD j i μ)
        (homObj_eqQ (downStrandHomQ (k := k) (sc := sc) j
            (rfl : wt RD (wt RD μ [(false, i)]) [(false, j)] = _) ≫
          downStrandHomQ i (rfl : wt RD μ [(false, i)] = _)))
        (homObj_eqQ (downStrandHomQ (k := k) (sc := sc) i h₂' ≫
          downStrandHomQ j (rfl : wt RD μ [(false, j)] = _))) rfl]
    rfl
  rw [he]
  exact Biadjunction.rightMate_eq_smul_of_isCyclic_id e₁ e₂ _ _ hc

variable (P : Presentation (signature RD (fun r => (Λ r).val)) k)
  (hP : ∀ r : (CLQ.pres RD k sc).Rel,
    P.lin (blackMirrorLinear RD (fun r => (Λ r).val) ((CLQ.pres RD k sc).rel r)) = 0)

section Two

variable {k sc} (a b : I) {μ ν ν₂ : X} (h₁ : wt RD μ [(false, a)] = ν)
  (h₁' : wt RD ν [(true, a)] = μ) (h₂ : wt RD ν [(false, b)] = ν₂)
  (h₂' : wt RD ν₂ [(true, b)] = ν)

/-- The image of the composite adjunction `F_b F_a ⊣ E_a E_b` of `U_Q(g)` is the composite of
the completed adjunctions `blackCompletedAdjunctionQ`. -/
theorem ofCat_mapAdjunction_downTwoMixedQ :
    Adjunction.ofCat ((blackActionCompletedQ sc P hP).mapAdjunction
      (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ b h₂) ⟨dn b, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ a h₁) ⟨dn a, μ⟩ rfl)).right)) ≍
      (blackCompletedAdjunctionQ P hP a h₁ h₁').comp
        (blackCompletedAdjunctionQ P hP b h₂ h₂') := by
  rw [Biadjunction.comp_right, RevBicat.adjunction_comp]
  refine (Stendhal.CupCap.ofCat_heq
    ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc a h₁)
      (downStrandRevQ k sc b h₂))
    ((blackActionCompletedQ sc P hP).map_comp (downStrandDualRevQ k sc b h₂)
      (downStrandDualRevQ k sc a h₁))
    (sp_mapAdjunction_comp_heq (blackActionCompletedQ sc P hP) _ _)).trans ?_
  rw [Adjunction.ofCat_comp]
  rfl

/-- The image of the composite adjunction `E_a E_b ⊣ F_b F_a` of `U_Q(g)` is the composite of
the completed adjunctions `blackCompletedAdjunctionOpQ`. -/
theorem ofCat_mapAdjunction_downTwoMixedOpQ :
    Adjunction.ofCat ((blackActionCompletedQ sc P hP).mapAdjunction
      (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ b h₂) ⟨dn b, ν⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ a h₁) ⟨dn a, μ⟩ rfl)).left)) ≍
      (blackCompletedAdjunctionOpQ P hP b h₂ h₂').comp
        (blackCompletedAdjunctionOpQ P hP a h₁ h₁') := by
  rw [Biadjunction.comp_left, RevBicat.adjunction_comp]
  refine (Stendhal.CupCap.ofCat_heq
    ((blackActionCompletedQ sc P hP).map_comp (downStrandDualRevQ k sc b h₂)
      (downStrandDualRevQ k sc a h₁))
    ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc a h₁)
      (downStrandRevQ k sc b h₂))
    (sp_mapAdjunction_comp_heq (blackActionCompletedQ sc P hP) _ _)).trans ?_
  rw [Adjunction.ofCat_comp]
  rfl

end Two

section MixedNat

/-- The weight equation of the two-letter word `F_a F_b` (first `b`, then `a`). -/
theorem wt_two_letters (a b : I) {μ ν₁ ν : X} (h₁ : wt RD μ [(false, b)] = ν₁)
    (h₂ : wt RD ν₁ [(false, a)] = ν) : wt RD μ [(false, a), (false, b)] = ν := by
  rw [show ([(false, a), (false, b)] : List (Letter I)) = [(false, a)] ++ [(false, b)] from rfl,
    wt_append, h₁, h₂]

variable {k sc} (a b : I) {μ ν₁ ν₂ ν : X} (h₁ : wt RD μ [(false, b)] = ν₁)
  (h₂ : wt RD ν₁ [(false, a)] = ν) (h₁' : wt RD μ [(false, a)] = ν₂)
  (h₂' : wt RD ν₂ [(false, b)] = ν)

/-- **The black-action crossing of two downward strands of colours `b`, `a`**,
`F_b ⋙ F_a ⟶ F_a ⋙ F_b`: the action of the downward crossing `downCross a b`. -/
def mixedCrossNatQ :
    blackAct P [(false, b)] h₁ ⋙ blackAct P [(false, a)] h₂ ⟶
      blackAct P [(false, a)] h₁' ⋙ blackAct P [(false, b)] h₂' :=
  eqToHom (blackAct_append_eq P [(false, a)] [(false, b)] h₁ h₂
      (wt_two_letters a b h₁ h₂)).symm ≫
    blackMapQ P hP (wt_two_letters a b h₁ h₂) (wt_two_letters b a h₁' h₂')
      ((CLQ.pres RD k sc).diag (KL3.Diagram.downCross RD a b μ)) ≫
    eqToHom (blackAct_append_eq P [(false, b)] [(false, a)] h₁' h₂' (wt_two_letters b a h₁' h₂'))

theorem homTrQ_smul {l m : (CLQ.pres RD k sc).Bicat} {f g : l ⟶ m} (r : k) (η : f ⟶ g) :
    homTrQ (r • η) = r • homTrQ η := by
  simp only [homTrQ, Linear.smul_comp, Linear.comp_smul]

/-- **The image of the mixed crossing is the completed black-action mixed crossing**: framed
by `map_comp`, the image of `dnMixedCrossCellQ` is the completion of `mixedCrossNatQ`. -/
theorem toNatTrans_blackCompletedMixedCrossQ :
    (eqToHom ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc b h₁)
        (downStrandRevQ k sc a h₂)).symm ≫
      (blackActionCompletedQ sc P hP).map₂ (dnMixedCrossCellQ k sc a b h₁ h₂ h₁' h₂') ≫
      eqToHom ((blackActionCompletedQ sc P hP).map_comp _ _)).toNatTrans =
    completionMap₂ (mixedCrossNatQ P hP a b h₁ h₂ h₁' h₂') := by
  rw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_comp, Cat.Hom₂.eqToHom_toNatTrans,
    Cat.Hom₂.eqToHom_toNatTrans]
  change eqToHom _ ≫ completionMap₂ (blackMapQ P hP (homWtQ _) (homWtQ _)
    (homTrQ (dnMixedCrossCellQ k sc a b h₁ h₂ h₁' h₂'))) ≫ eqToHom _ = _
  rewrite [homTrQ_dnMixedCrossCellQ]
  conv_rhs => rw [mixedCrossNatQ, completionMap₂_comp, completionMap₂_comp,
    completionMap₂_eqToHom, completionMap₂_eqToHom]

/-- The action of a diagram `D` from `F_a F_b` to `F_b F_a`, as a natural transformation
`F_b ⋙ F_a ⟶ F_a ⋙ F_b`. -/
def mixedNatOfQ (D : (CLQ.pres RD k sc).obj (ob RD μ [dn a, dn b]) ⟶
    (CLQ.pres RD k sc).obj (ob RD μ [dn b, dn a])) :
    blackAct P [(false, b)] h₁ ⋙ blackAct P [(false, a)] h₂ ⟶
      blackAct P [(false, a)] h₁' ⋙ blackAct P [(false, b)] h₂' :=
  eqToHom (blackAct_append_eq P [(false, a)] [(false, b)] h₁ h₂
      (wt_two_letters a b h₁ h₂)).symm ≫
    blackMapQ P hP (wt_two_letters a b h₁ h₂) (wt_two_letters b a h₁' h₂') D ≫
    eqToHom (blackAct_append_eq P [(false, b)] [(false, a)] h₁' h₂' (wt_two_letters b a h₁' h₂'))

theorem mixedNatOfQ_smul (r : k) :
    mixedNatOfQ P hP a b h₁ h₂ h₁' h₂'
        (r • (CLQ.pres RD k sc).diag (KL3.Diagram.downCross RD a b μ)) =
      r • mixedCrossNatQ P hP a b h₁ h₂ h₁' h₂' := by
  rw [mixedNatOfQ, mixedCrossNatQ, blackMap_smulQ, Linear.smul_comp, Linear.comp_smul]

/-- **The image of the cell of a diagram `D` is the completed action of `D`**, framed by
`map_comp`. -/
theorem toNatTrans_blackCompletedMixedOfQ (D : (CLQ.pres RD k sc).obj (ob RD μ [dn a, dn b]) ⟶
    (CLQ.pres RD k sc).obj (ob RD μ [dn b, dn a])) :
    (eqToHom ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc b h₁)
        (downStrandRevQ k sc a h₂)).symm ≫
      (blackActionCompletedQ sc P hP).map₂ (ofTrQ (f := downStrandHomQ (k := k) (sc := sc) a h₂ ≫
          downStrandHomQ (k := k) (sc := sc) b h₁)
        (g := downStrandHomQ (k := k) (sc := sc) b h₂' ≫ downStrandHomQ (k := k) (sc := sc) a h₁')
        D : downStrandRevQ k sc b h₁ ≫ downStrandRevQ k sc a h₂ ⟶
          downStrandRevQ k sc a h₁' ≫ downStrandRevQ k sc b h₂') ≫
      eqToHom ((blackActionCompletedQ sc P hP).map_comp _ _)).toNatTrans =
    completionMap₂ (mixedNatOfQ P hP a b h₁ h₂ h₁' h₂' D) := by
  rw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_comp, Cat.Hom₂.eqToHom_toNatTrans,
    Cat.Hom₂.eqToHom_toNatTrans]
  change eqToHom _ ≫ completionMap₂ (blackMapQ P hP (homWtQ _) (homWtQ _)
    (homTrQ (ofTrQ (f := downStrandHomQ (k := k) (sc := sc) a h₂ ≫
          downStrandHomQ (k := k) (sc := sc) b h₁)
        (g := downStrandHomQ (k := k) (sc := sc) b h₂' ≫ downStrandHomQ (k := k) (sc := sc) a h₁')
        D))) ≫ eqToHom _ = _
  rewrite [homTrQ_ofTrQ]
  conv_rhs => rw [mixedNatOfQ, completionMap₂_comp, completionMap₂_comp,
    completionMap₂_eqToHom, completionMap₂_eqToHom]

/-- **The image of a multiple of the mixed crossing is the completed multiple of the
black-action mixed crossing**. -/
theorem toNatTrans_blackCompletedMixedCrossSmulQ (r : k) :
    (eqToHom ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc b h₁)
        (downStrandRevQ k sc a h₂)).symm ≫
      (blackActionCompletedQ sc P hP).map₂ (dnMixedCrossCellSmulQ k sc a b r h₁ h₂ h₁' h₂') ≫
      eqToHom ((blackActionCompletedQ sc P hP).map_comp _ _)).toNatTrans =
    completionMap₂ (r • mixedCrossNatQ P hP a b h₁ h₂ h₁' h₂') :=
  (toNatTrans_blackCompletedMixedOfQ P hP a b h₁ h₂ h₁' h₂' _).trans
    (congrArg completionMap₂ (mixedNatOfQ_smul P hP a b h₁ h₂ h₁' h₂' r))

/-- **The double conjugate of the completed mixed crossing** (Webster, arXiv:1309.3796v3,
Theorems 4.28 and 4.31, with Cautis–Lauda, arXiv:1111.1431v3, Definition 1.1,
`eq_almost_cyclic`): the conjugate of the completion of `mixedCrossNatQ` along the composites of
the completed adjunctions `F ⊣ E` (`blackCompletedAdjunctionQ`), conjugated back along the
composites of the completed adjunctions `E ⊣ F` (`blackCompletedAdjunctionOpQ`), is the
completion of `t_{ab} t_{ba}^{-1}` times `mixedCrossNatQ`. -/
theorem blackCompleted_mixedCross_conjugateQ (h₁u : wt RD ν₁ [(true, b)] = μ)
    (h₂u : wt RD ν [(true, a)] = ν₁) (h₁'u : wt RD ν₂ [(true, a)] = μ)
    (h₂'u : wt RD ν [(true, b)] = ν₂) :
    conjugateEquiv
        ((blackCompletedAdjunctionOpQ P hP a h₂ h₂u).comp
          (blackCompletedAdjunctionOpQ P hP b h₁ h₁u))
        ((blackCompletedAdjunctionOpQ P hP b h₂' h₂'u).comp
          (blackCompletedAdjunctionOpQ P hP a h₁' h₁'u))
        (conjugateEquiv
          ((blackCompletedAdjunctionQ P hP a h₁' h₁'u).comp
            (blackCompletedAdjunctionQ P hP b h₂' h₂'u))
          ((blackCompletedAdjunctionQ P hP b h₁ h₁u).comp
            (blackCompletedAdjunctionQ P hP a h₂ h₂u))
          (completionMap₂ (mixedCrossNatQ P hP a b h₁ h₂ h₁' h₂'))) =
      completionMap₂ (CLQ.mixedRatio sc b a • mixedCrossNatQ P hP a b h₁ h₂ h₁' h₂') := by
  have hr := Stendhal.CupCap.conjugate_conjugate_rev_of_eq_smul _ _ _
    (CLQ.mixedRatio sc a b) (CLQ.mixedRatio sc b a)
    (CLQ.mixedRatio_mul_mixedRatio (S := sc) (j := a) (i := b))
    (dnMixedCrossCellQ_rightMate_eq_smul k sc a b h₁ h₂ h₁' h₂')
  have hc := Stendhal.CupCap.conjugate_conjugate_map_ofCat (blackActionCompletedQ sc P hP)
    (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ b h₂') ⟨dn b, ν₂⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ a h₁') ⟨dn a, μ⟩ rfl)).right)
    (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ a h₂) ⟨dn a, ν₁⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ b h₁) ⟨dn b, μ⟩ rfl)).right)
    (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ b h₂') ⟨dn b, ν₂⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ a h₁') ⟨dn a, μ⟩ rfl)).left)
    (RevBicat.adjunction ((CLQ.biadjColour RD k sc (downStrandHomQ a h₂) ⟨dn a, ν₁⟩ rfl).comp
        (CLQ.biadjColour RD k sc (downStrandHomQ b h₁) ⟨dn b, μ⟩ rfl)).left)
    (dnMixedCrossCellQ k sc a b h₁ h₂ h₁' h₂')
  rw [hr, ← dnMixedCrossCellSmulQ_eq] at hc
  have h1 := toNatTrans_blackCompletedMixedCrossQ P hP a b h₁ h₂ h₁' h₂'
  exact Stendhal.CupCap.conjugate_conjugate_of_heq
    (congrArg Cat.Hom.toFunctor ((blackActionCompletedQ sc P hP).map_comp
      (downStrandRevQ k sc a h₁') (downStrandRevQ k sc b h₂')))
    (congrArg Cat.Hom.toFunctor ((blackActionCompletedQ sc P hP).map_comp
      (downStrandRevQ k sc b h₁) (downStrandRevQ k sc a h₂)))
    (congrArg Cat.Hom.toFunctor ((blackActionCompletedQ sc P hP).map_comp
      (downStrandDualRevQ k sc b h₂') (downStrandDualRevQ k sc a h₁')))
    (congrArg Cat.Hom.toFunctor ((blackActionCompletedQ sc P hP).map_comp
      (downStrandDualRevQ k sc a h₂) (downStrandDualRevQ k sc b h₁)))
    (ofCat_mapAdjunction_downTwoMixedQ P hP a b h₁' h₁'u h₂' h₂'u)
    (ofCat_mapAdjunction_downTwoMixedQ P hP b a h₁ h₁u h₂ h₂u)
    (ofCat_mapAdjunction_downTwoMixedOpQ P hP a b h₁' h₁'u h₂' h₂'u)
    (ofCat_mapAdjunction_downTwoMixedOpQ P hP b a h₁ h₁u h₂ h₂u)
    ((Stendhal.CupCap.toNatTrans_eqToHom_conj_heq' ((blackActionCompletedQ sc P hP).map_comp
        (downStrandRevQ k sc b h₁) (downStrandRevQ k sc a h₂))
      ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc a h₁')
        (downStrandRevQ k sc b h₂'))
      ((blackActionCompletedQ sc P hP).map₂ (dnMixedCrossCellQ k sc a b h₁ h₂ h₁' h₂'))).trans
      (heq_of_eq h1))
    ((Stendhal.CupCap.toNatTrans_eqToHom_conj_heq' ((blackActionCompletedQ sc P hP).map_comp
        (downStrandRevQ k sc b h₁) (downStrandRevQ k sc a h₂))
      ((blackActionCompletedQ sc P hP).map_comp (downStrandRevQ k sc a h₁')
        (downStrandRevQ k sc b h₂'))
      ((blackActionCompletedQ sc P hP).map₂
        (dnMixedCrossCellSmulQ k sc a b (CLQ.mixedRatio sc b a) h₁ h₂ h₁' h₂'))).trans
      (heq_of_eq (toNatTrans_blackCompletedMixedCrossSmulQ P hP a b h₁ h₂ h₁' h₂' _))) hc

end MixedNat

end Categorification.Stendhal.DoubleDiagram
