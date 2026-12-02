/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.FiniteResolution
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadInfiniteProjDim

/-!
# Ext of the label-two coevaluation head in type A₁

In B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Definition 7.18 uses derived Hom in the quantum trace, whereas Proposition 7.13 uses a
left coefficient and derived tensor for the two-strand quantum trace. In the label-two
example of §8.2, the coevaluation head has infinite projective dimension over the
two-strand algebra. Dimension shifting gives an explicit finiteness property of the
witnesses: for each positive degree, some finite-dimensional graded module has nonzero
ordinary Ext from the coevaluation head in that degree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace Categorification.Graded.GFin

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] [Module.Finite k A]

private def coverComplex (M : GFin 𝒜) : ShortComplex (ModuleCat.{u} A) where
  X₁ := ModuleCat.of A (coverKernel M).carrier
  X₂ := ModuleCat.of A (cover M).carrier
  X₃ := ModuleCat.of A M.carrier
  f := ModuleCat.ofHom (coverShortExact M).f
  g := ModuleCat.ofHom (coverShortExact M).g
  zero := by ext x; exact (coverShortExact M).exact.apply_apply_eq_zero x

private theorem coverComplex_shortExact (M : GFin 𝒜) : (coverComplex M).ShortExact :=
  ModuleCat.shortComplex_shortExact (coverComplex M) (coverShortExact M).exact
    (coverShortExact M).injective (coverShortExact M).surjective

private theorem coverComplex_projective (M : GFin 𝒜) : Projective (coverComplex M).X₂ :=
  (IsProjective.iff_projective _).mp (cover M).projective

/-- If the underlying module of `M` has projective dimension at least `n + 1`, a
finite-dimensional graded target witnesses nonvanishing of ordinary `Ext` in degree `n + 1`. -/
private theorem exists_ext_ne_zero (n : ℕ) : ∀ (M : GFin 𝒜),
    ¬ HasProjectiveDimensionLT (ModuleCat.of A M.carrier) (n + 1) →
      ∃ N : GFin 𝒜, ∃ e : Ext (ModuleCat.of A M.carrier) (ModuleCat.of A N.carrier) (n + 1),
        e ≠ 0 := by
  induction n with
  | zero =>
    intro M hM
    let T := coverComplex M
    have hT : T.ShortExact := coverComplex_shortExact M
    let : Projective T.X₂ := coverComplex_projective M
    refine ⟨coverKernel M, hT.extClass, ?_⟩
    intro hz
    have hδ : hT.extClass.comp (Ext.mk₀ (𝟙 T.X₁)) (rfl : 1 + 0 = 1) = 0 := by
      rw [Ext.comp_mk₀_id, hz]
      rfl
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hT T.X₁
      (Ext.mk₀ (𝟙 T.X₁)) (rfl : 1 + 0 = 1) hδ
    obtain ⟨r, rfl⟩ := Ext.homEquiv₀.symm.surjective b
    simp only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] at hb
    have hr : T.f ≫ r = 𝟙 T.X₁ := Ext.homEquiv₀.symm.injective hb
    let split := ShortComplex.Splitting.ofExactOfRetraction T hT.exact r hr hT.epi_g
    exact hM ((show Retract T.X₃ T.X₂ from ⟨split.s, T.g, split.s_g⟩).hasProjectiveDimensionLT 1)
  | succ n ih =>
    intro M hM
    let T := coverComplex M
    have hT : T.ShortExact := coverComplex_shortExact M
    let hP : Projective T.X₂ := coverComplex_projective M
    have hK : ¬ HasProjectiveDimensionLT T.X₁ (n + 1) :=
      fun h => hM ((hT.hasProjectiveDimensionLT_X₃_iff n hP).mpr h)
    obtain ⟨N, e, he⟩ := ih (coverKernel M) hK
    have hdeg : 1 + (n + 1) = n + 1 + 1 := by omega
    refine ⟨N, hT.extClass.comp e hdeg, ?_⟩
    intro hz
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hT (ModuleCat.of A N.carrier) e hdeg hz
    rw [Ext.eq_zero_of_hasProjectiveDimensionLT b 1 (by omega), Ext.comp_zero] at hb
    exact he hb.symm

end Categorification.Graded.GFin

namespace Categorification.Stendhal.CupCap

open Categorification.Graded KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local notation "d₂" => ([((), 2)] : List (Unit × ℕ))
local notation "ν₂" => (expandDiv d₂ : Multiset Unit)
local notation "Λ₂" => coevaluationLabels (fun _ => 2) sl2RootDatum 2 ν₂
local notation "C₂" => (CartanDatum.ofGraph (⊥ : SimpleGraph Unit))

variable {k : Type} [Field k] {Q : Unit → Unit → MvPolynomial (Fin 2) k}
    (hP : IsRouquierQ C₂ Q)

set_option hygiene false in
local notation "T₂" => (TensorProductAlgebra k Q Λ₂ ν₂)ᵐᵒᵖ

variable [Module.Finite k T₂]

set_option hygiene false in
local notation "𝒜₂" => oppositeGrade (tensorProductGrade
  (stendhalGradingDatum Λ₂ hP.gradingDatum (fun i => (C₂).dot i i / 2) (dotDegree C₂ hP)) ν₂)

set_option hygiene false in
local notation "L₂" => coevaluationHeadGFin hP (fun _ => 2) sl2RootDatum 2 d₂

/-- For `sl₂` and `μ = 2ϖ`, in every positive degree there is nonzero ordinary `Ext` from
`L_μ` to a finite-dimensional graded module. This follows from the infinite projective
dimension of Webster's label-two coevaluation head (arXiv:1309.3796v3, §8.2), using
projective surjections of finite-dimensional graded modules. The algebra is finite over `k`
by `tensorProductAlgebra_op_finite`. -/
theorem exists_ext_coevaluationHead_sl₂_two_ne_zero (n : ℕ) :
    ∃ N : GFin 𝒜₂, ∃ e : Ext (ModuleCat.of T₂ (L₂).carrier)
      (ModuleCat.of T₂ N.carrier) (n + 1), e ≠ 0 := by
  have hM : ¬ HasProjectiveDimensionLT (ModuleCat.of T₂ (L₂).carrier) (n + 1) :=
    not_hasProjectiveDimensionLT_coevaluationHead_sl₂_two hP (n + 1)
  exact GFin.exists_ext_ne_zero (𝒜 := 𝒜₂) n L₂ hM

end Categorification.Stendhal.CupCap
