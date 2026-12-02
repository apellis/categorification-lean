/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StandardlyStratified
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.FiniteLength
import Mathlib.Data.Fintype.Card

/-!
# A projective dimension bound from standard heads

Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
§8.1, proof of Proposition 8.3, p. 84. In a highest weight category with finitely
many simple objects, twice their number bounds the homological dimension.

For modules, the condition on the kernels of the projective covers of standards
comes from the existing standard stratification. The additional hypothesis is the
other highest weight filtration: each standard surjects onto the corresponding
simple, with kernel filtered by strictly lower simples. Verifying that hypothesis
for arbitrary minuscule Webster labels is a separate step.
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem filtration_dimension {P : ObjectProperty C} {X : C} (hX : HasFiltration P X)
    (n : ℕ) (h : ∀ Y, P Y → HasProjectiveDimensionLT Y n) : HasProjectiveDimensionLT X n := by
  induction hX with
  | zero hZ =>
    have := hZ.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 n (Nat.zero_le _)
  | extension T hT _ h₃ e ih =>
    obtain ⟨e⟩ := e
    have := hT.hasProjectiveDimensionLT_X₂ n ih (h _ h₃)
    exact hasProjectiveDimensionLT_of_iso e n

private theorem dimension_quotient {X Y : C} (f : X ⟶ Y) [Epi f] (n : ℕ)
    (hK : HasProjectiveDimensionLT (kernel f) n) (hX : HasProjectiveDimensionLT X (n + 1)) :
    HasProjectiveDimensionLT Y (n + 1) := by
  have h : (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
    ⟨ShortComplex.exact_kernel f⟩
  exact h.hasProjectiveDimensionLT_X₃ n hK hX

private def lowerCount {L Ξ : Type*} [Fintype L] [PartialOrder Ξ] (ρ : L → Ξ) (l : L) : ℕ := by
  classical
  exact (Finset.univ.filter fun t => ρ t < ρ l).card

private theorem lowerCount_lt {L Ξ : Type*} [Fintype L] [PartialOrder Ξ] (ρ : L → Ξ)
    {a b : L} (hab : ρ a < ρ b) : lowerCount ρ a < lowerCount ρ b := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp ht).2 hab⟩
  · intro he
    have ha : a ∈ Finset.univ.filter (fun t => ρ t < ρ b) := by simpa using hab
    rw [← he] at ha
    simp at ha

private theorem lowerCount_le {L Ξ : Type*} [Fintype L] [PartialOrder Ξ] (ρ : L → Ξ)
    (a : L) : lowerCount ρ a ≤ Fintype.card L := Finset.card_le_univ _

namespace StandardStratification

variable {Ξ : Type w} [PartialOrder Ξ] {σ : SimpleLabelling C Ξ}
  [∀ ξ, (σ.le ξ).IsSerreClass] [∀ ξ, (σ.ltIn ξ).IsSerreClass]
  (S : StandardStratification.{w, v, u, v', u'} σ)

/-- Each standard has its labelled simple as a quotient and has only strictly lower
simple factors in the kernel. This is the head condition used in the highest weight
argument of Webster, arXiv:1309.3796v3, proof of Proposition 8.3. -/
def HasLowerHeadFiltrations : Prop :=
  ∀ l, ∃ f : S.standard l ⟶ σ.simple l, Epi f ∧
    HasFiltration (fun X => ∃ j, σ.ρ j < σ.ρ l ∧ Nonempty (X ≅ σ.simple j)) (kernel f)

private theorem standard_dimension [Fintype σ.Λ] (l : σ.Λ) :
    HasProjectiveDimensionLE (S.standard l) (lowerCount (OrderDual.toDual ∘ σ.ρ) l) := by
  let up := lowerCount (OrderDual.toDual ∘ σ.ρ)
  change HasProjectiveDimensionLE (S.standard l) (up l)
  induction l using (measure up).wf.induction with
  | h l ih =>
    obtain ⟨f, hf, hK⟩ := S.exists_epi l
    apply dimension_quotient f (up l)
    · apply filtration_dimension hK
      rintro X ⟨j, hj, ⟨e⟩⟩
      change X ≅ S.standard j at e
      have hlt : up j < up l := lowerCount_lt (OrderDual.toDual ∘ σ.ρ) hj
      have := ih j hlt
      have := hasProjectiveDimensionLT_of_ge (S.standard j) (up j + 1) (up l) hlt
      exact hasProjectiveDimensionLT_of_iso e.symm (up l)
    · have := (S.isProjectiveCover l).projective
      exact hasProjectiveDimensionLT_of_ge (S.proj l) 1 (up l + 1) (by omega)

private theorem simple_dimension [Fintype σ.Λ] (hhead : S.HasLowerHeadFiltrations) (l : σ.Λ) :
    HasProjectiveDimensionLE (σ.simple l) (Fintype.card σ.Λ + lowerCount σ.ρ l) := by
  let n := Fintype.card σ.Λ
  let down := lowerCount σ.ρ
  change HasProjectiveDimensionLE (σ.simple l) (n + down l)
  induction l using (measure down).wf.induction with
  | h l ih =>
    obtain ⟨f, hf, hK⟩ := hhead l
    apply dimension_quotient f (n + down l)
    · apply filtration_dimension hK
      rintro X ⟨j, hj, ⟨e⟩⟩
      have hlt : down j < down l := lowerCount_lt σ.ρ hj
      have := ih j hlt
      have := hasProjectiveDimensionLT_of_ge (σ.simple j) (n + down j + 1) (n + down l) (by omega)
      exact hasProjectiveDimensionLT_of_iso e.symm _
    · have := S.standard_dimension l
      have hb : lowerCount (OrderDual.toDual ∘ σ.ρ) l ≤ n := lowerCount_le _ _
      apply hasProjectiveDimensionLT_of_ge _ (lowerCount (OrderDual.toDual ∘ σ.ρ) l + 1)
      omega

end StandardStratification

namespace StandardStratification

variable {A : Type} [Ring A] {Ξ : Type w} [PartialOrder Ξ]
  {σ : SimpleLabelling (ModuleCat.{0} A) Ξ}
  [∀ ξ, (σ.le ξ).IsSerreClass] [∀ ξ, (σ.ltIn ξ).IsSerreClass]
  (S : StandardStratification σ)

/-- The finite homological dimension deduction in Webster, arXiv:1309.3796v3, proof of
Proposition 8.3. In a block of modules with finitely many simple labels, the standard
stratification and the lower simple filtrations of the head kernels give
`pd M ≤ 2 * (# simple labels)` for every module of finite length. For minuscule
Webster blocks, the remaining route input is `HasLowerHeadFiltrations`. -/
theorem hasProjectiveDimensionLE_of_lowerHeadFiltrations [Finite σ.Λ]
    (hhead : S.HasLowerHeadFiltrations) {M : Type} [AddCommGroup M] [Module A M]
    (hM : IsFiniteLength A M) :
    HasProjectiveDimensionLE (ModuleCat.of A M) (2 * Nat.card σ.Λ) := by
  classical
  let := Fintype.ofFinite σ.Λ
  rw [Nat.card_eq_fintype_card]
  induction hM with
  | @of_subsingleton M _ _ _ =>
    have := (ModuleCat.isZero_of_subsingleton (ModuleCat.of A M)).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  | @of_simple_quotient M _ _ N _ _ ih =>
    apply (LinearMap.shortExact_shortComplexKer N.mkQ_surjective).hasProjectiveDimensionLT_X₂
    · change HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker N.mkQ)) _
      rwa [Submodule.ker_mkQ]
    · obtain ⟨l, ⟨e⟩⟩ := σ.exists_iso (ModuleCat.of A (M ⧸ N)) inferInstance
      have := S.simple_dimension hhead l
      have hb := lowerCount_le σ.ρ l
      have := hasProjectiveDimensionLT_of_ge (σ.simple l)
        (Fintype.card σ.Λ + lowerCount σ.ρ l + 1) (2 * Fintype.card σ.Λ + 1) (by omega)
      exact hasProjectiveDimensionLT_of_iso e.symm _

end StandardStratification

end Categorification.TensorProductCategorification
