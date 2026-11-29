/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CornerLocalization

/-!
# Induction along a full corner is an equivalence

Let `φ : A →ₙ+* B` be an injective nonunital ring map whose image is the corner
`φ(1) B φ(1)`, and suppose the idempotent `φ(1)` is *full*: `1 = Σ_l b_l φ(1) c_l` for some
`b_l, c_l ∈ B` (that is, `B φ(1) B = B`). Then the counit `B φ(1) ⊗_A φ(1) M → M` of
induction ⊣ restriction is bijective (`counitMap_bijective`); together with the unit
(`InductionAlong.unitMap_bijective`) this makes induction along `φ` an equivalence
`A-mod ≌ B-mod` (`cornerEquivalence`), with inverse `M ↦ φ(1) M`.

This is the Morita step of Webster, arXiv:1309.3796v3, Corollary 5.27: the cyclotomic KLR
algebra of `g^{⊕n}` of a block and its corner at the copy-sorted idempotent, the tensor product
of the cyclotomic KLR algebras of the copies.

## Main results

* `InductionAlong.counitMap_bijective`
* `InductionAlong.isIso_adjunction_counit`
* `InductionAlong.cornerEquivalence`
-/

namespace Categorification

open CategoryTheory MulOpposite

noncomputable section

namespace InductionAlong

universe u w

variable {A B : Type u} [Ring A] [Ring B] (φ : A →ₙ+* B) (hφ : Function.Injective φ)
  (hs : ∀ z : B, ∃ a, φ a = φ 1 * z * φ 1)
  {m : ℕ} (b c : Fin m → B) (hfull : ∑ l, b l * φ 1 * c l = 1)

section

variable (M : Type w) [AddCommGroup M] [Module B M]

/-- `x φ(1)` lies in the corner `B φ(1)`. -/
theorem mul_unit_mem_corner (x : B) : x * φ 1 ∈ lIdeal (φ 1) := by
  change x * φ 1 * φ 1 = x * φ 1
  rw [mul_assoc, unit_mul_unit]

/-- The inverse of the counit: `m ↦ Σ_l b_l φ(1) ⊗ φ(1) c_l m`. -/
def counitInv : M →+ Ind (Res φ M) φ where
  toFun x := ∑ l, Ind.tmul ⟨b l * φ 1, mul_unit_mem_corner φ (b l)⟩
    (Res.mk (φ 1 • c l • x) (by rw [← mul_smul, unit_mul_unit]))
  map_zero' := by
    refine Finset.sum_eq_zero fun l _ => ?_
    have : (Res.mk (φ 1 • c l • (0 : M)) (by rw [← mul_smul, unit_mul_unit]) : Res φ M) = 0 :=
      Res.ext (by rw [Res.val_mk, smul_zero, smul_zero, Res.val_zero])
    rw [this, Ind.tmul_zero]
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Ind.tmul_add]
    congr 1
    exact Res.ext (by rw [Res.val_mk, Res.val_add, Res.val_mk, Res.val_mk, smul_add, smul_add])

include hfull in
theorem counitMap_counitInv (x : M) : counitMap M (counitInv φ b c M x) = x := by
  simp only [counitInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, counitMap_tmul,
    Res.val_mk]
  calc ∑ l, (b l * φ 1) • φ 1 • c l • x = (∑ l, b l * φ 1 * c l) • x := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_smul, ← mul_smul, mul_assoc (b l) (φ 1) (φ 1), unit_mul_unit]
    _ = x := by rw [hfull, one_smul]

include hfull hs in
theorem counitInv_counitMap (t : Ind (Res φ M) φ) : counitInv φ b c M (counitMap M t) = t := by
  induction t using Ind.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul z r =>
    rw [counitMap_tmul]
    simp only [counitInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hz : z.1 * φ 1 = z.1 := z.2
    have key : ∀ l, Ind.tmul (⟨b l * φ 1, mul_unit_mem_corner φ (b l)⟩ : Corner φ)
        (Res.mk (φ 1 • c l • z.1 • r.val) (by rw [← mul_smul, unit_mul_unit]) : Res φ M) =
        (b l * φ 1 * c l) • Ind.tmul z r := by
      intro l
      obtain ⟨a, ha⟩ := hs (c l * z.1)
      have ha' : φ a = φ 1 * c l * z.1 := by rw [ha, mul_assoc, mul_assoc, hz, ← mul_assoc]
      have hr : (Res.mk (φ 1 • c l • z.1 • r.val) (by rw [← mul_smul, unit_mul_unit]) :
          Res φ M) = a • r :=
        Res.ext (by rw [Res.val_mk, Res.val_smul, ha', mul_smul, mul_smul])
      rw [hr, ← Ind.op_smul_tmul, Ind.smul_tmul]
      congr 1
      refine Subtype.ext ?_
      rw [op_smul_val, ha']
      change b l * φ 1 * (φ 1 * c l * z.1) = b l * φ 1 * c l * z.1
      simp only [← mul_assoc, mul_assoc (b l) (φ 1) (φ 1), unit_mul_unit]
    simp only [key]
    rw [← Finset.sum_smul, hfull, one_smul]
  | add s t hs' ht => rw [map_add, map_add, hs', ht]

include hs hfull in
/-- **The counit of induction ⊣ restriction along a full corner is bijective.** -/
theorem counitMap_bijective : Function.Bijective (counitMap (φ := φ) M) :=
  Function.bijective_iff_has_inverse.2 ⟨counitInv φ b c M,
    counitInv_counitMap φ hs b c hfull M, counitMap_counitInv φ b c hfull M⟩

end

include hs hfull in
theorem isIso_adjunction_counit : IsIso (adjunction.{u, w} φ).counit := by
  have : ∀ M, IsIso ((adjunction.{u, w} φ).counit.app M) := fun M => by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact counitMap_bijective φ hs b c hfull M
  exact NatIso.isIso_of_isIso_app _

/-- **Induction along a full corner is an equivalence** `A-mod ≌ B-mod`, with inverse the
restriction `M ↦ φ(1) M`: for an injective `φ : A →ₙ+* B` onto `φ(1) B φ(1)` with
`Σ_l b_l φ(1) c_l = 1`, unit and counit of `adjunction φ` are isomorphisms. -/
def cornerEquivalence : ModuleCat.{max u w} A ≌ ModuleCat.{max u w} B :=
  haveI := isIso_adjunction_unit.{u, w} φ hφ hs
  haveI := isIso_adjunction_counit.{u, w} φ hs b c hfull
  (adjunction.{u, w} φ).toEquivalence

@[simp] theorem cornerEquivalence_functor :
    (cornerEquivalence.{u, w} φ hφ hs b c hfull).functor = functor φ := rfl

@[simp] theorem cornerEquivalence_inverse :
    (cornerEquivalence.{u, w} φ hφ hs b c hfull).inverse = resFunctor φ := rfl

end InductionAlong

end

end Categorification
