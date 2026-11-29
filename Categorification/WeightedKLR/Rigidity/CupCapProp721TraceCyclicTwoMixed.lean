/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapProp721TraceCyclicTwo
import Categorification.Algebra.CornerTwoStepMixedCoefficient
import Categorification.Algebra.InductionAlongTwistedMate

/-!
# Conjugates between two composite `Res ⊣ Ind` adjunctions and the two-step traces

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.31,
as used in §7.3, proof of Proposition 7.21, for the crossing of two strands of different colours
on `𝔉_a 𝔉_b`. Let `φ₂ ∘ φ₁` and `ψ₂ ∘ ψ₁` be two factorizations of maps `A₀ → A₂` of
non-unital rings (through `A₁` and through `B₁`), with adjunctions `Res ⊣ Ind` along each map.
Let `τ : Res_{ψ₁} Res_{ψ₂} ⟶ Res_{φ₁} Res_{φ₂}` act by left multiplication by `c ∈ A₂`, and let
`τ'` between the same functors act by `c'`. If the two-step traces (`CupCap.resIndTrace₂`) of the
two composites satisfy `τ^φ₁₂(c w) = τ^ψ₁₂(w φ₂(φ₁(1)) c' ψ₂(ψ₁(1)))` for every `w ∈ A₂ φ₂(1)`
with `ψ₂(ψ₁(1)) w = w`, then the conjugate of `τ` along the composite adjunctions `Res ⊣ Ind` is
the conjugate of `τ'` along the composite adjunctions `Ind ⊣ Res`
(`CupCap.conjugateEquiv_twisted_eq_of_trace`). For `φ = ψ` and `c = c'` this is
`CupCap.conjugateEquiv_resAct₂_eq_of_trace`; for Webster's mixed crossing `c'` is a scalar
multiple of `c`.

## Main results

* `CupCap.res_res_ind_ind_hom_ext_twisted`: linear maps out of
  `Res_{ψ₁} Res_{ψ₂} Ind_{φ₂} Ind_{φ₁} N` are determined on the generators `w ⊗ (φ₁(1) ⊗ n)`.
* `CupCap.conjugateEquiv_twisted_eq_of_trace`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory MulOpposite InductionAlong

section TwoStepMixed

variable {A₀ A₁ B₁ A₂ : Type} [Ring A₀] [Ring A₁] [Ring B₁] [Ring A₂] {φ₁ : A₀ →ₙ+* A₁}
  {φ₂ : A₁ →ₙ+* A₂} {ψ₁ : A₀ →ₙ+* B₁} {ψ₂ : B₁ →ₙ+* A₂}

omit [Ring A₁] in
/-- An element fixed by `ψ₂(ψ₁(1))` is fixed by `ψ₂(1)`. -/
theorem fixed_of_fixed_twisted {w : A₂} (hw : ψ₂ (ψ₁ 1) * w = w) : ψ₂ 1 * w = w := by
  rw [← hw, ← mul_assoc, ← map_mul, one_mul]

/-- The generator `w ⊗ (φ₁(1) ⊗ n)` of `Ind_{φ₂} Ind_{φ₁} N` with `ψ₂(ψ₁(1)) w = w` lies in
`Res_{ψ₂}`. -/
theorem ind_tmul_fixed_twisted {N : Type} [AddCommGroup N] [Module A₀ N] (w : Corner φ₂)
    (hw : ψ₂ (ψ₁ 1) * w.1 = w.1) (n : N) :
    ψ₂ 1 • (Ind.tmul w (Ind.tmul (unitGen φ₁) n) : Ind (Ind N φ₁) φ₂) =
      Ind.tmul w (Ind.tmul (unitGen φ₁) n) := by
  rw [Ind.smul_tmul]
  exact congrArg (Ind.tmul · _) (Subtype.ext (fixed_of_fixed_twisted hw))

theorem res_ind_tmul_fixed_twisted {N : Type} [AddCommGroup N] [Module A₀ N] (w : Corner φ₂)
    (hw : ψ₂ (ψ₁ 1) * w.1 = w.1) (n : N) :
    ψ₁ 1 • (Res.mk (Ind.tmul w (Ind.tmul (unitGen φ₁) n)) (ind_tmul_fixed_twisted w hw n) :
        Res ψ₂ (Ind (Ind N φ₁) φ₂)) =
      Res.mk (Ind.tmul w (Ind.tmul (unitGen φ₁) n)) (ind_tmul_fixed_twisted w hw n) :=
  Res.ext (by
    rw [Res.val_smul, Res.val_mk, Ind.smul_tmul]
    exact congrArg (Ind.tmul · _) (Subtype.ext hw))

/-- The generator `w ⊗ (φ₁(1) ⊗ n)` of `Res_{ψ₁} Res_{ψ₂} Ind_{φ₂} Ind_{φ₁} N`. -/
abbrev genTwisted {N : Type} [AddCommGroup N] [Module A₀ N] (w : Corner φ₂)
    (hw : ψ₂ (ψ₁ 1) * w.1 = w.1) (n : N) : Res ψ₁ (Res ψ₂ (Ind (Ind N φ₁) φ₂)) :=
  Res.mk (Res.mk (Ind.tmul w (Ind.tmul (unitGen φ₁) n)) (ind_tmul_fixed_twisted w hw n))
    (res_ind_tmul_fixed_twisted w hw n)

/-- **Linear maps out of `Res_{ψ₁} Res_{ψ₂} Ind_{φ₂} Ind_{φ₁} N` are determined on the
generators** `w ⊗ (φ₁(1) ⊗ n)` with `ψ₂(ψ₁(1)) w = w`. -/
theorem res_res_ind_ind_hom_ext_twisted {N P : Type} [AddCommGroup N] [Module A₀ N]
    [AddCommGroup P] [Module A₀ P] {f g : Res ψ₁ (Res ψ₂ (Ind (Ind N φ₁) φ₂)) →ₗ[A₀] P}
    (h : ∀ (w : Corner φ₂) (hw : ψ₂ (ψ₁ 1) * w.1 = w.1) (n : N),
      f (genTwisted w hw n) = g (genTwisted w hw n)) : f = g := by
  set e : A₂ := ψ₂ (ψ₁ 1) with he
  have hee : e * e = e := by rw [he, ← map_mul, unit_mul_unit]
  have he1 : ψ₂ 1 * e = e := by rw [he, ← map_mul, one_mul]
  have hfix₁ : ∀ t : Ind (Ind N φ₁) φ₂, ψ₂ 1 • (e • t) = e • t := fun t => by
    rw [smul_smul, he1]
  have hfix₂ : ∀ t : Ind (Ind N φ₁) φ₂, ψ₁ 1 • (Res.mk (e • t) (hfix₁ t) :
      Res ψ₂ (Ind (Ind N φ₁) φ₂)) = Res.mk (e • t) (hfix₁ t) := fun t =>
    Res.ext (by rw [Res.val_smul, Res.val_mk, smul_smul, hee])
  let R : Ind (Ind N φ₁) φ₂ → Res ψ₁ (Res ψ₂ (Ind (Ind N φ₁) φ₂)) := fun t =>
    Res.mk (Res.mk (e • t) (hfix₁ t)) (hfix₂ t)
  have hR0 : R 0 = 0 := Res.ext (Res.ext (smul_zero _))
  have hRadd : ∀ s t, R (s + t) = R s + R t := fun s t => Res.ext (Res.ext (smul_add _ _ _))
  have hfixw : ∀ m : Corner φ₂, ψ₂ (ψ₁ 1) * (e • m).1 = (e • m).1 := fun m => by
    change e * (e * m.1) = e * m.1
    rw [← mul_assoc, hee]
  have key : ∀ t, f (R t) = g (R t) := by
    intro t
    induction t using Ind.induction_on with
    | zero => rw [hR0, map_zero, map_zero]
    | add s t hs ht => rw [hRadd, map_add, map_add, hs, ht]
    | tmul m y =>
      induction y using Ind.induction_on with
      | zero =>
        have h0 : R (Ind.tmul m 0) = 0 := by rw [Ind.tmul_zero, hR0]
        rw [h0, map_zero, map_zero]
      | add s t hs ht => rw [Ind.tmul_add, hRadd, map_add, map_add, hs, ht]
      | tmul z n =>
        have hz : (Ind.tmul z n : Ind N φ₁) = z.1 • Ind.tmul (unitGen φ₁) n := by
          rw [Ind.smul_tmul]
          exact congrArg (Ind.tmul · n) (Subtype.ext z.2.symm)
        have hR : R (Ind.tmul m (Ind.tmul z n)) = genTwisted (e • (op z.1 • m)) (hfixw _) n := by
          apply Res.ext; apply Res.ext
          change e • Ind.tmul m (Ind.tmul z n) = Ind.tmul (e • (op z.1 • m)) _
          rw [hz, ← Ind.op_smul_tmul, Ind.smul_tmul]
        rw [hR]
        exact h _ _ n
  ext r
  have hr : r = R r.val.val := by
    apply Res.ext; apply Res.ext
    change r.val.val = e • r.val.val
    have := congrArg Res.val r.prop
    rw [Res.val_smul] at this
    exact this.symm
  rw [hr]
  exact key _

private theorem conjugateEquiv_eq_of_counit_twisted {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    (β : R₁ ⟶ R₂)
    (h : ∀ d : D, L₂.map (β.app d) ≫ adj₂.counit.app d = α.app (R₁.obj d) ≫ adj₁.counit.app d) :
    conjugateEquiv adj₁ adj₂ α = β := by
  ext d
  apply (adj₂.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h d]
  exact conjugateEquiv_counit adj₁ adj₂ α d

variable (adj₁ : resFunctor.{0, 0} φ₁ ⊣ InductionAlong.functor.{0, 0} φ₁)
  (adj₂ : resFunctor.{0, 0} φ₂ ⊣ InductionAlong.functor.{0, 0} φ₂)
  (bdj₁ : resFunctor.{0, 0} ψ₁ ⊣ InductionAlong.functor.{0, 0} ψ₁)
  (bdj₂ : resFunctor.{0, 0} ψ₂ ⊣ InductionAlong.functor.{0, 0} ψ₂)
  {c : A₂} (hcl : φ₂ (φ₁ 1) * c = c)

include hcl in
/-- Left multiplication by `c` carries generators fixed by `ψ₂(ψ₁(1))` to elements fixed by
`φ₂(φ₁(1))`. -/
theorem smul_fixed_twisted (w : Corner φ₂) : φ₂ (φ₁ 1) * (c • w).1 = (c • w).1 := by
  change φ₂ (φ₁ 1) * (c * w.1) = c * w.1
  rw [← mul_assoc, hcl]

/-- The corner element `w φ₂(φ₁(1)) c' ψ₂(ψ₁(1))` is fixed by `ψ₂(ψ₁(1))`. -/
theorem twoStepMixedRightElem_fixed (c' : A₂) (w : Corner φ₂) (hw : ψ₂ (ψ₁ 1) * w.1 = w.1) :
    ψ₂ (ψ₁ 1) * (Corner.twoStepMixedRightElem ψ₁ ψ₂ c' w (unitGen φ₁)).1 =
      (Corner.twoStepMixedRightElem ψ₁ ψ₂ c' w (unitGen φ₁)).1 := by
  rw [Corner.twoStepMixedRightElem_val, ← mul_assoc, hw]

variable (τ τ' : resFunctor.{0, 0} ψ₂ ⋙ resFunctor.{0, 0} ψ₁ ⟶ resFunctor φ₂ ⋙ resFunctor φ₁)
  (hτ : ∀ (M : ModuleCat.{0} A₂) (r : Res ψ₁ (Res ψ₂ M)),
    ((τ.app M).hom r).val.val = c • r.val.val)
  {c' : A₂} (hτ' : ∀ (M : ModuleCat.{0} A₂) (r : Res ψ₁ (Res ψ₂ M)),
    ((τ'.app M).hom r).val.val = c' • r.val.val)

include hτ hτ' in
/-- **The conjugate along composite `Res ⊣ Ind` adjunctions between two factorizations is the
conjugate along the composite `Ind ⊣ Res`, when the two-step traces match** (Webster,
arXiv:1309.3796v3, Theorem 4.31): if `τ` acts by `c`, `τ'` acts by `c'`, and
`τ^φ₁₂(c w) = τ^ψ₁₂(w φ₂(φ₁(1)) c' ψ₂(ψ₁(1)))` for every `w ∈ A₂ φ₂(1)` with
`ψ₂(ψ₁(1)) w = w`, then the conjugate of `τ` along the composites of `adj₂, adj₁` and
`bdj₂, bdj₁` is the conjugate of `τ'` along the composites of the adjunctions `Ind ⊣ Res`. -/
theorem conjugateEquiv_twisted_eq_of_trace
    (htr : ∀ (w : Corner φ₂) (hw : ψ₂ (ψ₁ 1) * w.1 = w.1),
      resIndTrace₂ adj₁ adj₂ (c • w) (smul_fixed_twisted hcl w) =
        resIndTrace₂ bdj₁ bdj₂ (Corner.twoStepMixedRightElem ψ₁ ψ₂ c' w (unitGen φ₁))
          (twoStepMixedRightElem_fixed c' w hw)) :
    conjugateEquiv (adj₂.comp adj₁) (bdj₂.comp bdj₁) τ =
      (conjugateEquiv ((adjunction.{0, 0} ψ₁).comp (adjunction.{0, 0} ψ₂))
        ((adjunction φ₁).comp (adjunction φ₂))).symm τ' := by
  refine conjugateEquiv_eq_of_counit_twisted _ _ τ _ fun d => ?_
  refine ModuleCat.hom_ext (res_res_ind_ind_hom_ext_twisted fun w hw n => ?_)
  have hβ := Corner.app_tmul_tmul_of_unitGen_mixed c'
    ((conjugateEquiv ((adjunction.{0, 0} ψ₁).comp (adjunction.{0, 0} ψ₂))
      ((adjunction φ₁).comp (adjunction φ₂))).symm τ')
    (conjugateEquiv_symm_twisted_unitGen φ₁ φ₂ ψ₁ ψ₂ c' τ' hτ') d w (unitGen φ₁) n
  have hL : ((resFunctor ψ₂ ⋙ resFunctor ψ₁).map
      (((conjugateEquiv ((adjunction.{0, 0} ψ₁).comp (adjunction.{0, 0} ψ₂))
        ((adjunction φ₁).comp (adjunction φ₂))).symm τ').app d)).hom (genTwisted w hw n) =
      gen₂ (Corner.twoStepMixedRightElem ψ₁ ψ₂ c' w (unitGen φ₁))
        (twoStepMixedRightElem_fixed c' w hw) n :=
    Res.ext (Res.ext hβ)
  have hR : (τ.app (((InductionAlong.functor.{0, 0} φ₁) ⋙
      InductionAlong.functor.{0, 0} φ₂).obj d)).hom (genTwisted w hw n) =
      gen₂ (c • w) (smul_fixed_twisted hcl w) n := by
    refine Res.ext (Res.ext ?_)
    rw [hτ]
    exact Ind.smul_tmul _ _ _
  change ((bdj₂.comp bdj₁).counit.app d).hom (((resFunctor ψ₂ ⋙ resFunctor ψ₁).map
      (((conjugateEquiv ((adjunction.{0, 0} ψ₁).comp (adjunction.{0, 0} ψ₂))
        ((adjunction φ₁).comp (adjunction φ₂))).symm τ').app d)).hom (genTwisted w hw n)) =
    ((adj₂.comp adj₁).counit.app d).hom ((τ.app (((InductionAlong.functor.{0, 0} φ₁) ⋙
      InductionAlong.functor.{0, 0} φ₂).obj d)).hom (genTwisted w hw n))
  rw [hL, hR, resIndCounit₂_app_mk_tmul bdj₁ bdj₂ d _ (twoStepMixedRightElem_fixed c' w hw) n,
    resIndCounit₂_app_mk_tmul adj₁ adj₂ d _ (smul_fixed_twisted hcl w) n, htr w hw]

end TwoStepMixed

end Categorification.Stendhal.CupCap
