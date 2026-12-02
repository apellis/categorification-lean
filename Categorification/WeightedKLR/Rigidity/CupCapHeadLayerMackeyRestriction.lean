/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyTop
import Categorification.KLR.MackeyIndSubquot
import Categorification.KLR.MackeyInj
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic

/-!
# Restricting the first induction factor of a head-strand layer

For the trace comparison in Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, cut the
first top block of a Mackey term into the prefix and the window. The image of this
cut in `MackeyTop` has the filtration of Khovanov–Lauda I, arXiv:0803.4121v2,
§2.6, Proposition 2.18, on its first factor. The second induction bimodule is
tensored over the ground field at every step. The quotient at level `c` is the
second Mackey subquotient tensored with that same bimodule.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' ν'' ν''' p W : Multiset I}
  (q : MackeyQuad ν ν' ν'' ν''') (h : q.α + q.β = p + W)

private def firstFactorInclusion (F : Submodule k (KLRAlgebra k Q (p + W)))
    (hF : F ≤ bimod Q h) : F →ₗ[k] IndBimod Q q.α q.β where
  toFun x := bimodToInd h (hF x.2)
  map_add' x y := Subtype.ext (map_add (castAlg Q h.symm) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (castAlg Q h.symm) a x.val)

/-- Include a subspace of the second restriction bimodule in the outer top term,
tensoring the inclusion with the identity on the second induction factor. -/
def mackeyTopFirstInclusion (F : Submodule k (KLRAlgebra k Q (p + W)))
    (hF : F ≤ bimod Q h) : F ⊗[k] IndBimod Q q.γ q.δ →ₗ[k] MackeyTop Q q :=
  (mackeyTopTensorEquiv q).toLinearMap ∘ₗ
    ExtTensor.equivTensor.symm.toLinearMap ∘ₗ (firstFactorInclusion q h F hF).rTensor _

theorem mackeyTopFirstInclusion_tmul (F : Submodule k (KLRAlgebra k Q (p + W)))
    (hF : F ≤ bimod Q h) (x : F) (y : IndBimod Q q.γ q.δ) :
    mackeyTopFirstInclusion q h F hF (x ⊗ₜ y) =
      mackeyTopTensorEquiv q (ExtTensor.tmul (bimodToInd h (hF x.2)) y) := rfl

theorem mackeyTopFirstInclusion_injective (F : Submodule k (KLRAlgebra k Q (p + W)))
    (hF : F ≤ bimod Q h) : Function.Injective (mackeyTopFirstInclusion q h F hF) := by
  apply (mackeyTopTensorEquiv q).injective.comp
  apply ExtTensor.equivTensor.symm.injective.comp
  apply Module.Flat.rTensor_preserves_injective_linearMap
  intro x y he
  exact Subtype.ext ((castAlg Q h.symm).injective (congrArg Subtype.val he))

private theorem firstInclusion_comp (U V : Submodule k (KLRAlgebra k Q (p + W)))
    (hUV : U ≤ V) (hV : V ≤ bimod Q h) :
    mackeyTopFirstInclusion q h V hV ∘ₗ (Submodule.inclusion hUV).rTensor _ =
      mackeyTopFirstInclusion q h U (hUV.trans hV) :=
  TensorProduct.ext' fun _ _ => rfl

/-- The nested Mackey filtration on the prefix/window corner of the first top block. -/
def mackeyTopFirstStep (c : ℕ) : Submodule k (MackeyTop Q q) :=
  (mackeyTopFirstInclusion q h _ (mackeyBimodFilt_le_bimod (Q := Q) h c)).range

theorem mackeyTopFirstStep_mono {c d : ℕ} (hcd : c ≤ d) :
    mackeyTopFirstStep (Q := Q) q h c ≤ mackeyTopFirstStep q h d := by
  change (mackeyTopFirstInclusion _ _ _ _).range ≤ _
  rw [← firstInclusion_comp q h _ _ (mackeyBimodFilt_mono h hcd)
    (mackeyBimodFilt_le_bimod (Q := Q) h d)]
  exact LinearMap.range_comp_le_range _ _

/-- The left prefix/window action and the spectator action preserve the nested step.
On its generators these are the usual concatenation and left multiplication. -/
theorem mackeyTopFirstInclusion_left {c : ℕ} (a : TensorKLR Q p W)
    (b : KLRAlgebra k Q (q.γ + q.δ)) (x : mackeyBimodFilt Q h c)
    (y : IndBimod Q q.γ q.δ) :
    (castAlg Q q.h₁ (castAlg Q h.symm (concat Q p W a)) ⊗ₜ castAlg Q q.h₂ b :
        TensorKLR Q ν ν') •
      mackeyTopFirstInclusion q h _ (mackeyBimodFilt_le_bimod h c) (x ⊗ₜ y) =
    mackeyTopFirstInclusion q h _ (mackeyBimodFilt_le_bimod h c)
      ((⟨concat Q p W a * x.val, concat_mul_mem_mackeyBimodFilt h a x.2⟩ :
        mackeyBimodFilt Q h c) ⊗ₜ (b • y)) := by
  rw [mackeyTopFirstInclusion_tmul, mackeyTopFirstInclusion_tmul,
    ← mackeyTopTensorEquiv_smul_tmul]
  congr 2
  exact Subtype.ext (map_mul (castAlg Q h.symm) _ _).symm

/-- The right action on a nested step multiplies the first diagram by the bottom
concatenation and acts on the spectator through its original induction bimodule. -/
theorem mackeyTopFirstInclusion_right {c : ℕ} (a : TensorKLR Q q.α q.β)
    (b : TensorKLR Q q.γ q.δ) (x : mackeyBimodFilt Q h c) (y : IndBimod Q q.γ q.δ) :
    MulOpposite.op (a ⊗ₜ b : QuadAlg Q q) •
      mackeyTopFirstInclusion q h _ (mackeyBimodFilt_le_bimod h c) (x ⊗ₜ y) =
    mackeyTopFirstInclusion q h _ (mackeyBimodFilt_le_bimod h c)
      ((⟨x.val * botConcat Q h a, mul_botConcat_mem_mackeyBimodFilt h a x.2⟩ :
        mackeyBimodFilt Q h c) ⊗ₜ (MulOpposite.op b • y)) := by
  rw [mackeyTopFirstInclusion_tmul, mackeyTopFirstInclusion_tmul,
    ← mackeyTopTensorEquiv_op_smul_tmul]
  congr 2
  apply Subtype.ext
  rw [coe_op_smul, MulOpposite.unop_op, coe_bimodToInd, coe_bimodToInd, map_mul,
    botConcat_apply, castAlg_symm_castAlg]

/-- The part of the nested filtration strictly below level `c`. -/
def mackeyTopFirstLower (c : ℕ) : Submodule k (MackeyTop Q q) :=
  (mackeyTopFirstInclusion q h (mackeyLowerBimod Q h c) inf_le_left).range

theorem mackeyTopFirstLower_succ (c : ℕ) :
    mackeyTopFirstLower (Q := Q) q h (c + 1) = mackeyTopFirstStep q h c := rfl

theorem mackeyTopFirstLower_zero : mackeyTopFirstLower (Q := Q) q h 0 = ⊥ := by
  apply le_antisymm _ bot_le
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have hx : x = 0 := by
      apply Subtype.ext
      change x.val = 0
      simpa only [mackeyLowerBimod_zero, Submodule.mem_bot] using x.2
    simp [hx]
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The prefix/window idempotent acting on the first top block. -/
def mackeyTopFirstIdem : TensorKLR Q ν ν' :=
  castAlg Q q.h₁ (castAlg Q h.symm (oneConcat Q p W)) ⊗ₜ (1 : KLRAlgebra k Q ν')

private theorem firstIdem_smul_tmul (x : IndBimod Q q.α q.β) (y : IndBimod Q q.γ q.δ) :
    mackeyTopFirstIdem (Q := Q) q h • mackeyTopTensorEquiv q (ExtTensor.tmul x y) =
      mackeyTopTensorEquiv q
        (ExtTensor.tmul (castAlg Q h.symm (oneConcat Q p W) • x) y) := by
  simpa only [map_one, one_smul, mackeyTopFirstIdem] using
    (mackeyTopTensorEquiv_smul_tmul q (castAlg Q h.symm (oneConcat Q p W))
      (1 : KLRAlgebra k Q (q.γ + q.δ)) x y).symm

/-- After all crossing numbers have been included, the nested filtration is exactly
the prefix/window idempotent corner of the outer top bimodule. -/
theorem mem_mackeyTopFirstStep_iff_fixed {c : ℕ} (hc : Multiset.card p ≤ c)
    (z : MackeyTop Q q) :
    z ∈ mackeyTopFirstStep q h c ↔ mackeyTopFirstIdem (Q := Q) q h • z = z := by
  let F := mackeyBimodFilt Q h c
  have hF : F = bimod Q h := mackeyBimodFilt_eq_bimod h hc
  constructor
  · rintro ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, smul_add, hu, hv]
    | tmul x y =>
      rw [mackeyTopFirstInclusion_tmul, firstIdem_smul_tmul]
      congr 2
      apply Subtype.ext
      have hx := (mem_bimod h).1 ((mackeyBimodFilt_le_bimod h c) x.2)
      have hleft : oneConcat Q p W * x.val = x.val := by
        conv_lhs => rw [← hx, ← mul_assoc, ← mul_assoc, oneConcat_idem.eq]
        exact hx
      exact (map_mul (castAlg Q h.symm) _ _).symm.trans (congrArg (castAlg Q h.symm) hleft)
  · intro hz
    rw [← hz]
    clear hz
    obtain ⟨u, rfl⟩ := (mackeyTopTensorEquiv q).surjective z
    induction u using ExtTensor.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, smul_add]; exact add_mem hu hv
    | tmul x y =>
      rw [firstIdem_smul_tmul]
      let a := oneConcat Q p W * castAlg Q h x.val
      have ha : a ∈ F := hF.symm ▸
        oneConcat_mul_castAlg_mem_bimod h (Graded.mem_leftIdeal.1 x.2)
      refine ⟨(⟨a, ha⟩ : F) ⊗ₜ y, ?_⟩
      rw [mackeyTopFirstInclusion_tmul]
      congr 2
      apply Subtype.ext
      change castAlg Q h.symm (oneConcat Q p W * castAlg Q h x.val) = _
      rw [map_mul, castAlg_symm_castAlg]
      rfl

section Quotient

variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z]

private def subquotTensorImageEquiv (V U : Submodule k X) (hUV : U ≤ V)
    (f : V ⊗[k] Y →ₗ[k] Z) (g : U ⊗[k] Y →ₗ[k] Z) (hf : Function.Injective f)
    (hfg : f ∘ₗ (Submodule.inclusion hUV).rTensor Y = g) :
    (V ⧸ U.comap V.subtype) ⊗[k] Y ≃ₗ[k] ↥f.range ⧸ (g.range.comap f.range.subtype) := by
  let e := LinearEquiv.ofInjective f hf
  refine (TensorProduct.quotientTensorEquiv Y _).trans (Submodule.Quotient.equiv _ _ e ?_)
  change (((U.comap V.subtype).subtype).rTensor Y).range.map e.toLinearMap = _
  rw [← Submodule.range_inclusion U V hUV, ← LinearMap.rTensor_range, ← LinearMap.range_comp]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (LinearMap.congr_fun hfg z).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext ((LinearMap.congr_fun hfg z).trans hz)⟩

end Quotient

/-- In the nested filtration for Webster §7.3, Lemma 7.19, the quotient of the
`c`-th step is the KLR Mackey subquotient for the prefix/window cut tensored with
the other induction bimodule. -/
def mackeyTopFirstLayerEquiv (c : ℕ) :
    MackeySubquot Q h c ⊗[k] IndBimod Q q.γ q.δ ≃ₗ[k]
      ↥(mackeyTopFirstStep (Q := Q) q h c) ⧸
        ((mackeyTopFirstLower (Q := Q) q h c).comap (mackeyTopFirstStep (Q := Q) q h c).subtype) :=
  subquotTensorImageEquiv _ _ (mackeyLowerBimod_le h c) _ _
    (mackeyTopFirstInclusion_injective q h _ (mackeyBimodFilt_le_bimod h c))
    (firstInclusion_comp q h _ _ (mackeyLowerBimod_le h c) (mackeyBimodFilt_le_bimod h c))

theorem mackeyTopFirstLayerEquiv_tmul {c : ℕ} (x : mackeyBimodFilt Q h c)
    (y : IndBimod Q q.γ q.δ) :
    mackeyTopFirstLayerEquiv (Q := Q) q h c (subquotOf h x.val x.2 ⊗ₜ[k] y) =
      Submodule.Quotient.mk
        ((mackeyTopFirstInclusion q h _ (mackeyBimodFilt_le_bimod h c)).rangeRestrict
          (x ⊗ₜ y)) := rfl

open scoped DirectSum in
open Classical in
/-- Khovanov–Lauda I, Proposition 2.18, applied a second time to the first block in
Webster §7.3, Lemma 7.19. The nested layer is the sum over the inner Mackey data
with `|r.β| = c`. Every summand retains the spectator induction bimodule. -/
def mackeyTopFirstLayerSumEquiv (hsym : KLRSymm Q) (c : ℕ) :
    (⨁ r : {r : MackeyQuad p W q.α q.β // Multiset.card r.β = c},
      MackeyX Q r.val ⊗[k] IndBimod Q q.γ q.δ) ≃ₗ[k]
      ↥(mackeyTopFirstStep (Q := Q) q h c) ⧸
        ((mackeyTopFirstLower (Q := Q) q h c).comap (mackeyTopFirstStep (Q := Q) q h c).subtype) := by
  let J := {r : MackeyQuad p W q.α q.β // Multiset.card r.β = c}
  let e := DirectSum.congrLinearEquiv fun r : J =>
    LinearEquiv.ofInjective (mackeyMap (Q := Q) h r.val r.property)
      (mackeyMap_injective h hsym r.val r.property)
  let sum := LinearEquiv.ofBijective (DirectSum.coeLinearMap
    (fun r : J => (mackeyMap (Q := Q) h r.val r.property).range)) (mackeySubquot_isInternal h hsym c)
  exact (TensorProduct.directSumLeft k k (fun r : J => MackeyX Q r.val) _).symm.trans
    (((e.trans sum).rTensor _).trans (mackeyTopFirstLayerEquiv q h c))

end Categorification.KLR.KLRAlgebra
