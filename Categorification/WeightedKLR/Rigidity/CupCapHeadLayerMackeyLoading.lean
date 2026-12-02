/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.IdempotentQuotientLayer
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyRestriction
/-!
# Prefix and suffix loadings on the nested Mackey layers

For the trace comparison in Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19,
fix the loadings before and after the window. Under the second Mackey decomposition
(Khovanov–Lauda I, arXiv:0803.4121v2, §2.6, Proposition 2.18), this idempotent
selects the same prefix and suffix on each inner summand.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' ν'' ν''' p W : Multiset I}
  (q : MackeyQuad ν ν' ν'' ν''') (h : q.α + q.β = p + W)

local notation "Lay[" c "]" => SubLayer (mackeyTopFirstStep (Q := Q) q h c)
  (mackeyTopFirstLower (Q := Q) q h c)
local notation "Ix[" c "]" =>
  {r : MackeyQuad p W q.α q.β // Multiset.card (MackeyQuad.β r) = c}

variable (a : TensorKLR Q p W) (b : KLRAlgebra k Q (q.γ + q.δ))

private def firstTopAct : MackeyTop Q q →ₗ[k] MackeyTop Q q :=
  DistribSMul.toLinearMap k _ (castAlg Q q.h₁ (castAlg Q h.symm (concat Q p W a))
    ⊗ₜ castAlg Q q.h₂ b : TensorKLR Q ν ν')

private theorem firstTopAct_mem (c : ℕ) (z : MackeyTop Q q)
    (hz : z ∈ mackeyTopFirstStep q h c) : firstTopAct q h a b z ∈ mackeyTopFirstStep q h c := by
  obtain ⟨u, rfl⟩ := hz
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul x y =>
    change (castAlg Q q.h₁ (castAlg Q h.symm (concat Q p W a)) ⊗ₜ castAlg Q q.h₂ b :
        TensorKLR Q ν ν') • mackeyTopFirstInclusion _ _ _ _ (x ⊗ₜ y) ∈ _
    rw [mackeyTopFirstInclusion_left]
    exact LinearMap.mem_range_self _ _

private theorem firstTopAct_mem_lower (c : ℕ) (z : MackeyTop Q q)
    (hz : z ∈ mackeyTopFirstLower q h c) : firstTopAct q h a b z ∈ mackeyTopFirstLower q h c := by
  cases c with
  | zero =>
    rw [mackeyTopFirstLower_zero, Submodule.mem_bot] at hz ⊢
    rw [hz, map_zero]
  | succ c => exact firstTopAct_mem q h a b c z hz

/-- The concatenated prefix/window action and the spectator action on the nested quotient. -/
def mackeyTopFirstLayerAct (c : ℕ) : Lay[c] →ₗ[k] Lay[c] :=
  subLayerAct (firstTopAct q h a b) (firstTopAct_mem q h a b c) (firstTopAct_mem_lower q h a b c)

theorem mackeyTopFirstLayerAct_tmul {c : ℕ} (x : MackeySubquot Q h c) (y : IndBimod Q q.γ q.δ) :
    mackeyTopFirstLayerAct q h a b c (mackeyTopFirstLayerEquiv (Q := Q) q h c (x ⊗ₜ[k] y)) =
      mackeyTopFirstLayerEquiv (Q := Q) q h c (subquotLeft h c a x ⊗ₜ[k] (b • y)) := by
  obtain ⟨t, ht, rfl⟩ := subquotOf_surjective h x
  rw [subquotLeft_of, mackeyTopFirstLayerEquiv_tmul q h ⟨t, ht⟩,
    mackeyTopFirstLayerEquiv_tmul q h ⟨_, concat_mul_mem_mackeyBimodFilt h a ht⟩]
  exact congrArg (fun v : mackeyTopFirstStep (Q := Q) q h c =>
    (Submodule.Quotient.mk v : Lay[c]))
    (Subtype.ext (mackeyTopFirstInclusion_left q h a b ⟨t, ht⟩ y))

open Classical in
theorem mackeyTopFirstLayerSumEquiv_lof_tmul (hsym : KLRSymm Q) {c : ℕ}
    (r : Ix[c])
    (x : MackeyX Q r.val) (y : IndBimod Q q.γ q.δ) :
    mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c (DirectSum.lof k _
      (fun t : Ix[c] =>
        MackeyX Q t.val ⊗[k] IndBimod Q q.γ q.δ) r (x ⊗ₜ y)) =
      mackeyTopFirstLayerEquiv (Q := Q) q h c (mackeyMap h r.val r.property x ⊗ₜ y) := by
  let J := Ix[c]
  let V (t : J) := (mackeyMap (Q := Q) h t.val t.property).range
  let v : V r := ⟨mackeyMap h r.val r.property x, ⟨x, rfl⟩⟩
  simp [mackeyTopFirstLayerSumEquiv, DirectSum.coe_congrLinearEquiv]
  change (DirectSum.coeLinearMap V (DirectSum.lof k J (fun t => ↥(V t)) r v)) ⊗ₜ y = _
  rw [DirectSum.coeLinearMap_lof]

/-- The action of the prefix/window algebra and of the spectator algebra on one summand. -/
def mackeyFirstSummandAct (r : MackeyQuad p W q.α q.β) :
    Module.End k (MackeyX Q r ⊗[k] IndBimod Q q.γ q.δ) :=
  TensorProduct.map (DistribSMul.toLinearMap k (MackeyX Q r) a)
    (DistribSMul.toLinearMap k (IndBimod Q q.γ q.δ) b)

open Classical in
private theorem layerAct_lof_tmul (hsym : KLRSymm Q) {c : ℕ} (r : Ix[c])
    (x : MackeyX Q r.val) (y : IndBimod Q q.γ q.δ) :
    mackeyTopFirstLayerAct q h a b c (mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c
        (DirectSum.lof k _ _ r (x ⊗ₜ[k] y))) =
      mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c
        (DirectSum.lof k _ _ r ((a • x) ⊗ₜ[k] (b • y))) := by
  have h₁ := mackeyTopFirstLayerSumEquiv_lof_tmul q h hsym r x y
  have h₂ := mackeyTopFirstLayerAct_tmul q h a b (mackeyMap h r.val r.property x) y
  have h₃ := mackeyMap_left h r.val r.property a x
  have h₄ := mackeyTopFirstLayerSumEquiv_lof_tmul q h hsym r (a • x) (b • y)
  exact (congrArg (mackeyTopFirstLayerAct q h a b c) h₁).trans <| h₂.trans <|
    (congrArg (fun v : MackeySubquot Q h c =>
      mackeyTopFirstLayerEquiv (Q := Q) q h c (v ⊗ₜ[k] (b • y))) h₃.symm).trans h₄.symm

open scoped DirectSum in
open Classical in
theorem mackeyTopFirstLayerAct_sum (hsym : KLRSymm Q) (c : ℕ)
    (z : ⨁ r : Ix[c], MackeyX Q r.val ⊗[k] IndBimod Q q.γ q.δ) :
    mackeyTopFirstLayerAct q h a b c (mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c z) =
      mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c
        (DirectSum.lmap (fun r : Ix[c] => mackeyFirstSummandAct q a b r.val) z) := by
  let E := mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c
  let T (r : Ix[c]) := mackeyFirstSummandAct q a b r.val
  have comm : (mackeyTopFirstLayerAct q h a b c) ∘ₗ E.toLinearMap =
      E.toLinearMap ∘ₗ DirectSum.lmap T := by
    apply DirectSum.linearMap_ext
    intro r
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lmap_lof]
    exact layerAct_lof_tmul q h a b hsym r x y
  exact LinearMap.congr_fun comm z

/-- On a pure diagram in an inner summand the fixed loadings cut the prefix induction
factor and the spectator. The induction factor in the window and the bottom diagram
pass through the projection. -/
theorem mackeyFirstSummandAct_loading_tmul (r : MackeyQuad p W q.α q.β)
    (s : Seq p) (t : Seq (q.γ + q.δ)) (u : IndBimod Q r.α r.β) (v : IndBimod Q r.γ r.δ)
    (d : MackeyBot Q r) (y : IndBimod Q q.γ q.δ) :
    mackeyFirstSummandAct q (e s ⊗ₜ[k] (1 : KLRAlgebra k Q W)) (e t) r
        (BalancedTensor.tmul (mackeyTopTensorEquiv r (ExtTensor.tmul u v)) d ⊗ₜ[k] y) =
      BalancedTensor.tmul (mackeyTopTensorEquiv (Q := Q) r
        (ExtTensor.tmul (castAlg Q r.h₁.symm (e s) • u) v)) d ⊗ₜ[k]
          ((e t : KLRAlgebra k Q (q.γ + q.δ)) • y) := by
  change ((e s ⊗ₜ[k] (1 : KLRAlgebra k Q W) : TensorKLR Q p W) •
    BalancedTensor.tmul (mackeyTopTensorEquiv r (ExtTensor.tmul u v)) d) ⊗ₜ[k]
      ((e t : KLRAlgebra k Q (q.γ + q.δ)) • y) = _
  rw [BalancedTensor.smul_tmul']
  have he := mackeyTopTensorEquiv_smul_tmul r (castAlg Q r.h₁.symm (e s))
    (1 : KLRAlgebra k Q (r.γ + r.δ)) u v
  simp only [one_smul, map_one, castAlg_castAlg_symm] at he
  exact congrArg (fun w : MackeyTop Q r =>
    (BalancedTensor.tmul w d : MackeyX Q r) ⊗ₜ[k] ((e t : KLRAlgebra k Q (q.γ + q.δ)) • y)) he.symm

open scoped DirectSum in
open Classical in
/-- On the nested layer for Webster §7.3, Lemma 7.19, the fixed prefix/suffix corner
is determined summand by summand. The prefix loading acts on the first part of the
inner Mackey term and the suffix loading acts on the spectator induction bimodule. -/
theorem mackeyTopFirstLayer_loading_iff (hsym : KLRSymm Q) (c : ℕ)
    (s : Seq p) (t : Seq (q.γ + q.δ))
    (z : ⨁ r : Ix[c], MackeyX Q r.val ⊗[k] IndBimod Q q.γ q.δ) :
    mackeyTopFirstLayerAct q h (e s ⊗ₜ[k] (1 : KLRAlgebra k Q W)) (e t) c
        (mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c z) =
      mackeyTopFirstLayerSumEquiv (Q := Q) q h hsym c z ↔
    ∀ r : Ix[c], mackeyFirstSummandAct q (e s ⊗ₜ[k] (1 : KLRAlgebra k Q W))
      (e t) r.val (z r) = z r := by
  rw [mackeyTopFirstLayerAct_sum, (mackeyTopFirstLayerSumEquiv q h hsym c).injective.eq_iff]
  constructor
  · intro he r
    exact congrArg (fun u => u r) he
  · exact fun he => DFinsupp.ext he

end Categorification.KLR.KLRAlgebra
