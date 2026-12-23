/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.KLR.Crystal.Cor312
import Categorification.KLR.CyclotomicAction.Restriction
import Categorification.KLR.CyclotomicK0
import Categorification.KLR.Examples.Small

/-!
# Cyclotomic restriction and KL I's `Δ_{i^n}`

Lauda–Vazirani (arXiv:0909.1810v2, §2.6) compare the cyclotomic quotient `R^Λ(ν)` with
`R(ν)` through inflation: for an `R^Λ(ν)`-module `M`, the cyclotomic restriction
`e_i^Λ M` inflates to KL I's `e_i (inf^Λ M)`, and they define `ε_i^Λ(M) = ε_i(inf^Λ M)`.
This file proves the restriction statement for the cyclotomic action of `CyclotomicAction`
(restriction along the last-strand inclusion `lastEmb`) and the restrictions of KL I's crystal
files (`ResLeft`, `ResSub`), for any number of strands.

An `R^Λ(δ)`-module `M` is viewed as an `R(δ)`-module through a module structure for which
`r • m = mk r • m` (hypothesis `hM`), so that the statements apply to a module carrying both
structures, as in KL I's files.

## Main results

* `InductionAlong.resCompEquiv`: restriction in stages, `Res φ (Res ψ M) = Res (ψ ∘ φ) M`.
* `KLR.lastEmbPow`, `KLR.lastEmbPow_mk`: the `(n+1)`-fold last-strand inclusion
  `R^Λ(β) → R^Λ(β + (n+1)·i)` is concatenation with `R((n+1)·i)`.
* `KLR.resLeftEquivRes`, `KLR.resLeftEquivResPow`: **Lauda–Vazirani, §2.6**: the cyclotomic
  restriction of `M` along the `(n+1)`-fold inclusion is `ResLeft Q β ((n+1)·i) M`, KL I's
  `Δ_{i^{n+1}} M`, as `R(β)`-modules.
* `KLR.nontrivial_res_lastEmbPow_iff`: for `M ≠ 0` the `(n+1)`-fold cyclotomic restriction is
  nonzero iff `n + 1 ≤ ε_i(M)`.
-/

namespace Categorification.InductionAlong

variable {A B C : Type*} [Ring A] [Ring B] [Ring C] (φ : A →ₙ+* B) (ψ : B →ₙ+* C)
  (M : Type*) [AddCommGroup M] [Module C M]

/-- **Restriction in stages**: `Res φ (Res ψ M) = Res (ψ ∘ φ) M`. -/
def resCompEquiv : Res φ (Res ψ M) ≃+ Res (ψ.comp φ) M where
  toFun m := Res.mk m.val.val (congrArg Res.val m.prop)
  invFun m := Res.mk (Res.mk m.val (by
      rw [← m.prop]
      change ψ 1 • ψ (φ 1) • m.val = ψ (φ 1) • m.val
      rw [smul_smul, ← map_mul, one_mul])) (Res.ext m.prop)
  left_inv m := rfl
  right_inv m := rfl
  map_add' m m' := rfl

/-- `resCompEquiv` is compatible with the actions of `A`. -/
theorem resCompEquiv_smul (r : A) (m : Res φ (Res ψ M)) :
    resCompEquiv φ ψ M (r • m) = r • resCompEquiv φ ψ M m := rfl

end Categorification.InductionAlong

namespace Categorification.KLR

open KLRAlgebra CyclotomicAction
open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {K : Type*} [Field K] {Q : I → I → MvPolynomial (Fin 2) K}
  {a : I → Polynomial K}

/-- Two transports compose to one (for any proof of the composite equation). -/
theorem castKLR_comp_castKLR {μ μ' μ'' : Multiset I} (h₀ : μ = μ') (h : μ' = μ'') (h' : μ = μ'')
    (x : KLRAlgebra K Q μ) : castKLR Q h (castKLR Q h₀ x) = castKLR Q h' x := by
  subst h₀ h; rfl

/-- The last-strand inclusion is concatenation with `R(i)` on the right, up to transport. -/
theorem lastEmb_mk_eq_concat (i : I) {β δ : Multiset I} (h : {i} + β = δ) (hδ : β + {i} = δ)
    (b : KLRAlgebra K Q β) :
    lastEmb Q a i h (CycKLR.mk K Q a β b) =
      CycKLR.mk K Q a δ (castKLR Q hδ (concat Q β {i} (b ⊗ₜ 1))) := by
  rw [lastEmb_mk, lastIncl_apply]
  exact congrArg _ (castKLR_comp_castKLR _ _ _ _)

/-- For single-coloured `ν₁ + ν₂`, the idempotent `1_{ν₁,ν₂}` is the unit. -/
theorem oneConcat_eq_one_of_forall {ν₁ ν₂ : Multiset I} {i : I} (h : ∀ c ∈ ν₁ + ν₂, c = i) :
    (oneConcat Q ν₁ ν₂ : KLRAlgebra K Q (ν₁ + ν₂)) = 1 := by
  let u := Seq.uniqueOfForall h
  let u₁ := Seq.uniqueOfForall fun c hc => h c (Multiset.mem_add.2 (Or.inl hc))
  let u₂ := Seq.uniqueOfForall fun c hc => h c (Multiset.mem_add.2 (Or.inr hc))
  let u₁₂ : Unique (Seq ν₁ × Seq ν₂) :=
    { default := (default, default), uniq := fun p => Prod.ext (Unique.uniq _ _) (Unique.uniq _ _) }
  rw [oneConcat_eq, ← sum_e, Fintype.sum_unique, Fintype.sum_unique]
  exact congrArg e (Subsingleton.elim _ _)

/-- Concatenation commutes with transport in its first factor. -/
theorem concat_castKLR_tmul {μ μ' ν : Multiset I} (h : μ = μ') (x : KLRAlgebra K Q μ)
    (y : KLRAlgebra K Q ν) :
    concat Q μ' ν (castKLR Q h x ⊗ₜ y) =
      castKLR Q (congrArg (· + ν) h) (concat Q μ ν (x ⊗ₜ y)) := by
  subst h; rfl

/-- Composites of right concatenations on cyclotomic quotients: if `Φ₁`, `Φ₂` are
concatenation with `R(ν₁)`, `R(ν₂)` and `1_{ν₁,ν₂} = 1` (e.g. one colour), then `Φ₂ ∘ Φ₁` is
concatenation with `R(ν₁ + ν₂)`. -/
theorem comp_mk_eq_concat {β ν₁ β₁ ν₂ δ : Multiset I} (h₁ : β + ν₁ = β₁) (h₂ : β₁ + ν₂ = δ)
    (h : β + (ν₁ + ν₂) = δ) (hone : (oneConcat Q ν₁ ν₂ : KLRAlgebra K Q (ν₁ + ν₂)) = 1)
    (Φ₁ : CycKLR K Q a β →ₙ+* CycKLR K Q a β₁) (Φ₂ : CycKLR K Q a β₁ →ₙ+* CycKLR K Q a δ)
    (hΦ₁ : ∀ b, Φ₁ (CycKLR.mk K Q a β b) =
      CycKLR.mk K Q a β₁ (castKLR Q h₁ (concat Q β ν₁ (b ⊗ₜ 1))))
    (hΦ₂ : ∀ b, Φ₂ (CycKLR.mk K Q a β₁ b) =
      CycKLR.mk K Q a δ (castKLR Q h₂ (concat Q β₁ ν₂ (b ⊗ₜ 1))))
    (b : KLRAlgebra K Q β) :
    (Φ₂.comp Φ₁) (CycKLR.mk K Q a β b) =
      CycKLR.mk K Q a δ (castKLR Q h (concat Q β (ν₁ + ν₂) (b ⊗ₜ 1))) := by
  rw [NonUnitalRingHom.comp_apply, hΦ₁, hΦ₂, concat_castKLR_tmul, castKLR_comp_castKLR, ← hone,
    ← concat_one, Algebra.TensorProduct.one_def, ← concat_assoc, castKLR_comp_castKLR]
  rw [← h₂, ← h₁]

/-- Concatenation commutes with transport in its second factor. -/
theorem concat_tmul_castKLR {μ ν ν' : Multiset I} (h : ν = ν') (x : KLRAlgebra K Q μ)
    (y : KLRAlgebra K Q ν) :
    concat Q μ ν' (x ⊗ₜ castKLR Q h y) =
      castKLR Q (congrArg (μ + ·) h) (concat Q μ ν (x ⊗ₜ y)) := by
  subst h; rfl

section Pow

variable (a) (i : I) (β : Multiset I)

omit [DecidableEq I] in
/-- `{i} + (β + (n+1)·i) = β + (n+2)·i`. -/
theorem replicate_succ_eq (n : ℕ) :
    {i} + (β + Multiset.replicate (n + 1) i) = β + Multiset.replicate (n + 2) i := by
  rw [Multiset.replicate_succ (n := n + 1), ← Multiset.singleton_add, add_left_comm]

variable (Q) in
/-- The `n + 1`-fold last-strand inclusion `R^Λ(β) → R^Λ(β + (n+1)·i)`. -/
noncomputable def lastEmbPow : (n : ℕ) →
    CycKLR K Q a β →ₙ+* CycKLR K Q a (β + Multiset.replicate (n + 1) i)
  | 0 => lastEmb Q a i (by rw [Multiset.replicate_one, add_comm])
  | n + 1 => (lastEmb Q a i (replicate_succ_eq i β n)).comp (lastEmbPow n)

/-- The `n + 1`-fold last-strand inclusion is concatenation with `R((n+1)·i)` on the right. -/
theorem lastEmbPow_mk (n : ℕ) (b : KLRAlgebra K Q β) :
    lastEmbPow Q a i β n (CycKLR.mk K Q a β b) =
      CycKLR.mk K Q a _ (concat Q β (Multiset.replicate (n + 1) i) (b ⊗ₜ 1)) := by
  induction n generalizing b with
  | zero =>
    have h := lastEmb_mk_eq_concat (Q := Q) (a := a) i
      (by rw [Multiset.replicate_one, add_comm] : {i} + β = β + Multiset.replicate 1 i)
      (by rw [Multiset.replicate_one]) b
    rw [lastEmbPow, h]
    rfl
  | succ n ih =>
    have hr : Multiset.replicate (n + 1) i + {i} = Multiset.replicate (n + 2) i := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]
    have h := comp_mk_eq_concat (Q := Q) (a := a) (ν₁ := Multiset.replicate (n + 1) i)
      (ν₂ := {i}) rfl (by rw [← hr, add_assoc]) (by rw [hr])
      (oneConcat_eq_one_of_forall (i := i) fun c hc => by
        rw [hr] at hc; exact Multiset.eq_of_mem_replicate hc)
      (lastEmbPow Q a i β n) (lastEmb Q a i (replicate_succ_eq i β n)) (fun b => ih b)
      (lastEmb_mk_eq_concat i _ (by rw [← hr, add_assoc])) b
    rw [lastEmbPow, h, show (1 : KLRAlgebra K Q (Multiset.replicate (n + 1 + 1) i)) =
      castKLR Q hr 1 from (map_one _).symm, concat_tmul_castKLR]

end Pow

section ResLeft

variable {β ν' δ : Multiset I} (hδ : β + ν' = δ) (Φ : CycKLR K Q a β →ₙ+* CycKLR K Q a δ)
  (hΦ : ∀ b, Φ (CycKLR.mk K Q a β b) = CycKLR.mk K Q a δ (castKLR Q hδ (concat Q β ν' (b ⊗ₜ 1))))
  {M : Type*} [AddCommGroup M] [Module K M] [Module (CycKLR K Q a δ) M]
  [Module (KLRAlgebra K Q (β + ν')) M] [IsScalarTower K (KLRAlgebra K Q (β + ν')) M]
  (hM : ∀ (r : KLRAlgebra K Q (β + ν')) (m : M),
    r • m = CycKLR.mk K Q a δ (castKLR Q hδ r) • m)

include hΦ hM in
omit [Module K M] [IsScalarTower K (KLRAlgebra K Q (β + ν')) M] in
/-- `Φ(1)` acts on `M` as the idempotent `1_{β,ν'}`. -/
theorem one_smul_eq_oneConcat_smul (m : M) : Φ 1 • m = oneConcat Q β ν' • m := by
  rw [hM, ← map_one (CycKLR.mk K Q a β), hΦ, ← Algebra.TensorProduct.one_def, concat_one]

/-- `ResLeft Q β ν' M` is the restriction of `M` along `Φ`, for `Φ` concatenation with `R(ν')`
on the right on the cyclotomic quotients and `M` an `R^Λ(δ)`-module viewed as an
`R(β + ν')`-module through the quotient map. -/
noncomputable def resLeftEquivRes : ResLeft Q β ν' M ≃+ InductionAlong.Res Φ M where
  toFun v := InductionAlong.Res.mk ((ResLeft.toRes v : ResSub Q β ν' M) : M) (by
    rw [one_smul_eq_oneConcat_smul hδ Φ hΦ hM]
    exact (ResLeft.toRes v).2)
  invFun w := ResLeft.ofRes ⟨w.val, by
    change oneConcat Q β ν' • w.val = w.val
    rw [← one_smul_eq_oneConcat_smul hδ Φ hΦ hM]
    exact w.prop⟩
  left_inv v := rfl
  right_inv w := rfl
  map_add' v w := rfl

/-- `resLeftEquivRes` is compatible with the actions of `R(β)` and `R^Λ(β)`. -/
theorem resLeftEquivRes_smul (b : KLRAlgebra K Q β) (v : ResLeft Q β ν' M) :
    resLeftEquivRes hδ Φ hΦ hM (b • v) =
      CycKLR.mk K Q a β b • resLeftEquivRes hδ Φ hΦ hM v := by
  apply InductionAlong.Res.ext
  change concat Q β ν' (b ⊗ₜ 1) • ((ResLeft.toRes v : ResSub Q β ν' M) : M) =
    Φ (CycKLR.mk K Q a β b) • ((ResLeft.toRes v : ResSub Q β ν' M) : M)
  rw [hM, hΦ]

end ResLeft

section Iterated

variable (i : I) (β : Multiset I) (n : ℕ)
  {M : Type*} [AddCommGroup M] [Module K M]
  [Module (CycKLR K Q a (β + Multiset.replicate (n + 1) i)) M]
  [Module (KLRAlgebra K Q (β + Multiset.replicate (n + 1) i)) M]
  [IsScalarTower K (KLRAlgebra K Q (β + Multiset.replicate (n + 1) i)) M]
  (hM : ∀ (r : KLRAlgebra K Q (β + Multiset.replicate (n + 1) i)) (m : M),
    r • m = CycKLR.mk K Q a _ r • m)

/-- **Lauda–Vazirani, arXiv:0909.1810v2, §2.6**, iterated: restriction of an inflated
`R^Λ(β + (n+1)·i)`-module along the `n + 1`-fold last-strand inclusion is KL I's
`Δ_{i^{n+1}} M = ResLeft Q β ((n+1)·i) M`, compatibly with the actions of `R(β)`. -/
noncomputable def resLeftEquivResPow :
    ResLeft Q β (Multiset.replicate (n + 1) i) M ≃+ InductionAlong.Res (lastEmbPow Q a i β n) M :=
  resLeftEquivRes rfl _ (fun b => lastEmbPow_mk a i β n b) hM

/-- `resLeftEquivResPow` is compatible with the actions of `R(β)` and `R^Λ(β)`. -/
theorem resLeftEquivResPow_smul (b : KLRAlgebra K Q β)
    (v : ResLeft Q β (Multiset.replicate (n + 1) i) M) :
    resLeftEquivResPow i β n hM (b • v) =
      CycKLR.mk K Q a β b • resLeftEquivResPow i β n hM v :=
  resLeftEquivRes_smul rfl _ (fun b => lastEmbPow_mk a i β n b) hM b v

include hM in
/-- **`ε_i` through cyclotomic restriction**: for a nonzero `R^Λ`-module `M`, viewed as an
`R`-module through the quotient map, the `(n+1)`-fold cyclotomic restriction is nonzero iff
`n + 1 ≤ ε_i(M)` (KL I's `ε_i`, `epsI`). -/
theorem nontrivial_res_lastEmbPow_iff [Nontrivial M] :
    Nontrivial (InductionAlong.Res (lastEmbPow Q a i β n) M) ↔
      n + 1 ≤ epsI Q (β + Multiset.replicate (n + 1) i) i M := by
  rw [← (resLeftEquivResPow i β n hM).toEquiv.nontrivial_congr]
  have := nontrivial_resSub_iff (Q := Q) (μ := β) (ν' := Multiset.replicate (n + 1) i) (M := M)
    (i := i) (fun c hc => Multiset.eq_of_mem_replicate hc)
  rw [Multiset.card_replicate] at this
  exact this

end Iterated

end Categorification.KLR
