/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.BalancedInduction
import Categorification.Algebra.Graded.Idempotent
import Categorification.Algebra.InductionAlongTensor

/-!
# Gradings on induction along a degree-preserving nonunital map

Let `φ : A → B` be a nonunital map of graded algebras that preserves degrees. Induction along
`φ` is `Ind N φ = B φ(1) ⊗_A N` (`InductionAlong.Ind`), the shape of the induction functors
between KLR algebras, tensor product algebras and their cyclotomic quotients (Khovanov–Lauda I,
arXiv:0803.4121v2, §2.6; B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, §4.6 and the proof of Proposition 5.5). For a finite-dimensional graded
`A`-module `N`, the module `IndK k N φ` carries the balanced tensor product grading, with the
corner `B φ(1)` graded by `B`. This file puts that grading on `IndK k N φ` itself, so that the
graded module has literally the type of the ungraded one.

## Main definitions and results

* `GFin.ofLinearEquiv M e` : the grading of `M` transported along a linear isomorphism
  `e : X ≃ M` to `X`.
* `GFin.ofSemilinear M f e` : the same along an isomorphism intertwining the actions through a
  degree-preserving algebra map `f`.
* `IndK.balancedEquiv` : `IndK k N φ ≅ B φ(1) ⊗_A N` over `k` (`BalancedTensor`).
* `GFin.indAlong φ hk hφ N` : `IndK k N φ` as a finite-dimensional graded `B`-module.
* `GFin.tmul_mem_indAlong` : `z ⊗ n` has degree `deg z + deg n`.
* `GFin.indAlong_map_mem` : a `k`-linear map out of `IndK k N φ` that raises the degree of
  every homogeneous `z ⊗ n` by `a` raises every degree by `a`.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum MulOpposite InductionAlong

universe u

/-! ### Transport of a grading along a linear isomorphism -/

section Transport

variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

/-- The grading of `M`, transported along `e : X ≃ M` to `X`. -/
def GFin.ofLinearEquiv (M : GFin 𝒜) {X : Type u} [AddCommGroup X] [Module A X] [Module k X]
    [IsScalarTower k A X] (e : X ≃ₗ[A] M.carrier) : GFin 𝒜 where
  carrier := X
  grading := map M.grading (e.symm.restrictScalars k).toLinearMap
  decomposition := mapDecomposition (e.symm.restrictScalars k).surjective fun x hx d => by
    have hx0 : x = 0 := (e.symm.restrictScalars k).injective (hx.trans (map_zero _).symm)
    subst hx0
    rw [decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, map_zero]
  gradedSMul := gradedSMul_map (𝒳 := M.grading) (π := (e.symm.restrictScalars k).toLinearMap) 𝒜
    fun b x => e.symm.map_smul b x
  finiteDimensional := Module.Finite.equiv (e.symm.restrictScalars k)

variable (M : GFin 𝒜) {X : Type u} [AddCommGroup X] [Module A X] [Module k X]
  [IsScalarTower k A X] (e : X ≃ₗ[A] M.carrier)

theorem GFin.mem_ofLinearEquiv_grading {d : ℤ} {x : X} :
    x ∈ (GFin.ofLinearEquiv M e).grading d ↔ e x ∈ M.grading d := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e (e.symm y) ∈ _
    rwa [LinearEquiv.apply_symm_apply]
  · intro h
    exact ⟨e x, h, e.symm_apply_apply x⟩

/-- `e` is a degree-preserving isomorphism from the transported grading. -/
def GFin.ofLinearEquivIso : (GFin.ofLinearEquiv M e).Iso M :=
  GradedEquiv.ofPreserves e fun _ _ hx => (GFin.mem_ofLinearEquiv_grading M e).1 hx

/-- The grading of a graded `A`-module `M`, transported to a module `X` over another graded
algebra `A'` along a `k`-linear isomorphism `e : X ≃ M` intertwining the actions through a
degree-preserving algebra map `f : A' → A`. -/
def GFin.ofSemilinear (M : GFin 𝒜) {A' : Type u} [Ring A'] [Algebra k A']
    (𝒜' : ℤ → Submodule k A') (f : A' →ₐ[k] A) (hf : ∀ {d : ℤ} {a : A'}, a ∈ 𝒜' d → f a ∈ 𝒜 d)
    {X : Type u} [AddCommGroup X] [Module A' X] [Module k X] [IsScalarTower k A' X]
    (e : X ≃ₗ[k] M.carrier) (he : ∀ (a : A') (x : X), e (a • x) = f a • e x) : GFin 𝒜' where
  carrier := X
  grading := map M.grading e.symm.toLinearMap
  decomposition := mapDecomposition e.symm.surjective fun x hx d => by
    have hx0 : x = 0 := e.symm.injective (hx.trans (map_zero _).symm)
    subst hx0
    rw [decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, map_zero]
  gradedSMul := ⟨fun {i j} a x ha hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨f a • y, SetLike.GradedSMul.smul_mem (hf ha) hy, ?_⟩
    apply e.injective
    change e (e.symm (f a • y)) = e (a • e.symm y)
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  finiteDimensional := Module.Finite.equiv e.symm

theorem GFin.mem_ofSemilinear_grading (M : GFin 𝒜) {A' : Type u} [Ring A'] [Algebra k A']
    (𝒜' : ℤ → Submodule k A') (f : A' →ₐ[k] A) (hf : ∀ {d : ℤ} {a : A'}, a ∈ 𝒜' d → f a ∈ 𝒜 d)
    {X : Type u} [AddCommGroup X] [Module A' X] [Module k X] [IsScalarTower k A' X]
    (e : X ≃ₗ[k] M.carrier) (he : ∀ (a : A') (x : X), e (a • x) = f a • e x) {d : ℤ} {x : X} :
    x ∈ (GFin.ofSemilinear M 𝒜' f hf e he).grading d ↔ e x ∈ M.grading d := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e (e.symm y) ∈ _
    rwa [LinearEquiv.apply_symm_apply]
  · intro h
    exact ⟨e x, h, e.symm_apply_apply x⟩

end Transport

/-! ### Induction along a degree-preserving nonunital map -/

section Induction

variable {k : Type*} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (ℬ : ℤ → Submodule k B) [GradedAlgebra ℬ]
  (φ : A →ₙ+* B) (hk : ∀ (c : k) (t : A), φ (c • t) = c • φ t)

section Equiv

variable {φ} (N : Type u) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

private local instance cornerScalarTowerB : IsScalarTower k B (Corner φ) where
  smul_assoc c a z := Subtype.ext (smul_mul_assoc c a z.val)

include hk in
private theorem cornerScalarTowerOp : IsScalarTower k Aᵐᵒᵖ (Corner φ) where
  smul_assoc c r z := Subtype.ext (by
    change z.val * φ (c • r.unop) = c • (z.val * φ r.unop)
    rw [hk, mul_smul_comm])

omit [Algebra k A] in
private theorem corner_smul_eq (c : k) (z : Corner φ) : c • z = algebraMap k B c • z :=
  Subtype.ext (Algebra.smul_def c z.val)

private def balancedBil : Corner φ →ₗ[k] N →ₗ[k] IndK k N φ :=
  LinearMap.mk₂ k (fun z n => IndK.tmul z n)
    (fun z z' n => Ind.add_tmul z z' n)
    (fun c z n => by
      change Ind.tmul (c • z) n = algebraMap k B c • Ind.tmul z n
      rw [corner_smul_eq, Ind.smul_tmul])
    (fun z n n' => Ind.tmul_add z n n')
    (fun c z n => Ind.tmul_algebraMap_smul k hk z c n)

include hk in
/-- `IndK k N φ ≅ B φ(1) ⊗_A N`, the induced module as a balanced tensor product over `k`. -/
def IndK.balancedEquiv : IndK k N φ ≃ₗ[B] BalancedTensor k B A (Corner φ) N := by
  let f : IndK k N φ →ₗ[B] BalancedTensor k B A (Corner φ) N :=
    Ind.lift (fun z n => BalancedTensor.tmul z n) (fun z z' n => BalancedTensor.add_tmul z z' n)
      (fun z n n' => BalancedTensor.tmul_add z n n')
      (fun z a n => BalancedTensor.op_smul_tmul z a n)
      (fun b z n => (BalancedTensor.smul_tmul' b z n).symm)
  let g : BalancedTensor k B A (Corner φ) N →ₗ[B] IndK k N φ :=
    BalancedTensor.liftB (balancedBil hk N) (fun z a n => Ind.op_smul_tmul z a n)
      (fun b z n => (Ind.smul_tmul b z n).symm)
  refine LinearEquiv.ofLinearMap f g ?_ ?_
  · apply BalancedTensor.extB
    intro z n
    rfl
  · apply Ind.ext
    intro z n
    rfl

@[simp] theorem IndK.balancedEquiv_tmul (z : Corner φ) (n : N) :
    IndK.balancedEquiv hk N (IndK.tmul z n) = BalancedTensor.tmul z n := rfl

end Equiv

variable (hφ : ∀ {d : ℤ} {x : A}, x ∈ 𝒜 d → φ x ∈ ℬ d) [Module.Finite k B]

omit [GradedAlgebra ℬ] [Module.Finite k B] in
include hφ in
theorem unit_mem_zero : φ 1 ∈ ℬ 0 := hφ SetLike.GradedOne.one_mem

/-- The corner `B φ(1)` as a graded projective `B`-module. -/
private def cornerProj : GProj ℬ :=
  GProj.ofIdempotent (φ 1) (unit_mul_unit φ) (unit_mem_zero 𝒜 ℬ φ hφ)

local notation "cornerGr" => Graded.submodule ℬ (lIdeal (φ 1))

@[instance_reducible] private def cornerDecomposition : Decomposition cornerGr :=
  (cornerProj 𝒜 ℬ φ hφ).decomposition

omit [GradedAlgebra 𝒜] [Module.Finite k B] in
include hφ in
private theorem cornerGradedSMulOp : SetLike.GradedSMul (oppositeGrade 𝒜) cornerGr where
  smul_mem {l d} r z hr hz := by
    change z.val * φ r.unop ∈ ℬ (l + d)
    rw [show l + d = d + l from add_comm l d]
    exact SetLike.GradedMul.mul_mem hz (hφ hr)

omit [Algebra k A] in
private theorem finite_corner : Module.Finite k (Corner φ) :=
  Module.Finite.of_injective ((lIdeal (φ 1)).subtype.restrictScalars k) Subtype.val_injective

/-- **Graded induction along `φ`**: `IndK k N φ = B φ(1) ⊗_A N` for a finite-dimensional graded
`A`-module `N`, with the balanced tensor product grading (the corner `B φ(1)` graded by `B`). -/
def GFin.indAlong (N : GFin 𝒜) : GFin ℬ :=
  letI := cornerScalarTowerOp hk (B := B)
  letI := finite_corner (k := k) φ
  letI := cornerDecomposition 𝒜 ℬ φ hφ
  letI : SetLike.GradedSMul ℬ cornerGr := (cornerProj 𝒜 ℬ φ hφ).gradedSMul
  letI := cornerGradedSMulOp 𝒜 ℬ φ hφ
  GFin.ofLinearEquiv (GFin.induce 𝒜 ℬ cornerGr N) (IndK.balancedEquiv hk N.carrier)

variable {𝒜 ℬ φ hk hφ}

theorem GFin.mem_indAlong_grading (N : GFin 𝒜) {d : ℤ} {x : IndK k N.carrier φ} :
    x ∈ (GFin.indAlong 𝒜 ℬ φ hk hφ N).grading d ↔
      IndK.balancedEquiv hk N.carrier x ∈
        (letI := cornerScalarTowerOp hk (B := B)
         letI := finite_corner (k := k) φ
         letI := cornerDecomposition 𝒜 ℬ φ hφ
         letI : SetLike.GradedSMul ℬ cornerGr := (cornerProj 𝒜 ℬ φ hφ).gradedSMul
         letI := cornerGradedSMulOp 𝒜 ℬ φ hφ
         GFin.induce 𝒜 ℬ cornerGr N).grading d :=
  GFin.mem_ofLinearEquiv_grading _ _

/-- `z ⊗ n` has degree `deg z + deg n`. -/
theorem GFin.tmul_mem_indAlong (N : GFin 𝒜) {i j : ℤ} {z : Corner φ} {n : N.carrier}
    (hz : z.val ∈ ℬ i) (hn : n ∈ N.grading j) :
    (IndK.tmul z n : IndK k N.carrier φ) ∈ (GFin.indAlong 𝒜 ℬ φ hk hφ N).grading (i + j) := by
  rw [GFin.mem_indAlong_grading, IndK.balancedEquiv_tmul]
  let := cornerScalarTowerOp hk (B := B)
  let := cornerDecomposition 𝒜 ℬ φ hφ
  exact tmul_mem_balancedGrading (B := B) (A := A) (ℳ := cornerGr) (𝒩 := N.grading) hz hn

/-- A `k`-linear map out of `IndK k N φ` raising the degree of each homogeneous `z ⊗ n` by `a`
raises every degree by `a`. -/
theorem GFin.indAlong_map_mem (N : GFin 𝒜) {X : Type*} [AddCommGroup X] [Module k X]
    (𝒳 : ℤ → Submodule k X) (a : ℤ) (f : IndK k N.carrier φ →ₗ[k] X)
    (hf : ∀ ⦃i j : ℤ⦄ ⦃z : Corner φ⦄ ⦃n : N.carrier⦄, z.val ∈ ℬ i → n ∈ N.grading j →
      f (IndK.tmul z n) ∈ 𝒳 (i + j + a))
    ⦃d : ℤ⦄ ⦃x : IndK k N.carrier φ⦄ (hx : x ∈ (GFin.indAlong 𝒜 ℬ φ hk hφ N).grading d) :
    f x ∈ 𝒳 (d + a) := by
  rw [GFin.mem_indAlong_grading] at hx
  let := cornerScalarTowerOp hk (B := B)
  let := cornerDecomposition 𝒜 ℬ φ hφ
  have := balancedGrading_map_mem (B := B) (A := A) (ℳ := cornerGr) (𝒩 := N.grading)
    (Graded.shift 𝒳 (-a)) ((f.restrictScalars k).comp
      ((IndK.balancedEquiv hk N.carrier).symm.restrictScalars k).toLinearMap)
    (fun i j z n hz hn => by
      change f ((IndK.balancedEquiv hk N.carrier).symm (BalancedTensor.tmul z n)) ∈
        𝒳 (i + j - -a)
      rw [sub_neg_eq_add]
      exact hf hz hn) hx
  change f ((IndK.balancedEquiv hk N.carrier).symm (IndK.balancedEquiv hk N.carrier x)) ∈
    𝒳 (d - -a) at this
  rwa [LinearEquiv.symm_apply_apply, sub_neg_eq_add] at this

end Induction

end Categorification.Graded
