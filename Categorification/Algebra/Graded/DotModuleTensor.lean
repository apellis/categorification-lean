/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.IdealTensor
import Categorification.Algebra.Graded.TensorHomDuality

/-!
# The left module `Ṅ` of a right module and tensoring a cyclic projective with it

Let `(A, 𝒜)` be a `ℤ`-graded algebra over a field `k` with a degree-preserving anti-involution
`ψ` (`GradedAntiInvolution 𝒜`). For a right `A`-module `N`, B. Webster, *Knot invariants and
higher representation theory*, arXiv:1309.3796v3, §5.2, writes `Ṅ` for the left `A`-module
obtained by twisting the action by the anti-automorphism `a ↦ ȧ` of §4.1: `a · n = n ȧ`
(the mirror of the twist `Twist ψ M` of a left module, `TwistTensor`). Webster's evaluation
functor of Definition 7.4 is `- ⊗_{T} L̇`.

For an idempotent `e` of degree `0` with `ψ e = e`, tensoring the cyclic right projective `e A`
with `Ṅ` is cutting `N` by `e`:

  `e A ⊗_A Ṅ ≅ N e`,   `p ⊗ n ↦ n ψ(p)`,

a degree-preserving isomorphism (`ofIdempotentDotEquiv`). Hence
`gdim (e A ⊗_A Ṅ) = gdim HOM(e A, N)` (`gdimPoly_ofIdempotent_dot`,
`gdimPoly_ofIdempotent_dot_eq_projectiveHomPolynomial`): on these projectives the functional
`[P] ↦ gdim (P ⊗_A Ṅ)` is the class functional `[P] ↦ gdim HOM(P, N)` of `N`.

## Main definitions and results

* `DotModule ψ N` : the left module `Ṅ` (`a · n = n ψ(a)`), graded as `N` (`dotGrading`).
* `ofIdempotentDotEquiv` : `e A ⊗_A Ṅ ≃ N e` for `ψ e = e`.
* `gdimPoly_ofIdempotent_dot` : `gdim (e A ⊗_A Ṅ) = gdim (N e)`.
* `gdimPoly_ofIdempotent_dot_eq_projectiveHomPolynomial` : `gdim (e A ⊗_A Ṅ) = gdim HOM(e A, N)`.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum MulOpposite BalancedTensor

section Dot

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

/-- Webster's left module `Ṅ` of a right module `N`: the action twisted by the anti-involution
`ψ`, `a · n = n ψ(a)` (arXiv:1309.3796v3, §5.2). A type synonym for `N`. -/
def DotModule (_ψ : GradedAntiInvolution 𝒜) (N : Type*) : Type _ := N

namespace DotModule

variable (ψ : GradedAntiInvolution 𝒜) (N : Type*) [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N]

instance : AddCommGroup (DotModule ψ N) := inferInstanceAs (AddCommGroup N)
instance : Module k (DotModule ψ N) := inferInstanceAs (Module k N)

variable {ψ N}

/-- The identity `N → Ṅ`. -/
def of : N ≃ₗ[k] DotModule ψ N := LinearEquiv.refl k N

variable (ψ N) in
instance : SMul A (DotModule ψ N) := ⟨fun a n => of (op (ψ a) • of.symm n)⟩

/-- `a · n = n ψ(a)`. -/
theorem smul_of (a : A) (n : N) : (a • of n : DotModule ψ N) = of (op (ψ a) • n) := rfl

theorem smul_def (a : A) (n : DotModule ψ N) : a • n = of (op (ψ a) • of.symm n) := rfl

omit [Module Aᵐᵒᵖ N] in
@[simp] theorem of_symm_of (n : N) : (of.symm (of n : DotModule ψ N) : N) = n := rfl

variable (ψ N) in
instance : Module A (DotModule ψ N) where
  one_smul n := by
    change of (op (ψ 1) • of.symm n) = n
    rw [ψ.map_one, op_one, one_smul]; rfl
  mul_smul a b n := by
    change of (op (ψ (a * b)) • of.symm n) =
      of (op (ψ a) • of.symm (of (op (ψ b) • of.symm n)))
    rw [ψ.map_mul, op_mul, mul_smul]; rfl
  smul_zero a := by
    change of (op (ψ a) • of.symm 0) = 0
    rw [map_zero, smul_zero, map_zero]
  smul_add a n n' := by
    change of (op (ψ a) • of.symm (n + n')) = of (op (ψ a) • of.symm n) +
      of (op (ψ a) • of.symm n')
    rw [map_add, smul_add, map_add]
  add_smul a b n := by
    change of (op (ψ (a + b)) • of.symm n) = of (op (ψ a) • of.symm n) +
      of (op (ψ b) • of.symm n)
    rw [ψ.map_add, op_add, add_smul, map_add]
  zero_smul n := by
    change of (op (ψ 0) • of.symm n) = 0
    rw [ψ.map_zero, op_zero, zero_smul, map_zero]

variable (ψ N) in
instance [IsScalarTower k Aᵐᵒᵖ N] : IsScalarTower k A (DotModule ψ N) where
  smul_assoc c a n := by
    change (of (op (ψ (c • a)) • of.symm n) : DotModule ψ N) = of (c • (op (ψ a) • of.symm n))
    rw [ψ.map_smul, op_smul, smul_assoc]

end DotModule

variable (ψ : GradedAntiInvolution 𝒜) {N : Type*} [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N]

/-- The grading of `Ṅ`: that of `N`. -/
def dotGrading (ℳ : ℤ → Submodule k N) : ℤ → Submodule k (DotModule ψ N) := ℳ

omit [Module Aᵐᵒᵖ N] in
variable {ψ} in
@[simp] theorem of_mem_dotGrading {ℳ : ℤ → Submodule k N} {d : ℤ} {n : N} :
    (DotModule.of n : DotModule ψ N) ∈ dotGrading ψ ℳ d ↔ n ∈ ℳ d := Iff.rfl

instance (ℳ : ℤ → Submodule k N) [Decomposition ℳ] : Decomposition (dotGrading ψ ℳ) :=
  inferInstanceAs (Decomposition ℳ)

/-- The twisted left action on `Ṅ` is graded: `A_l · Ṅ_i ⊆ Ṅ_{l+i}`. -/
instance dotGrading_gradedSMul (ℳ : ℤ → Submodule k N)
    [SetLike.GradedSMul (oppositeGrade 𝒜) ℳ] : SetLike.GradedSMul 𝒜 (dotGrading ψ ℳ) where
  smul_mem {l i a n} ha hn := by
    have ha' : op (ψ a) ∈ oppositeGrade 𝒜 l := ψ.mem_grade ha
    change op (ψ a) • DotModule.of.symm n ∈ ℳ (l +ᵥ i)
    exact SetLike.GradedSMul.smul_mem ha' hn

end Dot

/-! ### `e A ⊗_A Ṅ ≅ N e` -/

section IdemDot

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] (ψ : GradedAntiInvolution 𝒜)
  {N : Type*} [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N] [IsScalarTower k Aᵐᵒᵖ N]
  {e : A} (he : IsIdempotentElem (op e)) (he0 : op e ∈ oppositeGrade 𝒜 0) (hψ : ψ e = e)

set_option hygiene false in
local notation "Pe" => (leftIdeal (op e) : Submodule Aᵐᵒᵖ Aᵐᵒᵖ)

omit [GradedAlgebra 𝒜] in
include hψ in
theorem op_psi_smul_mem_idemSubspace (p : Pe) (n : N) :
    op (ψ (unop (p : Aᵐᵒᵖ))) • n ∈ idemSubspace k N (op e) := by
  have hp : (p : Aᵐᵒᵖ) * op e = p := mem_leftIdeal.1 p.2
  have hp' : e * unop (p : Aᵐᵒᵖ) = unop (p : Aᵐᵒᵖ) := by
    have := congrArg unop hp
    rwa [unop_mul, unop_op] at this
  have h : ψ (unop (p : Aᵐᵒᵖ)) * e = ψ (unop (p : Aᵐᵒᵖ)) := by
    calc ψ (unop (p : Aᵐᵒᵖ)) * e = ψ (unop (p : Aᵐᵒᵖ)) * ψ e := by rw [hψ]
      _ = ψ (unop (p : Aᵐᵒᵖ)) := by rw [← ψ.map_mul, hp']
  rw [mem_idemSubspace, smul_smul, ← op_mul, h]

/-- The balanced bilinear map `(p, n) ↦ n ψ(p)` on `e A × Ṅ`. -/
def ofIdempotentDotBil : Pe →ₗ[k] DotModule ψ N →ₗ[k] idemSubspace k N (op e) where
  toFun p :=
    { toFun n := ⟨op (ψ (unop (p : Aᵐᵒᵖ))) • DotModule.of.symm n,
        op_psi_smul_mem_idemSubspace ψ hψ p _⟩
      map_add' n n' := Subtype.ext (smul_add _ _ _)
      map_smul' c n := Subtype.ext ((IsScalarTower.to_smulCommClass' (R := k) (A := Aᵐᵒᵖ)
        (M := N)).smul_comm _ c _) }
  map_add' p p' := LinearMap.ext fun n => Subtype.ext (by
    change op (ψ (unop ((p : Aᵐᵒᵖ) + p'))) • _ = op (ψ (unop (p : Aᵐᵒᵖ))) • _ +
      op (ψ (unop (p' : Aᵐᵒᵖ))) • _
    rw [unop_add, ψ.map_add, op_add, add_smul])
  map_smul' c p := LinearMap.ext fun n => Subtype.ext (by
    change op (ψ (unop (c • (p : Aᵐᵒᵖ)))) • _ = c • (op (ψ (unop (p : Aᵐᵒᵖ))) • _)
    rw [unop_smul, ψ.map_smul, op_smul, smul_assoc])

omit [GradedAlgebra 𝒜] in
theorem ofIdempotentDotBil_balanced (p : Pe) (a : A) (n : DotModule ψ N) :
    ofIdempotentDotBil ψ hψ (op a • p) n = ofIdempotentDotBil ψ hψ p (a • n) :=
  Subtype.ext (by
    change op (ψ (unop (op a * (p : Aᵐᵒᵖ)))) • DotModule.of.symm n =
      op (ψ (unop (p : Aᵐᵒᵖ))) • op (ψ a) • DotModule.of.symm n
    rw [unop_mul, unop_op, ψ.map_mul, op_mul, mul_smul])

/-- The generator `e` of `e A`. -/
def ofIdempotentGenerator : Pe :=
  ⟨op e, by rw [mem_leftIdeal, he.eq]⟩

/-- **`e A ⊗_A Ṅ ≅ N e`**, `p ⊗ n ↦ n ψ(p)`, for an idempotent `e` with `ψ e = e`. -/
def ofIdempotentDotEquiv :
    BalancedTensor k k A (Pe) (DotModule ψ N) ≃ₗ[k] idemSubspace k N (op e) :=
  LinearEquiv.ofLinearMap
    (lift (ofIdempotentDotBil ψ hψ) (ofIdempotentDotBil_balanced ψ hψ))
    { toFun n := tmul (ofIdempotentGenerator he) (DotModule.of (n : N))
      map_add' n n' := tmul_add _ _ _
      map_smul' c n := tmul_smul c _ _ }
    (LinearMap.ext fun n => Subtype.ext (by
      change op (ψ (unop (op e))) • (n : N) = n
      rw [unop_op, hψ]
      exact n.2))
    (ext fun p n => by
      change tmul (ofIdempotentGenerator he)
          (DotModule.of (op (ψ (unop (p : Aᵐᵒᵖ))) • DotModule.of.symm n)) = tmul p n
      have hn : (DotModule.of (op (ψ (unop (p : Aᵐᵒᵖ))) • DotModule.of.symm n) :
          DotModule ψ N) = unop (p : Aᵐᵒᵖ) • n := rfl
      rw [hn, ← op_smul_tmul]
      congr 1
      apply Subtype.ext
      change op (unop (p : Aᵐᵒᵖ)) * op e = p
      rw [op_unop]
      exact mem_leftIdeal.1 p.2)

omit [GradedAlgebra 𝒜] in
@[simp] theorem ofIdempotentDotEquiv_tmul (p : Pe) (n : N) :
    (ofIdempotentDotEquiv ψ he hψ (tmul p (DotModule.of n)) : N) =
      op (ψ (unop (p : Aᵐᵒᵖ))) • n := rfl

variable (ℳ : ℤ → Submodule k N) [Decomposition ℳ] [SetLike.GradedSMul (oppositeGrade 𝒜) ℳ]

include he he0 hψ in
/-- **`gdim (e A ⊗_A Ṅ) = gdim (N e)`** for an idempotent `e` of degree zero with `ψ e = e`. -/
theorem gdimPoly_ofIdempotent_dot :
    gdimPoly (balancedGrading k A (Graded.submodule (oppositeGrade 𝒜) (Pe))
      (dotGrading ψ ℳ)) = gdimPoly (idem ℳ (op e)) := by
  let := submoduleDecomposition (oppositeGrade 𝒜) (leftIdeal_isHomogeneous he0)
  let := balancedDecomposition (B := k) (ℳ := Graded.submodule (oppositeGrade 𝒜) (Pe))
    (𝒩 := dotGrading ψ ℳ) 𝒜 (op_smul_mem_of_mem 𝒜 (Graded.submodule (oppositeGrade 𝒜) (Pe)))
  let := idemDecomposition ℳ he0
  refine gdimPoly_congr (GradedEquiv.ofPreserves (A := k) (ofIdempotentDotEquiv ψ he hψ)
    fun d x hx => ?_)
  refine balancedGrading_map_mem (fun d => idem ℳ (op e) d)
    (ofIdempotentDotEquiv ψ he hψ).toLinearMap (fun i j p n hp hn => ?_) hx
  change op (ψ (unop (p : Aᵐᵒᵖ))) • DotModule.of.symm n ∈ ℳ (i + j)
  have hp' : op (ψ (unop (p : Aᵐᵒᵖ))) ∈ oppositeGrade 𝒜 i := ψ.mem_grade hp
  exact SetLike.GradedSMul.smul_mem hp' (show DotModule.of.symm n ∈ ℳ j from hn)

include hψ in
/-- **`gdim (e A ⊗_A Ṅ) = gdim HOM(e A, N)`**: on the cyclic projective `e A` (`ψ e = e`), the
functional `[P] ↦ gdim (P ⊗_A Ṅ)` is the class functional of `N`. -/
theorem gdimPoly_ofIdempotent_dot_eq_projectiveHomPolynomial [Module.Finite k Aᵐᵒᵖ]
    (M : GFin (oppositeGrade 𝒜)) :
    gdimPoly (balancedGrading k A (Graded.submodule (oppositeGrade 𝒜) (Pe))
      (dotGrading ψ M.grading)) =
      projectiveHomPolynomial (oppositeGrade 𝒜) M (K0.of (GProj.ofIdempotent (op e) he he0)) :=
  (gdimPoly_ofIdempotent_dot ψ he he0 hψ M.grading).trans
    (projectiveHomPolynomial_ofIdempotent _ M he he0).symm

end IdemDot

end Categorification.Graded
