/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.InductionAlongResolution
import Categorification.Algebra.Graded.Idempotent

/-!
# Graded induction of a cyclic projective `A e`

For a degree-preserving non-unital map `φ : A → B` and an idempotent `e ∈ A_0`, graded induction
along `φ` takes `A e` to `B φ(e)`, by `z ⊗ a ↦ z φ(a)`, with no shift
(`GFin.indAlongOfIdempotentIso`). This is the graded form of `Fᵢ (T^λ e(s)) ≅ T^λ e(s i)` in
B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6 and the
proof of Proposition 7.6.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum InductionAlong MulOpposite

universe u

variable {k : Type u} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  {φ : A →ₙ+* B} {hk : ∀ (c : k) (t : A), φ (c • t) = c • φ t}
  {hφ : ∀ {d : ℤ} {x : A}, x ∈ 𝒜 d → φ x ∈ ℬ d} [Module.Finite k A] [Module.Finite k B]

namespace GFin

variable {e : A}

theorem mul_map_mem_leftIdeal (z : Corner φ) (a : leftIdeal e) :
    z.1 * φ a.1 ∈ leftIdeal (φ e) := by
  rw [mem_leftIdeal, mul_assoc, ← map_mul, mem_leftIdeal.1 a.2]

/-- `B φ(1) ⊗_A A e → B φ(e)`, `z ⊗ a ↦ z φ(a)`. -/
def indLeftIdealMap : IndK k (leftIdeal e) φ →ₗ[B] leftIdeal (φ e) :=
  Ind.lift (fun z a => ⟨z.1 * φ a.1, mul_map_mem_leftIdeal z a⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun z a a' => Subtype.ext (by
      change z.1 * φ (a.1 + a'.1) = z.1 * φ a.1 + z.1 * φ a'.1
      rw [map_add, mul_add]))
    (fun z a n => Subtype.ext (by
      change z.1 * φ a * φ n.1 = z.1 * φ (a * n.1)
      rw [map_mul, mul_assoc]))
    (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))

theorem mem_corner_of_mem_leftIdeal {w : B} (hw : w ∈ leftIdeal (φ e)) : w ∈ lIdeal (φ 1) := by
  rw [mem_lIdeal]
  rw [mem_leftIdeal] at hw
  rw [← hw, mul_assoc, ← map_mul, mul_one]

/-- `B φ(e) → B φ(1) ⊗_A A e`, `w ↦ w ⊗ e`. -/
def indLeftIdealInv (he : IsIdempotentElem e) : leftIdeal (φ e) →ₗ[B] IndK k (leftIdeal e) φ where
  toFun w := IndK.tmul ⟨w.1, mem_corner_of_mem_leftIdeal w.2⟩ ⟨e, he.eq⟩
  map_add' w w' := by
    change Ind.tmul _ _ = Ind.tmul _ _ + Ind.tmul _ _
    exact Ind.add_tmul (N := ↥(leftIdeal e)) (φ := φ)
      (⟨w.1, mem_corner_of_mem_leftIdeal w.2⟩ : Corner φ) ⟨w'.1, mem_corner_of_mem_leftIdeal w'.2⟩
      ⟨e, he.eq⟩
  map_smul' b w := by
    change Ind.tmul _ _ = b • Ind.tmul _ _
    exact (Ind.smul_tmul (N := ↥(leftIdeal e)) (φ := φ) b
      (⟨w.1, mem_corner_of_mem_leftIdeal w.2⟩ : Corner φ) ⟨e, he.eq⟩).symm

/-- **Induction of `A e`**: `B φ(1) ⊗_A A e ≅ B φ(e)`. -/
def indLeftIdealEquiv (he : IsIdempotentElem e) : IndK k (leftIdeal e) φ ≃ₗ[B] leftIdeal (φ e) :=
  LinearEquiv.ofLinearMap (indLeftIdealMap (k := k)) (indLeftIdealInv he)
    (LinearMap.ext fun w => Subtype.ext w.2)
    (Ind.ext fun z a => by
      change IndK.tmul (k := k) ⟨z.1 * φ a.1, _⟩ ⟨e, he.eq⟩ = Ind.tmul z a
      have h1 : (⟨z.1 * φ a.1, mem_corner_of_mem_leftIdeal (mul_map_mem_leftIdeal z a)⟩ :
          Corner φ) = op a.1 • z := rfl
      change Ind.tmul _ _ = _
      rw [h1, Ind.op_smul_tmul]
      congr 1
      exact Subtype.ext (mem_leftIdeal.1 a.2))

omit [Algebra k A] [Module.Finite k A] [Module.Finite k B] in
theorem indLeftIdealEquiv_tmul (he : IsIdempotentElem e) (z : Corner φ) (a : leftIdeal e) :
    (indLeftIdealEquiv (k := k) he (IndK.tmul z a)).1 = z.1 * φ a.1 := rfl

/-- **Graded induction of `A e`**: `B φ(1) ⊗_A A e ≅ B φ(e)` preserves degrees. -/
def indAlongOfIdempotentIso (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0) :
    (GFin.indAlong 𝒜 ℬ φ hk hφ (GProj.ofIdempotent e he he0).toGFin).Iso
      (GProj.ofIdempotent (φ e) (he.map φ) (hφ he0)).toGFin :=
  GradedEquiv.ofPreserves (indLeftIdealEquiv he) fun _ _ hx => by
    have := GFin.indAlong_map_mem (hk := hk) (hφ := hφ) (GProj.ofIdempotent e he he0).toGFin
      (GProj.ofIdempotent (φ e) (he.map φ) (hφ he0)).toGFin.grading 0
      { toFun := indLeftIdealEquiv (k := k) he
        map_add' := map_add _
        map_smul' := fun c x => by
          change indLeftIdealEquiv (k := k) he (algebraMap k B c • x) = c • _
          exact ((indLeftIdealEquiv (k := k) he).map_smul (algebraMap k B c) x).trans
            (Subtype.ext (Algebra.smul_def c _).symm) }
      (fun i j z a hz ha => by
        rw [add_zero]
        change z.1 * φ a.1 ∈ ℬ (i + j)
        exact SetLike.GradedMul.mul_mem hz (hφ ha)) hx
    rw [add_zero] at this
    exact this

omit [Algebra k A] [Module.Finite k A] [Module.Finite k B] in
/-- Equal idempotents give isomorphic graded projectives. -/
def ofIdempotentCongrIso {e' : B} (h : φ e = e') (he : IsIdempotentElem (φ e))
    (he' : IsIdempotentElem e') (he0 : φ e ∈ ℬ 0) (he0' : e' ∈ ℬ 0) :
    (GProj.ofIdempotent (φ e) he he0).toGFin.Iso (GProj.ofIdempotent e' he' he0').toGFin := by
  subst h
  exact GradedEquiv.refl _

/-- **Graded induction of `A e`**, with the image idempotent written as `e'`:
`B φ(1) ⊗_A A e ≅ B e'` when `φ(e) = e'`. -/
def indAlongOfIdempotentIsoOfEq (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0) {e' : B}
    (h : φ e = e') (he' : IsIdempotentElem e') (he0' : e' ∈ ℬ 0) :
    (GFin.indAlong 𝒜 ℬ φ hk hφ (GProj.ofIdempotent e he he0).toGFin).Iso
      (GProj.ofIdempotent e' he' he0').toGFin :=
  (indAlongOfIdempotentIso he he0).trans
    (ofIdempotentCongrIso h (he.map φ) he' (hφ he0) he0')

omit [Module.Finite k A] in
/-- An `A`-linear isomorphism `A e ≅ M` that sends the generator `e` into degree zero is an
isomorphism of graded modules. -/
def ofIdempotentIsoOfGenerator {e : A} (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0) (M : GFin 𝒜)
    (g : leftIdeal e ≃ₗ[A] M.carrier) (hg : g ⟨e, he.eq⟩ ∈ M.grading 0) :
    (GProj.ofIdempotent e he he0).toGFin.Iso M :=
  GradedEquiv.ofPreserves g fun d (x : leftIdeal e) hx => by
    have hx' : x = (x : A) • (⟨e, he.eq⟩ : leftIdeal e) := Subtype.ext x.2.symm
    have h := M.gradedSMul.smul_mem (i := d) (j := 0) (show (x : A) ∈ 𝒜 d from hx) hg
    rw [vadd_eq_add, add_zero, ← map_smul, ← hx'] at h
    exact h

end GFin

end Categorification.Graded
