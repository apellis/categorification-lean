/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.InductionAlongGrading
import Categorification.Algebra.Graded.UpResolution
import Categorification.Algebra.Graded.HomogeneousLayerCount
import Categorification.Algebra.InductionAlongExact
import Categorification.Algebra.InductionAlongAssoc
import Categorification.WeightedKLR.Induction.K0

/-!
# Graded induction of up-resolutions

Let `φ : A → B` be a non-unital map of finite-dimensional graded algebras, preserving degrees,
whose corner `B φ(1)` is projective as a right `A`-module. Graded induction
`N ↦ B φ(1) ⊗_A N` (`GFin.indAlong`) is then exact and carries projectives to projectives, so it
carries up-resolutions to up-resolutions (`GFin.UpResolution.indAlong`), with the bound
shifted by a lower bound of the degrees of `B`.

This is the step of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, proof of Proposition 7.6, in which induction along a black strand at the
right maps a resolution of `S(N)` to a resolution of `Fᵢ S(N)`, in graded form.

## Main definitions and results

* `GFin.indAlongMap` : graded induction of a degree-preserving map.
* `GFin.ShortExact.indAlong` : graded induction of a short exact sequence.
* `GFin.Iso.indAlong` : graded induction of an isomorphism.
* `GFin.indAlong_grading_eq_bot` : `B φ(1) ⊗_A N` vanishes below `b + m` when `B` vanishes
  below `b` and `N` below `m`.
* `GFin.UpResolution.indAlong` : graded induction of an up-resolution.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum InductionAlong MulOpposite

universe u

variable {k : Type u} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  {φ : A →ₙ+* B} {hk : ∀ (c : k) (t : A), φ (c • t) = c • φ t}
  {hφ : ∀ {d : ℤ} {x : A}, x ∈ 𝒜 d → φ x ∈ ℬ d} [Module.Finite k B]

namespace GFin

local notation "ind" => GFin.indAlong 𝒜 ℬ φ hk hφ

/-- Graded induction of an `A`-linear map. -/
abbrev indAlongMap {N N' : GFin 𝒜} (g : N.carrier →ₗ[A] N'.carrier) :
    (ind N).carrier →ₗ[B] (ind N').carrier :=
  Ind.map (φ := φ) g

theorem indAlongMap_tmul {N N' : GFin 𝒜} (g : N.carrier →ₗ[A] N'.carrier) (z : Corner φ)
    (n : N.carrier) :
    indAlongMap (hk := hk) (hφ := hφ) g (IndK.tmul (k := k) z n) = IndK.tmul (k := k) z (g n) := rfl

/-- Graded induction of a degree-preserving map preserves degrees. -/
theorem preservesGrading_indAlongMap {N N' : GFin 𝒜} {g : N.carrier →ₗ[A] N'.carrier}
    (hg : PreservesGrading N.grading N'.grading g) :
    PreservesGrading (ind N).grading (ind N').grading
      (indAlongMap (hk := hk) (hφ := hφ) g) := by
  intro d x hx
  have := GFin.indAlong_map_mem (hk := hk) (hφ := hφ) N (ind N').grading 0
    ((indAlongMap (hk := hk) (hφ := hφ) g).restrictScalars k)
    (fun i j z n hz hn => by
      rw [add_zero]
      exact GFin.tmul_mem_indAlong (hk := hk) (hφ := hφ) N' hz (hg hn)) hx
  rwa [add_zero] at this

/-- Graded induction of an isomorphism. -/
def Iso.indAlong {N N' : GFin 𝒜} (e : N.Iso N') : (ind N).Iso (ind N') where
  toLinearEquiv := Ind.mapEquiv (φ := φ) e.toLinearEquiv
  map_mem' _ _ hx := preservesGrading_indAlongMap (hk := hk) (hφ := hφ)
    (g := e.toLinearEquiv.toLinearMap) (fun _ _ hx => e.map_mem' hx) hx
  symm_map_mem' _ _ hx := preservesGrading_indAlongMap (hk := hk) (hφ := hφ)
    (g := e.toLinearEquiv.symm.toLinearMap) (fun _ _ hx => e.symm_map_mem' hx) hx

/-- **Graded induction of a short exact sequence**, along `φ` with projective corner. -/
def ShortExact.indAlong [Module.Projective Aᵐᵒᵖ (Corner φ)] {K P N : GFin 𝒜}
    (S : ShortExact K P N) : ShortExact (ind K) (ind P) (ind N) where
  f := indAlongMap S.f
  g := indAlongMap S.g
  preservesGrading_f := preservesGrading_indAlongMap S.preservesGrading_f
  preservesGrading_g := preservesGrading_indAlongMap S.preservesGrading_g
  injective := Ind.map_injective (φ := φ) S.injective
  surjective := Ind.map_surjective (φ := φ) S.surjective
  exact := Ind.map_exact (φ := φ) S.exact

/-- `B φ(1) ⊗_A N` vanishes in degrees `< b + m` if `B` vanishes in degrees `< b` and `N` in
degrees `< m`. -/
theorem indAlong_grading_eq_bot (N : GFin 𝒜) {b m : ℤ} (hb : ∀ i, i < b → ℬ i = ⊥)
    (hm : ∀ j, j < m → N.grading j = ⊥) (d : ℤ) (hd : d < b + m) : (ind N).grading d = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  let 𝒳 : ℤ → Submodule k (ind N).carrier := fun e => if e < b + m then ⊥ else ⊤
  have key := GFin.indAlong_map_mem (hk := hk) (hφ := hφ) N 𝒳 0 LinearMap.id
    (fun i j z n hz hn => by
      by_cases he : i + j + 0 < b + m
      · have h0 : IndK.tmul (k := k) z n = 0 := by
          by_cases hi : i < b
          · have : z = 0 := Subtype.ext (by
              have := hz; rw [hb i hi] at this; exact (Submodule.mem_bot k).1 this)
            rw [this]
            exact Ind.zero_tmul n
          · have : n = 0 := by
              have := hn; rw [hm j (by omega)] at this; exact (Submodule.mem_bot k).1 this
            rw [this]
            exact Ind.tmul_zero z
        change IndK.tmul (k := k) z n ∈ 𝒳 (i + j + 0)
        rw [h0]
        exact Submodule.zero_mem _
      · have h𝒳 : 𝒳 (i + j + 0) = ⊤ := by simp only [𝒳, he, ↓reduceIte]
        rw [h𝒳]
        exact Submodule.mem_top) hx
  simp only [𝒳, add_zero, hd, ↓reduceIte] at key
  exact key

/-- A finite-dimensional graded algebra vanishes in all degrees below some `b`. -/
theorem exists_grade_eq_bot_of_lt : ∃ b : ℤ, ∀ i, i < b → ℬ i = ⊥ := by
  obtain ⟨F, hF⟩ := exists_finset_grade_eq_bot (ℳ := ℬ)
  refine ⟨if h : F.Nonempty then F.min' h else 0, fun i hi => hF i fun hiF => ?_⟩
  have hne : F.Nonempty := ⟨i, hiF⟩
  simp only [hne, dite_true] at hi
  exact absurd (F.min'_le i hiF) (not_le.2 hi)

namespace UpResolution

variable [Module.Finite k A] [Module.Projective Aᵐᵒᵖ (Corner φ)]

/-- **Graded induction of an up-resolution** along `φ` with projective corner: if `B` vanishes
in degrees `< b`, an up-resolution of `N` with bound `c` induces one of `B φ(1) ⊗_A N` with
bound `c - b`. Its terms are the induced terms. -/
def indAlong {N : GFin 𝒜} {c : ℤ} (R : UpResolution N c) {b : ℤ}
    (hb : ∀ i, i < b → ℬ i = ⊥) : UpResolution (ind N) (c - b) where
  syz n := ind (R.syz n)
  term n := ind (R.term n)
  projective n := haveI := R.projective n; Ind.projective φ (R.term n).carrier
  iso := R.iso.indAlong
  ses n := (R.ses n).indAlong
  vanish n j hj := indAlong_grading_eq_bot (R.term n) hb (m := n - c)
    (fun j hj => R.vanish n j hj) j (by omega)

omit [Module.Finite k A] in
theorem indAlong_term {N : GFin 𝒜} {c : ℤ} (R : UpResolution N c) {b : ℤ}
    (hb : ∀ i, i < b → ℬ i = ⊥) (n : ℕ) :
    (R.indAlong (φ := φ) (hk := hk) (hφ := hφ) hb).term n = ind (R.term n) := rfl

end UpResolution

namespace UpResolution

/-! ### The terms of the operations on up-resolutions -/

variable {N N' K M L : GFin 𝒜} {c c' : ℤ}

omit [GradedAlgebra 𝒜] in
theorem mono_term (R : UpResolution N c) (h : c ≤ c') (n : ℕ) :
    (R.mono h).term n = R.term n := rfl

omit [GradedAlgebra 𝒜] in
theorem congr_term (R : UpResolution N c) (e : N.Iso N') (n : ℕ) :
    (R.congr e).term n = R.term n := rfl

omit [GradedAlgebra 𝒜] in
theorem shift_term (R : UpResolution N c) (a : ℤ) (n : ℕ) :
    (R.shift a).term n = (R.term n).shift a := rfl

/-- The term `0` of the cone step is `P_0(M)`. -/
theorem ofQuotient_term_zero (S : ShortExact K M L) (RK : UpResolution K c)
    (RM : UpResolution M c) : (ofQuotient S RK RM).term 0 = RM.term 0 := rfl

/-- The term `n + 1` of the cone step is `P_{n+1}(M) ⊕ P_n(K)`. -/
theorem ofQuotient_term_succ (S : ShortExact K M L) (RK : UpResolution K c)
    (RM : UpResolution M c) (n : ℕ) :
    (ofQuotient S RK RM).term (n + 1) = (RM.term (n + 1)).prod (RK.term n) := rfl

end UpResolution

end GFin

end Categorification.Graded
