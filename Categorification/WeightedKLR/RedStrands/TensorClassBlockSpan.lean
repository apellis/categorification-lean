/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.TensorClassFunctional
import Categorification.WeightedKLR.RedStrands.TensorFactorSeparation
import Categorification.Algebra.Graded.IndecClassFinite
import Categorification.WeightedKLR.RedStrands.TensorFormUnique

/-!
# The span of one black content and class functionals on it

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Theorem 4.38
and Proposition 4.33. Let `V_λ` be the ordered tensor product with Webster's form `B`, and let
`η'` identify `K₀` of graded right projective `T^λ`-modules (all black contents) with the integral
lattice (`rightTensorModuleEquiv`). For a black content `ν`, `blockSpan ν` is the `ℚ(v)`-span of
the classes of the projectives of content `ν`.

* `orderedForm_eta_lof_eq_zero_left`, `orderedForm_eta_lof_eq_zero_right`: classes of different
  black contents are orthogonal for `B` (Lemma 4.36: `B(η Q, η P) = gdim HOM(P, Q)`).
* `eq_zero_of_mem_blockSpan`: `B` is nondegenerate on `blockSpan ν` against the classes of
  content `ν`.
* `mem_blockSpan_of_orderedForm`: a vector orthogonal to every class with zero `ν`-component is
  in `blockSpan ν`.
* `exists_classFunctional_eq_sum`: on `blockSpan ν`, the class functional of a finite-dimensional
  module `N` (`classFunctional`, the class of `N` read through `[P] ↦ gdim HOM(P, N)`) is a
  finite combination `w ↦ Σ_b r_b \overline{B(w, η [P_b])}` over the indecomposable projectives
  `P_b`, of which there are finitely many (`GProj.IndecClass.finite`).

The last statement is the linear algebra behind the convergence of Euler characteristics of
infinite resolutions in `CupCap.homSeries_eq_classFunctional`.
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open KLR KLRAlgebra KLGamma Categorification.Graded QuantumGroup QuantumGroup.UDot
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF
open scoped RatFunc

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
local notation "LP" => LaurentPolynomial ℤ
local notation "𝕂" => RatFunc ℚ
local notation "series" => algebraMap 𝕂 (LaurentSeries ℚ)
local instance blockSpanInst : NeZero (RatFunc.X : 𝕂) := ⟨RatFunc.X_ne_zero⟩

section Abstract

variable {V : Type*} [AddCommGroup V] [Module 𝕂 V]

/-- **A linear functional vanishing on the common kernel of finitely many sesquilinear
evaluations is a combination of them**: if `f w = 0` whenever `B(w, y_i) = 0` for all `i`
(`w ∈ W`), then `f w = Σ_i r_i \overline{B(w, y_i)}` on `W`. -/
theorem exists_eq_sum_bar_of_ker_le (B : V →ₛₗ[barRingHom] V →ₗ[𝕂] 𝕂) {ι : Type*} [Fintype ι]
    (y : ι → V) (W : Submodule 𝕂 V) (f : V →ₗ[𝕂] 𝕂)
    (h : ∀ w ∈ W, (∀ i, B w (y i) = 0) → f w = 0) :
    ∃ r : ι → 𝕂, ∀ w ∈ W, f w = ∑ i, r i * RatFunc.bar (B w (y i)) := by
  classical
  let g : W →ₗ[𝕂] ι → 𝕂 :=
    { toFun := fun w i => RatFunc.bar (B w (y i))
      map_add' := fun w w' => by
        funext i
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Pi.add_apply]
      map_smul' := fun a w => by
        funext i
        simp only [SetLike.val_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          map_mul, RingHom.id_apply, Pi.smul_apply]
        change RatFunc.bar (RatFunc.bar a) * _ = _
        rw [RatFunc.bar_bar] }
  have hle : LinearMap.ker g ≤ LinearMap.ker (f.comp W.subtype) := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    refine h w w.2 fun i => ?_
    have := congrFun hw i
    change RatFunc.bar (B w (y i)) = 0 at this
    rw [← RatFunc.bar_bar (B w (y i)), this, map_zero]
  let h₀ := (LinearMap.ker g).liftQ (f.comp W.subtype) hle ∘ₗ
    (g.quotKerEquivRange).symm.toLinearMap
  obtain ⟨H, hH⟩ := LinearMap.exists_extend h₀
  refine ⟨fun i => H (fun j => if i = j then 1 else 0), fun w hw => ?_⟩
  have e₁ : f w = h₀ ⟨g ⟨w, hw⟩, LinearMap.mem_range_self g _⟩ := by
    simp only [h₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    exact (LinearMap.congr_fun (Submodule.liftQ_mkQ _ _ hle) ⟨w, hw⟩).symm
  rw [e₁, ← hH, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  rfl

end Abstract

variable {I : Type} {k Y : Type*} [DecidableEq I] [Field k] [AddCommGroup Y] [Finite I]
    {Q : I → I → MvPolynomial (Fin 2) k} (C : CartanDatum I) (hQ : IsRouquierQ C Q)
    {R : C.toLusztig.RootDatum Y} (hR : R.IsXRegular) {ℓ : ℕ} (Λ : Fin ℓ → I →₀ ℕ)
    (wt : Fin ℓ → Dom R) (hwt : ∀ r i, (Λ r i : ℤ) = (wt r).1 (R.coroot i))

local notation "G" =>
  stendhalGradingDatum Λ hQ.gradingDatum (fun i => C.dot i i / 2) (dotDegree C hQ)
local notation "Kr" => rightTensorProjectiveGroup C hQ Λ
local notation "Mr" => DirectSum (Multiset I) (rightTensorProjectiveGroup C hQ Λ)
local notation "η'" => rightTensorModuleEquiv C hQ hR Λ wt hwt
local notation "B" => TensorPairing.orderedForm hR wt
local notation "lofr" ν => DirectSum.lof LP (Multiset I) (rightTensorProjectiveGroup C hQ Λ) ν

variable [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ]

private local instance blockSpanGdim (ν : Multiset I) : HasGdim (tensorProductGrade G ν) := by
  let := tensorProductAlgebra_finite Λ ν hQ
  exact HasGdim.of_finiteDimensional _

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
private theorem orderedForm_eq_zero_of_homForm {x y : Mr}
    (h : rightTensorProjectiveHomForm C hQ Λ x y = 0) :
    B (η' y : TensorSpace wt) (η' x) = 0 := by
  have h' := rightTensorModuleEquiv_homForm C hQ hR Λ wt hwt x y
  rw [h, map_zero] at h'
  exact (algebraMap 𝕂 (LaurentSeries ℚ)).injective (by rw [← h', map_zero])

omit [Finite I] [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
private theorem rightHomForm_of (ν : Multiset I) (a : Kr ν) (y : Mr) :
    rightTensorProjectiveHomForm C hQ Λ (DirectSum.of _ ν a) y =
      K0.homForm (oppositeGrade (tensorProductGrade G ν)) a (y ν) := by
  unfold rightTensorProjectiveHomForm
  rw [DirectSum.toAddMonoid_of]
  rfl

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
/-- Classes of different black contents are orthogonal: `B(η m, η [P]) = 0` when `[P]` has
content `ν` and `m` has zero `ν`-component. -/
theorem orderedForm_eta_lof_eq_zero_left (ν : Multiset I) (a : Kr ν) {m : Mr} (hm : m ν = 0) :
    B (η' m : TensorSpace wt) (η' ((lofr ν) a)) = 0 := by
  refine orderedForm_eq_zero_of_homForm C hQ hR Λ wt hwt ?_
  rw [DirectSum.lof_eq_of, rightHomForm_of, hm, map_zero]

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
/-- Classes of different black contents are orthogonal: `B(η [P], η m) = 0` when `[P]` has
content `ν` and `m` has zero `ν`-component. -/
theorem orderedForm_eta_lof_eq_zero_right (ν : Multiset I) (a : Kr ν) {m : Mr} (hm : m ν = 0) :
    B (η' ((lofr ν) a) : TensorSpace wt) (η' m) = 0 := by
  classical
  refine orderedForm_eq_zero_of_homForm C hQ hR Λ wt hwt ?_
  rw [← DirectSum.sum_support_of m, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_eq_zero fun ν' hν' => ?_
  have hne : ν' ≠ ν := by
    rintro rfl
    exact (DFinsupp.mem_support_iff.1 hν') hm
  rw [rightHomForm_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne, map_zero]

/-- The `ℚ(v)`-span of the classes of graded right projectives of black content `ν`. -/
def blockSpan (ν : Multiset I) : Submodule 𝕂 (TensorSpace wt) :=
  Submodule.span 𝕂 (Set.range fun a : Kr ν => (η' ((lofr ν) a) : TensorSpace wt))

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
theorem eta_lof_mem_blockSpan (ν : Multiset I) (a : Kr ν) :
    (η' ((lofr ν) a) : TensorSpace wt) ∈ blockSpan C hQ hR Λ wt hwt ν :=
  Submodule.subset_span ⟨a, rfl⟩

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
theorem orderedForm_blockSpan_eq_zero (ν : Multiset I) {w : TensorSpace wt}
    (hw : w ∈ blockSpan C hQ hR Λ wt hwt ν) {m : Mr} (hm : m ν = 0) : B w (η' m) = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact orderedForm_eta_lof_eq_zero_right C hQ hR Λ wt hwt ν a hm
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hx, smul_zero]

omit [Finite I] [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
/-- `m = lof ν (m ν) + m'` with `m' ν = 0`. -/
theorem sub_lof_component_eq_zero (ν : Multiset I) (m : Mr) :
    (m - (lofr ν) (m ν)) ν = 0 := by
  rw [DirectSum.sub_apply, DirectSum.lof_apply, sub_self]

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
/-- A vector `B`-orthogonal to all classes of every lattice vector vanishes. -/
theorem eq_zero_of_orderedForm_eta (v : TensorSpace wt) (h : ∀ m : Mr, B v (η' m) = 0) :
    v = 0 := by
  refine (TensorPairing.orderedForm_nondegenerate hR wt).1 v fun y => ?_
  have hy : y ∈ Submodule.span 𝕂 (integralTensor wt : Set (TensorSpace wt)) := by
    rw [rationalSpan_integralTensor hR wt]
    trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm⟩ := (η').surjective ⟨x, hx⟩
    have : x = (η' m : TensorSpace wt) := by rw [hm]
    rw [this]
    exact h m
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [LinearMap.map_smul, hx, smul_zero]

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
/-- **`B` is nondegenerate on `blockSpan ν` against the classes of content `ν`.** -/
theorem eq_zero_of_mem_blockSpan (ν : Multiset I) {w : TensorSpace wt}
    (hw : w ∈ blockSpan C hQ hR Λ wt hwt ν) (h : ∀ a : Kr ν, B w (η' ((lofr ν) a)) = 0) :
    w = 0 := by
  refine eq_zero_of_orderedForm_eta C hQ hR Λ wt hwt w fun m => ?_
  have hm : m = (lofr ν) (m ν) + (m - (lofr ν) (m ν)) := by abel
  rw [hm, map_add, Submodule.coe_add, map_add, h,
    orderedForm_blockSpan_eq_zero C hQ hR Λ wt hwt ν hw (sub_lof_component_eq_zero C hQ Λ ν m),
    add_zero]

omit [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q Λ ν)ᵐᵒᵖ] in
/-- **A vector orthogonal to the classes with zero `ν`-component lies in `blockSpan ν`.** -/
theorem mem_blockSpan_of_orderedForm (ν : Multiset I) (v : TensorSpace wt)
    (h : ∀ m : Mr, m ν = 0 → B v (η' m) = 0) : v ∈ blockSpan C hQ hR Λ wt hwt ν := by
  let W' : Submodule 𝕂 (TensorSpace wt) :=
    Submodule.span 𝕂 {x | ∃ m : Mr, m ν = 0 ∧ x = (η' m : TensorSpace wt)}
  have htop : (⊤ : Submodule 𝕂 (TensorSpace wt)) ≤ blockSpan C hQ hR Λ wt hwt ν ⊔ W' := by
    rw [← rationalSpan_integralTensor hR wt, Submodule.span_le]
    intro x hx
    obtain ⟨m, hm⟩ := (η').surjective ⟨x, hx⟩
    have hx' : x = (η' ((lofr ν) (m ν)) : TensorSpace wt) + η' (m - (lofr ν) (m ν)) := by
      rw [← Submodule.coe_add, ← map_add, add_sub_cancel, hm]
    rw [SetLike.mem_coe, hx']
    exact Submodule.add_mem_sup (eta_lof_mem_blockSpan C hQ hR Λ wt hwt ν _)
      (Submodule.subset_span ⟨_, sub_lof_component_eq_zero C hQ Λ ν m, rfl⟩)
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top (x := v)))
  -- `B(v₂, -)` vanishes on the classes of content `ν`.
  have h₂ : ∀ a : Kr ν, B v₂ (η' ((lofr ν) a)) = 0 := fun a => by
    clear hv
    induction hv₂ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact orderedForm_eta_lof_eq_zero_left C hQ hR Λ wt hwt ν a hm
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hx, smul_zero]
  have hv₂0 : v₂ = 0 := by
    refine eq_zero_of_orderedForm_eta C hQ hR Λ wt hwt v₂ fun m => ?_
    have hm : m = (lofr ν) (m ν) + (m - (lofr ν) (m ν)) := by abel
    have e := h (m - (lofr ν) (m ν)) (sub_lof_component_eq_zero C hQ Λ ν m)
    rw [← hv, map_add, LinearMap.add_apply, orderedForm_blockSpan_eq_zero C hQ hR Λ wt hwt ν hv₁
      (sub_lof_component_eq_zero C hQ Λ ν m), zero_add] at e
    rw [hm, map_add, Submodule.coe_add, map_add, h₂, e, add_zero]
  rw [← hv, hv₂0, add_zero]
  exact hv₁

/-- **On `blockSpan ν` the class functional of `N` is a finite combination of the forms against
the indecomposable projectives**: `[N](w) = Σ_b r_b \overline{B(w, η [P_b])}`. -/
theorem exists_classFunctional_eq_sum (ν : Multiset I)
    [Fintype (GProj.IndecClass (oppositeGrade (tensorProductGrade G ν)))]
    (N : GFin (oppositeGrade (tensorProductGrade G ν))) :
    ∃ r : GProj.IndecClass (oppositeGrade (tensorProductGrade G ν)) → 𝕂,
      ∀ w ∈ blockSpan C hQ hR Λ wt hwt ν, classFunctional C hQ hR Λ wt hwt ν N w =
        ∑ b, r b * RatFunc.bar (B w (η' ((lofr ν) (K0.of b.rep)))) := by
  refine exists_eq_sum_bar_of_ker_le B _ _ _ fun w hw h0 => ?_
  have hw0 : w = 0 := by
    refine eq_zero_of_mem_blockSpan C hQ hR Λ wt hwt ν hw fun a => ?_
    have ha : a ∈ Submodule.span LP (Set.range (K0.indecBasis _)) := by
      rw [(K0.indecBasis _).span_eq]
      trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [K0.indecBasis_apply]
      exact h0 b
    | zero => rw [map_zero, map_zero, ZeroMemClass.coe_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, Submodule.coe_add, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [map_smul, LinearEquiv.map_smulₛₗ, Submodule.coe_smul]
      change B w (integralLaurentEval _ • _) = 0
      rw [LinearMap.map_smul, hx, smul_zero]
  rw [hw0, map_zero]

end Categorification.Stendhal.FirstWeight
