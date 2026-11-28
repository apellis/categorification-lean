/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.QuantumCoevaluationForm
import Categorification.WeightedKLR.Rigidity.QuantumQuasiRAssociativity
import Categorification.WeightedKLR.Rigidity.QuantumLowestVectorIndependence

/-!
# The transpose of `id ⊗ coev_μ ⊗ id` for Webster's ordered tensor form

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 7.20, convention point (a): for the ordered form of Proposition 4.33 (with the
quasi-R intertwiner on the second argument), `id ⊗ qtr_μ ⊗ id` is, up to the scalar `a` of
`Θ(v_l^{μ*}) = a v_h^μ`, the adjoint of `id ⊗ coev_μ ⊗ id`, at any position of the inserted
pair of factors.

* `tensorInsert t`, `tensorContract φ`: insertion of a vector `t ∈ V_k ⊗ V_{k+1}` and
  contraction against a functional `φ` at the positions `k`, `k + 1`;
  `tensorCoevaluation_eq_tensorInsert`, `tensorQuantumTrace_eq_tensorContract`.
* `tensorCoproductEquiv_tensorInsert`: the iterated quasi-R intertwiner `Φ` of
  `TensorCoproductWords` satisfies `Φ (ι_D x) = ι_C (Φ x)` when `C` is invariant and
  `Θ D = C`. The proof inducts on the number of factors after the pair; the base case is the
  associativity of `Θ` (`quasiRAct_rTensor_quasiRAct_assoc_tmul`).
* `orderedFactorwise_tensorInsert`: `⟨y, ι_t x⟩ = ⟨c_φ y, x⟩` for the factorwise forms, when
  `factorwise (a ⊗ b) t = \overline{φ (a ⊗ b)}`.
* `tensorCoevaluationTranspose`: **`TensorCoevaluationTranspose`** holds, and
  `orderedForm_tensorCoevaluation_webster` states it with Webster's value
  `a = (-1)^{2ρ^∨(μ)} v^{-2⟨μ,ρ⟩}` (`dualLowestScalar_eq_webster`).

The argument is ours; Webster does not spell out this identity.
-/

noncomputable section

namespace Categorification.Stendhal.QuantumDual

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF Module
open Categorification.Stendhal.FirstWeight
open scoped TensorProduct

local notation "vQ" => (RatFunc.X : RatFunc ℚ)
local notation "𝕂" => RatFunc ℚ
local instance : NeZero vQ := ⟨RatFunc.X_ne_zero⟩

section Insert

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {Δ : LusztigCartanDatum I}
  {R : Δ.RootDatum Y}

local notation "𝕌" => QuantumGroup R vQ
local notation "ρ" => tensorRepresentation

/-- The highest weight module of a dominant weight. -/
private abbrev Fac (w : Dom R) := IrreducibleModule R vQ w.1

variable {k m : ℕ} (wt : Fin (k + 2 + m) → Dom R) (wt' : Fin (k + m) → Dom R)
  (h₁ : ∀ i : Fin k, wt' (Fin.castAdd m i) = wt (Fin.castAdd m (Fin.castAdd 2 i)))
  (h₄ : ∀ i : Fin m, wt' (Fin.natAdd k i) = wt (Fin.natAdd (k + 2) i))

local notation "L" => TensorSpace (fun i : Fin k ↦ wt (Fin.castAdd m (Fin.castAdd 2 i)))
local notation "Rt" => TensorSpace (fun i : Fin m ↦ wt (Fin.natAdd (k + 2) i))
local notation "FA" => Fac (wt (Fin.castAdd m (Fin.natAdd k 0)))
local notation "FB" => Fac (wt (Fin.castAdd m (Fin.natAdd k 1)))

/-- The splitting `V^{wt'} ≃ V^{left} ⊗ V^{right}` of the shorter tensor product, with the
factors relabelled by the weights of `wt`. -/
def tensorSplitSkip : TensorSpace wt' ≃ₗ[𝕂] L ⊗[𝕂] Rt :=
  (tensorSplit (a := k) (b := m) wt').trans
    (TensorProduct.congr (tensorCongr (funext h₁)) (tensorCongr (funext h₄)))

/-- **Insertion of `t ∈ V_k ⊗ V_{k+1}`** at the positions `k`, `k + 1`. -/
def tensorInsert (t : FA ⊗[𝕂] FB) : TensorSpace wt' →ₗ[𝕂] TensorSpace wt :=
  (adjacentDecomp wt).symm.toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.mk 𝕂 L (FA ⊗[𝕂] FB)).flip t) LinearMap.id ∘ₗ
    (tensorSplitSkip wt wt' h₁ h₄).toLinearMap

/-- **Contraction of the factors `k`, `k + 1` against `φ`.** -/
def tensorContract (φ : FA ⊗[𝕂] FB →ₗ[𝕂] 𝕂) : TensorSpace wt →ₗ[𝕂] TensorSpace wt' :=
  (tensorSplitSkip wt wt' h₁ h₄).symm.toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.rid 𝕂 L).toLinearMap ∘ₗ LinearMap.lTensor L φ)
      LinearMap.id ∘ₗ
    (adjacentDecomp wt).toLinearMap

theorem tensorInsert_apply (t : FA ⊗[𝕂] FB) (x : TensorSpace wt') :
    tensorInsert wt wt' h₁ h₄ t x = (adjacentDecomp wt).symm
      (TensorProduct.map ((TensorProduct.mk 𝕂 L (FA ⊗[𝕂] FB)).flip t) LinearMap.id
        (tensorSplitSkip wt wt' h₁ h₄ x)) := rfl

theorem tensorInsert_add (t t' : FA ⊗[𝕂] FB) :
    tensorInsert wt wt' h₁ h₄ (t + t') =
      tensorInsert wt wt' h₁ h₄ t + tensorInsert wt wt' h₁ h₄ t' := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [tensorInsert_apply, map_add, TensorProduct.map_add_left, LinearMap.add_apply]

theorem facCongr_heq {w w' : Dom R} (h : w = w') (y : Fac w) : HEq (facCongr h y) y := by
  subst h; rfl

variable {wt} in
/-- The family `(x_left, a, b, x_right)` of vectors of the factors of `wt`. -/
def mergeVec (xL : ∀ i : Fin k, Fac (wt (Fin.castAdd m (Fin.castAdd 2 i)))) (a : FA) (b : FB)
    (xR : ∀ i : Fin m, Fac (wt (Fin.natAdd (k + 2) i))) : ∀ j, Fac (wt j) :=
  Fin.addCases (motive := fun j ↦ Fac (wt j))
    (Fin.addCases (motive := fun j ↦ Fac (wt (Fin.castAdd m j))) xL
      (Fin.cons (α := fun j : Fin 2 ↦ Fac (wt (Fin.castAdd m (Fin.natAdd k j)))) a
        (Fin.cases (motive := fun i : Fin 1 ↦ Fac (wt (Fin.castAdd m (Fin.natAdd k i.succ)))) b
          fun j ↦ j.elim0))) xR

theorem adjacentDecomp_tprod_mergeVec (xL : ∀ i : Fin k, Fac (wt (Fin.castAdd m (Fin.castAdd 2 i))))
    (a : FA) (b : FB) (xR : ∀ i : Fin m, Fac (wt (Fin.natAdd (k + 2) i))) :
    adjacentDecomp wt (PiTensorProduct.tprod 𝕂 (mergeVec xL a b xR)) =
      (PiTensorProduct.tprod 𝕂 xL ⊗ₜ[𝕂] (a ⊗ₜ[𝕂] b)) ⊗ₜ[𝕂] PiTensorProduct.tprod 𝕂 xR := by
  rw [adjacentDecomp_tprod]
  simp only [mergeVec, Fin.addCases_left, Fin.addCases_right]
  rfl

theorem tensorSplitSkip_tprod (x : ∀ j, Fac (wt' j)) :
    tensorSplitSkip wt wt' h₁ h₄ (PiTensorProduct.tprod 𝕂 x) =
      PiTensorProduct.tprod 𝕂 (fun i ↦ facCongr (h₁ i) (x (Fin.castAdd m i))) ⊗ₜ[𝕂]
        PiTensorProduct.tprod 𝕂 (fun i ↦ facCongr (h₄ i) (x (Fin.natAdd k i))) := by
  rw [tensorSplitSkip, LinearEquiv.trans_apply, tensorSplit_tprod, TensorProduct.congr_tmul,
    tensorCongr_tprod _ _ _ fun i ↦ (facCongr_heq _ _).symm,
    tensorCongr_tprod _ _ _ fun i ↦ (facCongr_heq _ _).symm]

theorem tensorInsert_tprod (a : FA) (b : FB) (x : ∀ j, Fac (wt' j)) :
    tensorInsert wt wt' h₁ h₄ (a ⊗ₜ[𝕂] b) (PiTensorProduct.tprod 𝕂 x) =
      PiTensorProduct.tprod 𝕂 (mergeVec (fun i ↦ facCongr (h₁ i) (x (Fin.castAdd m i))) a b
        (fun i ↦ facCongr (h₄ i) (x (Fin.natAdd k i)))) := by
  rw [tensorInsert_apply, tensorSplitSkip_tprod, TensorProduct.map_tmul, LinearEquiv.symm_apply_eq,
    adjacentDecomp_tprod_mergeVec]
  rfl

theorem facCongr_facCongr_symm {w w' : Dom R} (h : w = w') (y : Fac w') :
    facCongr h (facCongr h.symm y) = y := by
  subst h; rfl

theorem tensorSplitSkip_symm_tmul (yL : ∀ i : Fin k, Fac (wt (Fin.castAdd m (Fin.castAdd 2 i))))
    (yR : ∀ i : Fin m, Fac (wt (Fin.natAdd (k + 2) i))) :
    (tensorSplitSkip wt wt' h₁ h₄).symm
        (PiTensorProduct.tprod 𝕂 yL ⊗ₜ[𝕂] PiTensorProduct.tprod 𝕂 yR) =
      PiTensorProduct.tprod 𝕂 (Fin.addCases (motive := fun j ↦ Fac (wt' j))
        (fun i ↦ facCongr (h₁ i).symm (yL i)) (fun i ↦ facCongr (h₄ i).symm (yR i))) := by
  rw [LinearEquiv.symm_apply_eq, tensorSplitSkip_tprod]
  simp only [Fin.addCases_left, Fin.addCases_right, facCongr_facCongr_symm]

theorem tensorContract_tprod (φ : FA ⊗[𝕂] FB →ₗ[𝕂] 𝕂) (y : ∀ j, Fac (wt j)) :
    tensorContract wt wt' h₁ h₄ φ (PiTensorProduct.tprod 𝕂 y) =
      φ (y (Fin.castAdd m (Fin.natAdd k 0)) ⊗ₜ[𝕂] y (Fin.castAdd m (Fin.natAdd k 1))) •
        PiTensorProduct.tprod 𝕂 (Fin.addCases (motive := fun j ↦ Fac (wt' j))
          (fun i ↦ facCongr (h₁ i).symm (y (Fin.castAdd m (Fin.castAdd 2 i))))
          (fun i ↦ facCongr (h₄ i).symm (y (Fin.natAdd (k + 2) i)))) := by
  simp only [tensorContract, LinearMap.comp_apply, LinearEquiv.coe_coe, adjacentDecomp_tprod,
    TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
    ← TensorProduct.smul_tmul', map_smul, tensorSplitSkip_symm_tmul]

theorem tensorContract_smul (c : 𝕂) (φ : FA ⊗[𝕂] FB →ₗ[𝕂] 𝕂) (y : TensorSpace wt) :
    tensorContract wt wt' h₁ h₄ (c • φ) y = c • tensorContract wt wt' h₁ h₄ φ y := by
  simp only [tensorContract, LinearMap.comp_apply, LinearMap.lTensor_smul, LinearMap.comp_smul,
    TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]

theorem facCongr_symm {w w' : Dom R} (h : w = w') : (facCongr h).symm = facCongr h.symm := by
  subst h; rfl

theorem tensorCongr_symm {n : ℕ} {wt₁ wt₂ : Fin n → Dom R} (h : wt₁ = wt₂) :
    (tensorCongr h).symm = tensorCongr h.symm := by
  subst h; rfl

variable [Finite I] (hR : R.IsXRegular)

/-- `factorwise` is unchanged by relabelling the two factors. -/
theorem factorwise_map_facCongr {w₁ w₁' w₂ w₂' : Dom R} (h : w₁ = w₁') (h' : w₂ = w₂')
    (z : Fac w₁ ⊗[𝕂] Fac w₂) (t : Fac w₁' ⊗[𝕂] Fac w₂') :
    TensorPairing.factorwise hR w₁ w₂ z
        (TensorProduct.map (facCongr h.symm).toLinearMap (facCongr h'.symm).toLinearMap t) =
      TensorPairing.factorwise hR w₁' w₂'
        (TensorProduct.map (facCongr h).toLinearMap (facCongr h').toLinearMap z) t := by
  subst h; subst h'
  change TensorPairing.factorwise hR w₁ w₂ z (TensorProduct.map LinearMap.id LinearMap.id t) =
    TensorPairing.factorwise hR w₁ w₂ (TensorProduct.map LinearMap.id LinearMap.id z) t
  rw [TensorProduct.map_id]
  rfl

theorem websterForm_facCongr {w w' : Dom R} (h : w = w') (y : Fac w) (z : Fac w') :
    SingleBlack.websterForm w' hR (facCongr h y) z =
      SingleBlack.websterForm w hR y (facCongr h.symm z) := by
  subst h; rfl

theorem orderedFactorwise_tprod_mergeVec (y : ∀ j, Fac (wt j))
    (xL : ∀ i : Fin k, Fac (wt (Fin.castAdd m (Fin.castAdd 2 i)))) (a : FA) (b : FB)
    (xR : ∀ i : Fin m, Fac (wt (Fin.natAdd (k + 2) i))) :
    TensorPairing.orderedFactorwise hR wt (PiTensorProduct.tprod 𝕂 y)
        (PiTensorProduct.tprod 𝕂 (mergeVec xL a b xR)) =
      (∏ i, SingleBlack.websterForm _ hR (y (Fin.castAdd m (Fin.castAdd 2 i))) (xL i)) *
        TensorPairing.factorwise hR _ _
          (y (Fin.castAdd m (Fin.natAdd k 0)) ⊗ₜ[𝕂] y (Fin.castAdd m (Fin.natAdd k 1)))
          (a ⊗ₜ[𝕂] b) *
        ∏ i, SingleBlack.websterForm _ hR (y (Fin.natAdd (k + 2) i)) (xR i) := by
  rw [TensorPairing.orderedFactorwise_tprod, Fin.prod_univ_add, Fin.prod_univ_add,
    Fin.prod_univ_two, TensorPairing.factorwise_tmul]
  simp only [mergeVec, Fin.addCases_left, Fin.addCases_right, Fin.cons_zero, Fin.cons_one,
    Fin.cases_zero]

/-- **Transposition of an insertion for the factorwise form**: if pairing `a ⊗ b` with `t` is
`\overline{φ (a ⊗ b)}`, then `⟨y, ι_t x⟩ = ⟨c_φ y, x⟩` for the factorwise forms of the two
ordered tensor products. -/
theorem orderedFactorwise_tensorInsert (t : FA ⊗[𝕂] FB) (φ : FA ⊗[𝕂] FB →ₗ[𝕂] 𝕂)
    (hφ : ∀ (a : FA) (b : FB), TensorPairing.factorwise hR _ _ (a ⊗ₜ[𝕂] b) t =
      RatFunc.bar (φ (a ⊗ₜ[𝕂] b)))
    (y : TensorSpace wt) (x : TensorSpace wt') :
    TensorPairing.orderedFactorwise hR wt y (tensorInsert wt wt' h₁ h₄ t x) =
      TensorPairing.orderedFactorwise hR wt' (tensorContract wt wt' h₁ h₄ φ y) x := by
  have hP : ∀ (y : ∀ j, Fac (wt j)) (x : ∀ j, Fac (wt' j)) (t' : FA ⊗[𝕂] FB),
      TensorPairing.orderedFactorwise hR wt (PiTensorProduct.tprod 𝕂 y)
          (tensorInsert wt wt' h₁ h₄ t' (PiTensorProduct.tprod 𝕂 x)) =
        (∏ i, SingleBlack.websterForm _ hR (y (Fin.castAdd m (Fin.castAdd 2 i)))
            (facCongr (h₁ i) (x (Fin.castAdd m i)))) *
          TensorPairing.factorwise hR _ _
            (y (Fin.castAdd m (Fin.natAdd k 0)) ⊗ₜ[𝕂] y (Fin.castAdd m (Fin.natAdd k 1))) t' *
          ∏ i, SingleBlack.websterForm _ hR (y (Fin.natAdd (k + 2) i))
            (facCongr (h₄ i) (x (Fin.natAdd k i))) := by
    intro y x t'
    induction t' using TensorProduct.inductionOn with
    | tmul a b => rw [tensorInsert_tprod, orderedFactorwise_tprod_mergeVec]
    | add t₁ t₂ ht₁ ht₂ =>
      simp only [tensorInsert_apply, map_add, TensorProduct.map_add_left,
        LinearMap.add_apply] at ht₁ ht₂ ⊢
      rw [ht₁, ht₂]
      simp only [TensorPairing.factorwise, map_add]
      ring
  have hQ : ∀ (y : ∀ j, Fac (wt j)) (x : ∀ j, Fac (wt' j)),
      TensorPairing.orderedFactorwise hR wt (PiTensorProduct.tprod 𝕂 y)
          (tensorInsert wt wt' h₁ h₄ t (PiTensorProduct.tprod 𝕂 x)) =
        TensorPairing.orderedFactorwise hR wt'
          (tensorContract wt wt' h₁ h₄ φ (PiTensorProduct.tprod 𝕂 y))
          (PiTensorProduct.tprod 𝕂 x) := by
    intro y x
    rw [hP, hφ, tensorContract_tprod, map_smulₛₗ, LinearMap.smul_apply,
      TensorPairing.orderedFactorwise_tprod, Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, websterForm_facCongr, smul_eq_mul]
    change _ = RatFunc.bar _ * _
    ring
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    induction x using PiTensorProduct.induction_on with
    | smul_tprod d x =>
      simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hQ, RingHom.id_apply]
    | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add]
  | add y y' hy hy' => rw [map_add, LinearMap.add_apply, hy, hy', map_add, map_add,
      LinearMap.add_apply]

omit [Finite I] in
/-- `x ↦ x ⊗ t` intertwines `ρ` with the coproduct action when `t` is invariant. -/
theorem intertwines_flip_mk {M N : Type*} [AddCommGroup M] [Module 𝕂 M] [AddCommGroup N]
    [Module 𝕂 N] (ρM : 𝕌 →ₐ[𝕂] Module.End 𝕂 M) (σ : 𝕌 →ₐ[𝕂] Module.End 𝕂 N) (t : N)
    (ht : ∀ u, σ u t = counit R vQ u • t) :
    Intertwines ρM ((pairRep ρM σ).comp (comul R vQ)) ((TensorProduct.mk 𝕂 M N).flip t) := by
  intro u x
  have key : ∀ s : 𝕌 ⊗[𝕂] 𝕌, pairRep ρM σ s (x ⊗ₜ[𝕂] t) =
      ρM (Algebra.TensorProduct.rid 𝕂 𝕂 𝕌
        (Algebra.TensorProduct.map (AlgHom.id 𝕂 𝕌) (counit R vQ) s)) x ⊗ₜ[𝕂] t := by
    intro s
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', TensorProduct.add_tmul]
    | tmul a b =>
      rw [pairRep_tmul, ht, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
  have hc := congrArg (fun φ : 𝕌 →ₐ[𝕂] 𝕌 ⊗[𝕂] 𝕂 ↦ φ u) (counit_lTensor_comul R vQ)
  simp only [AlgHom.comp_apply] at hc
  rw [AlgHom.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, key, hc]
  simp

omit [Finite I] in
theorem intertwines_tensorSplitSkip :
    Intertwines (ρ wt')
      ((pairRep (ρ fun i : Fin k ↦ wt (Fin.castAdd m (Fin.castAdd 2 i)))
        (ρ fun i : Fin m ↦ wt (Fin.natAdd (k + 2) i))).comp (comul R vQ))
      (tensorSplitSkip wt wt' h₁ h₄).toLinearMap :=
  intertwines_trans (intertwines_tensorSplit (a := k) (b := m) wt')
    (Intertwines.restrict (intertwines_congr (intertwines_tensorCongr _)
      (intertwines_tensorCongr _)) (comul R vQ))

omit [Finite I] in
/-- **`ι_t` is a map of representations** when `t` is invariant. -/
theorem intertwines_tensorInsert (t : FA ⊗[𝕂] FB)
    (ht : ∀ u, facPairRep _ _ u t = counit R vQ u • t) :
    Intertwines (ρ wt') (ρ wt) (tensorInsert wt wt' h₁ h₄ t) :=
  ((intertwines_tensorSplitSkip wt wt' h₁ h₄).comp
    (Intertwines.restrict (Intertwines.tensorMap
      (intertwines_flip_mk _ _ t ht)
      (Intertwines.id (ρ fun i : Fin m ↦ wt (Fin.natAdd (k + 2) i)))) (comul R vQ))).comp
    (intertwines_adjacentDecomp wt).symm

end Insert

section SplitLast

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {Δ : LusztigCartanDatum I}
  {R : Δ.RootDatum Y}


variable {k m : ℕ} (wt : Fin (k + 2 + (m + 1)) → Dom R) (wt' : Fin (k + (m + 1)) → Dom R)
  (h₁ : ∀ i : Fin k, wt' (Fin.castAdd (m + 1) i) = wt (Fin.castAdd (m + 1) (Fin.castAdd 2 i)))
  (h₄ : ∀ i : Fin (m + 1), wt' (Fin.natAdd k i) = wt (Fin.natAdd (k + 2) i))

theorem tensorSplitLast_tprod_mergeVec
    (xL : ∀ i : Fin k, Fac (wt (Fin.castAdd (m + 1) (Fin.castAdd 2 i))))
    (a : Fac (wt (Fin.castAdd (m + 1) (Fin.natAdd k 0))))
    (b : Fac (wt (Fin.castAdd (m + 1) (Fin.natAdd k 1))))
    (xR : ∀ i : Fin (m + 1), Fac (wt (Fin.natAdd (k + 2) i))) :
    tensorSplitLast (ℓ := k + 2 + m) wt (PiTensorProduct.tprod 𝕂 (mergeVec xL a b xR)) =
      PiTensorProduct.tprod 𝕂 (mergeVec (wt := fun j ↦ wt j.castSucc) xL a b
        (fun i ↦ xR i.castSucc)) ⊗ₜ[𝕂] xR (Fin.last m) := by
  rw [tensorSplitLast_tprod]
  congr 2
  · funext j
    cases j using Fin.addCases with
    | left j =>
      show mergeVec xL a b xR (Fin.castAdd (m + 1) j) = _
      simp only [mergeVec, Fin.addCases_left]
    | right j =>
      show mergeVec xL a b xR (Fin.natAdd (k + 2) j.castSucc) = _
      simp only [mergeVec, Fin.addCases_right]
  · show mergeVec xL a b xR (Fin.natAdd (k + 2) (Fin.last m)) = _
    simp only [mergeVec, Fin.addCases_right]

/-- **Insertion commutes with splitting off the last factor.** -/
theorem tensorSplitLast_tensorInsert
    (t : Fac (wt (Fin.castAdd (m + 1) (Fin.natAdd k 0))) ⊗[𝕂]
      Fac (wt (Fin.castAdd (m + 1) (Fin.natAdd k 1)))) (x : TensorSpace wt') :
    tensorSplitLast (ℓ := k + 2 + m) wt (tensorInsert wt wt' h₁ h₄ t x) =
      TensorProduct.map (tensorInsert (fun j ↦ wt j.castSucc) (fun j ↦ wt' j.castSucc) h₁
          (fun i ↦ h₄ i.castSucc) t) (facCongr (h₄ (Fin.last m))).toLinearMap
        (tensorSplitLast (ℓ := k + m) wt' x) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    rw [tensorInsert_add, LinearMap.add_apply, map_add, ht, ht', tensorInsert_add,
      TensorProduct.map_add_left, LinearMap.add_apply]
  | tmul a b =>
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [map_smul, map_smul, map_smul, map_smul, tensorInsert_tprod]
      refine congrArg (c • ·) ((tensorSplitLast_tprod_mergeVec wt _ a b _).trans ?_)
      refine Eq.trans ?_ (congrArg (TensorProduct.map _ _) (tensorSplitLast_tprod wt' x)).symm
      rw [TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[𝕂] _) (tensorInsert_tprod (fun j ↦ wt j.castSucc)
        (fun j ↦ wt' j.castSucc) h₁ (fun i ↦ h₄ i.castSucc) a b (fun j ↦ x j.castSucc)).symm
    | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]

end SplitLast

section SplitBase

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {Δ : LusztigCartanDatum I}
  {R : Δ.RootDatum Y}


variable {k : ℕ} (wt : Fin (k + 2 + 0) → Dom R) (wt' : Fin (k + 0) → Dom R)
  (h₁ : ∀ i : Fin k, wt' (Fin.castAdd 0 i) = wt (Fin.castAdd 0 (Fin.castAdd 2 i)))
  (h₄ : ∀ i : Fin 0, wt' (Fin.natAdd k i) = wt (Fin.natAdd (k + 2) i))

/-- **Insertion with nothing after the pair**: splitting off the last two factors of
`ι_t x` gives `x ⊗ t`, reassociated. -/
theorem tensorSplitLast_tensorInsert_zero
    (t : Fac (wt (Fin.castAdd 0 (Fin.natAdd k 0))) ⊗[𝕂] Fac (wt (Fin.castAdd 0 (Fin.natAdd k 1))))
    (x : TensorSpace wt') :
    (tensorSplitLast (fun j ↦ wt j.castSucc)).rTensor _
        (tensorSplitLast wt (tensorInsert wt wt' h₁ h₄ t x)) =
      (TensorProduct.assoc 𝕂 _ _ _).symm (tensorCongr (funext h₁) x ⊗ₜ[𝕂] t) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => rw [tensorInsert_add, LinearMap.add_apply, map_add, map_add, ht, ht',
      TensorProduct.tmul_add, map_add]
  | tmul a b =>
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      rw [map_smul, map_smul, map_smul, map_smul, ← TensorProduct.smul_tmul', map_smul,
        tensorInsert_tprod, tensorSplitLast_tprod, LinearEquiv.rTensor_tmul, tensorSplitLast_tprod]
      erw [tensorCongr_tprod (wt := fun i ↦ wt' (Fin.castAdd 0 i)) (funext h₁) x
          (fun i ↦ facCongr (h₁ i) (x (Fin.castAdd 0 i))) fun i ↦ (facCongr_heq _ _).symm]
      rw [TensorProduct.assoc_symm_tmul]
      congr 3
      · congr 1
        funext j
        show mergeVec _ a b _ (Fin.castAdd 0 (Fin.castAdd 2 j)) = _
        simp only [mergeVec, Fin.addCases_left]
      · show mergeVec _ a b _ (Fin.castAdd 0 (Fin.natAdd k 0)) = _
        simp only [mergeVec, Fin.addCases_left, Fin.addCases_right, Fin.cons_zero]
      · show mergeVec _ a b _ (Fin.castAdd 0 (Fin.natAdd k 1)) = _
        simp only [mergeVec, Fin.addCases_left, Fin.addCases_right, Fin.cons_one,
          Fin.cases_zero]
    | add x x' hx hx' => rw [map_add, map_add, map_add, hx, hx', map_add, TensorProduct.add_tmul,
        map_add]

end SplitBase

section Coproduct

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {Δ : LusztigCartanDatum I}
  {R : Δ.RootDatum Y}

local notation "𝕌" => QuantumGroup R vQ
local notation "ρ" => tensorRepresentation

/-- `U` acting on an ordered tensor product through `tensorRepresentation`. -/
abbrev tensorSpaceModule {n : ℕ} (wt : Fin n → Dom R) : Module 𝕌 (TensorSpace wt) :=
  Module.compHom _ (ρ wt).toRingHom

attribute [local instance] tensorSpaceModule

theorem tensorSpace_smul_def {n : ℕ} (wt : Fin n → Dom R) (u : 𝕌) (x : TensorSpace wt) :
    u • x = ρ wt u x := rfl

instance tensorSpace_isScalarTower {n : ℕ} (wt : Fin n → Dom R) :
    IsScalarTower 𝕂 𝕌 (TensorSpace wt) :=
  ⟨fun c u x ↦ by
    rw [tensorSpace_smul_def, tensorSpace_smul_def, map_smul, LinearMap.smul_apply]⟩

/-- `(tensorSplitLast wt)⁻¹` as a map of `U`-modules. -/
def tensorSplitLastSymmU {n : ℕ} (wt : Fin (n + 1) → Dom R) :
    TensorModule 𝕂 (TensorSpace fun j : Fin n ↦ wt j.castSucc) (Fac (wt (Fin.last n)))
      →ₗ[𝕌] TensorSpace wt where
  toFun z := (tensorSplitLast wt).symm z
  map_add' a b := map_add _ a b
  map_smul' u z := (intertwines_tensorSplitLast wt).symm u z

/-- `facCongr` as a map of `U`-modules. -/
def facCongrU {w w' : Dom R} (h : w = w') : Fac w →ₗ[𝕌] Fac w' where
  toFun y := facCongr h y
  map_add' a b := map_add _ a b
  map_smul' u y := intertwines_facCongr h u y

theorem tensorCoproductEquiv_tensorCongr [Finite I] (hR : R.IsXRegular) {n : ℕ}
    {wt₁ wt₂ : Fin n → Dom R} (h : wt₁ = wt₂) (x : TensorSpace wt₁) :
    tensorCoproductEquiv hR wt₂ (tensorCongr h x) =
      tensorCongr h (tensorCoproductEquiv hR wt₁ x) := by
  subst h; rfl

/-- **The recursion of the iterated quasi-R intertwiner**:
`Φ_{wt} = (tensorSplitLast)⁻¹ ∘ Θ ∘ (Φ_{init} ⊗ 1) ∘ tensorSplitLast`. -/
theorem tensorCoproductEquiv_succ [Finite I] (hR : R.IsXRegular) {n : ℕ}
    (wt : Fin (n + 1) → Dom R) (x : TensorSpace wt) :
    tensorCoproductEquiv hR wt x = (tensorSplitLast wt).symm
      (quasiRAct (M₁ := TensorSpace fun j : Fin n ↦ wt j.castSucc)
        (isPlusLocallyNilpotent_hw (wt (Fin.last n)))
        ((tensorCoproductEquiv hR fun j : Fin n ↦ wt j.castSucc).rTensor _
          (tensorSplitLast wt x))) := rfl

end Coproduct

section CoproductInsert

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {Δ : LusztigCartanDatum I}
  {R : Δ.RootDatum Y} [Finite I] (hR : R.IsXRegular)

local notation "𝕌" => QuantumGroup R vQ

attribute [local instance] tensorSpaceModule

theorem rTensor_tensorCoproductEquiv_symm {n : ℕ} (wt : Fin (n + 1) → Dom R) (M : Type*)
    [AddCommGroup M] [Module 𝕂 M]
    (w : (TensorSpace (fun j : Fin n ↦ wt j.castSucc) ⊗[𝕂] Fac (wt (Fin.last n))) ⊗[𝕂] M) :
    (tensorCoproductEquiv hR wt).rTensor M ((tensorSplitLast wt).symm.rTensor M w) =
      (tensorSplitLast wt).symm.rTensor M
        ((quasiRAct (M₁ := TensorSpace fun j : Fin n ↦ wt j.castSucc)
          (isPlusLocallyNilpotent_hw (wt (Fin.last n)))).rTensor M
          (((tensorCoproductEquiv hR fun j : Fin n ↦ wt j.castSucc).rTensor _).rTensor M w)) := by
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', map_add, map_add, map_add]
  | tmul p q =>
    rw [LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul,
      LinearMap.rTensor_tmul, LinearEquiv.rTensor_tmul, tensorCoproductEquiv_succ,
      LinearEquiv.apply_symm_apply]

section Base

variable {k : ℕ} (wt : Fin (k + 2 + 0) → Dom R) (wt' : Fin (k + 0) → Dom R)
  (h₁ : ∀ i : Fin k, wt' (Fin.castAdd 0 i) = wt (Fin.castAdd 0 (Fin.castAdd 2 i)))
  (h₄ : ∀ i : Fin 0, wt' (Fin.natAdd k i) = wt (Fin.natAdd (k + 2) i))

local notation "wtI" => fun j : Fin (k + 1) ↦ wt (Fin.castSucc j)
local notation "wtII" => fun j : Fin k ↦ wt (Fin.castSucc (Fin.castSucc j))
local notation "FA" => Fac (wt (Fin.castSucc (Fin.last k)))
local notation "FB" => Fac (wt (Fin.last (k + 1)))

omit [Finite I] in
theorem rTensor_rTensor_assoc_symm (f : TensorSpace wtII ≃ₗ[𝕂] TensorSpace wtII)
    (y : TensorSpace wtII) (D : FA ⊗[𝕂] FB) :
    (f.rTensor FA).rTensor FB ((TensorProduct.assoc 𝕂 _ FA FB).symm (y ⊗ₜ[𝕂] D)) =
      (TensorProduct.assoc 𝕂 _ FA FB).symm (f y ⊗ₜ[𝕂] D) := by
  induction D using TensorProduct.inductionOn with
  | add d d' hd hd' => rw [TensorProduct.tmul_add, map_add, map_add, hd, hd',
      TensorProduct.tmul_add, map_add]
  | tmul a b => rfl

/-- **Base case of `tensorCoproductEquiv_tensorInsert`** (no factors after the pair): by the
associativity of `Θ`, `Θ_{M ⊗ V_μ, V_{μ*}} (Θ_{M, V_μ} ⊗ 1) (m ⊗ D) = m ⊗ Θ D = m ⊗ C`. -/
theorem tensorCoproductEquiv_tensorInsert_zero (C D : FA ⊗[𝕂] FB)
    (hC : ∀ u, facPairRep _ _ u C = counit R vQ u • C)
    (hD : quasiRAct (M₁ := FA) (isPlusLocallyNilpotent_hw (wt (Fin.last (k + 1)))) D = C)
    (x : TensorSpace wt') :
    tensorCoproductEquiv hR wt (tensorInsert wt wt' h₁ h₄ D x) =
      tensorInsert wt wt' h₁ h₄ C (tensorCoproductEquiv hR wt' x) := by
  have hB : ∀ (t : FA ⊗[𝕂] FB) (y : TensorSpace wt'),
      tensorSplitLast wt (tensorInsert wt wt' h₁ h₄ t y) =
        (tensorSplitLast wtI).symm.rTensor FB ((TensorProduct.assoc 𝕂 (TensorSpace wtII) FA FB).symm
          (tensorCongr (funext h₁) y ⊗ₜ[𝕂] t)) :=
    fun t y ↦ (LinearEquiv.eq_symm_apply _).2 (tensorSplitLast_tensorInsert_zero wt wt' h₁ h₄ t y)
  have h3 : ∀ v : TensorModule 𝕂 (TensorSpace wtII) FA ⊗[𝕂] FB,
      quasiRAct (M₁ := TensorSpace wtI) (isPlusLocallyNilpotent_hw (wt (Fin.last (k + 1))))
          ((tensorSplitLast wtI).symm.rTensor FB v) =
        (tensorSplitLast wtI).symm.rTensor FB (quasiRAct (M₁ := TensorModule 𝕂 (TensorSpace wtII)
          FA) (isPlusLocallyNilpotent_hw (wt (Fin.last (k + 1)))) v) :=
    fun v ↦ quasiRAct_map _ _ (tensorSplitLastSymmU wtI) LinearMap.id v
  rw [tensorCoproductEquiv_succ, hB, ← (tensorSplitLast wt).symm_apply_apply
    (tensorInsert wt wt' h₁ h₄ C _), hB]
  congr 1
  rw [show tensorCongr (funext h₁) (tensorCoproductEquiv hR wt' x) =
      tensorCoproductEquiv hR _ (tensorCongr (funext h₁) x) from
    (tensorCoproductEquiv_tensorCongr hR (funext h₁) x).symm, rTensor_tensorCoproductEquiv_symm,
    rTensor_rTensor_assoc_symm]
  refine (h3 _).trans ?_
  congr 1
  exact quasiRAct_rTensor_quasiRAct_assoc_tmul _ _ hR (TensorSpace wtII) _ D C
    (congrArg (TensorModule.mk _ _) hD) hC

end Base

/-- **The iterated quasi-R intertwiner commutes with inserting an invariant vector**: if `C` is
invariant and `Θ D = C`, then `Φ_{wt} (ι_D x) = ι_C (Φ_{wt'} x)`. -/
theorem tensorCoproductEquiv_tensorInsert {k : ℕ} : ∀ {m : ℕ} (wt : Fin (k + 2 + m) → Dom R)
    (wt' : Fin (k + m) → Dom R)
    (h₁ : ∀ i : Fin k, wt' (Fin.castAdd m i) = wt (Fin.castAdd m (Fin.castAdd 2 i)))
    (h₄ : ∀ i : Fin m, wt' (Fin.natAdd k i) = wt (Fin.natAdd (k + 2) i))
    (C D : Fac (wt (Fin.castAdd m (Fin.natAdd k 0))) ⊗[𝕂]
      Fac (wt (Fin.castAdd m (Fin.natAdd k 1))))
    (_ : ∀ u, facPairRep _ _ u C = counit R vQ u • C)
    (_ : quasiRAct (M₁ := Fac (wt (Fin.castAdd m (Fin.natAdd k 0))))
      (isPlusLocallyNilpotent_hw (wt (Fin.castAdd m (Fin.natAdd k 1)))) D = C)
    (x : TensorSpace wt'),
    tensorCoproductEquiv hR wt (tensorInsert wt wt' h₁ h₄ D x) =
      tensorInsert wt wt' h₁ h₄ C (tensorCoproductEquiv hR wt' x)
  | 0, wt, wt', h₁, h₄, C, D, hC, hD, x =>
    tensorCoproductEquiv_tensorInsert_zero hR wt wt' h₁ h₄ C D hC hD x
  | m + 1, wt, wt', h₁, h₄, C, D, hC, hD, x => by
    have ih := tensorCoproductEquiv_tensorInsert (m := m) (fun j ↦ wt j.castSucc)
      (fun j ↦ wt' j.castSucc) h₁ (fun i ↦ h₄ i.castSucc) C D hC hD
    have hmap : ∀ y : TensorSpace (fun j : Fin (k + m) ↦ wt' j.castSucc) ⊗[𝕂]
        Fac (wt' (Fin.natAdd k (Fin.last m))),
        (tensorCoproductEquiv hR fun j : Fin (k + 2 + m) ↦ wt j.castSucc).rTensor
            (Fac (wt (Fin.last (k + 2 + m))))
          (TensorProduct.map (tensorInsert (fun j ↦ wt j.castSucc) (fun j ↦ wt' j.castSucc) h₁
            (fun i ↦ h₄ i.castSucc) D) (facCongr (h₄ (Fin.last m))).toLinearMap y) =
        TensorProduct.map (tensorInsert (fun j ↦ wt j.castSucc) (fun j ↦ wt' j.castSucc) h₁
            (fun i ↦ h₄ i.castSucc) C) (facCongr (h₄ (Fin.last m))).toLinearMap
          ((tensorCoproductEquiv hR fun j : Fin (k + m) ↦ wt' j.castSucc).rTensor _ y) := by
      intro y
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
      | tmul p q =>
        rw [TensorProduct.map_tmul, LinearEquiv.rTensor_tmul, LinearEquiv.rTensor_tmul,
          TensorProduct.map_tmul, ih]
    let ιU : TensorSpace (fun j : Fin (k + m) ↦ wt' j.castSucc) →ₗ[𝕌]
        TensorSpace (fun j : Fin (k + 2 + m) ↦ wt j.castSucc) :=
      { toFun := tensorInsert (fun j ↦ wt j.castSucc) (fun j ↦ wt' j.castSucc) h₁
          (fun i ↦ h₄ i.castSucc) C
        map_add' := map_add _
        map_smul' := intertwines_tensorInsert (fun j ↦ wt j.castSucc) (fun j ↦ wt' j.castSucc) h₁
          (fun i ↦ h₄ i.castSucc) C hC }
    have hnat : ∀ z : TensorSpace (fun j : Fin (k + m) ↦ wt' j.castSucc) ⊗[𝕂]
        Fac (wt' (Fin.last (k + m))),
        quasiRAct (M₁ := TensorSpace fun j : Fin (k + 2 + m) ↦ wt j.castSucc)
            (isPlusLocallyNilpotent_hw (wt (Fin.last (k + 2 + m))))
            (TensorProduct.map (tensorInsert (fun j ↦ wt j.castSucc) (fun j ↦ wt' j.castSucc) h₁
              (fun i ↦ h₄ i.castSucc) C) (facCongr (h₄ (Fin.last m))).toLinearMap z) =
          TensorProduct.map (tensorInsert (fun j ↦ wt j.castSucc) (fun j ↦ wt' j.castSucc) h₁
              (fun i ↦ h₄ i.castSucc) C) (facCongr (h₄ (Fin.last m))).toLinearMap
            (quasiRAct (M₁ := TensorSpace fun j : Fin (k + m) ↦ wt' j.castSucc)
              (isPlusLocallyNilpotent_hw (wt' (Fin.last (k + m)))) z) :=
      fun z ↦ quasiRAct_map _ _ ιU (facCongrU (h₄ (Fin.last m))) z
    refine (tensorCoproductEquiv_succ hR (n := k + 2 + m) wt _).trans ?_
    rw [tensorSplitLast_tensorInsert, hmap, hnat, LinearEquiv.symm_apply_eq,
      tensorSplitLast_tensorInsert]
    erw [tensorCoproductEquiv_succ hR (n := k + m) wt' x, LinearEquiv.apply_symm_apply]
    rfl

end CoproductInsert

section Coevaluation

open Module

variable {I K H Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {Δ : LusztigCartanDatum I} {R : Δ.RootDatum Y}
    [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup H] [Module K H] (P : Matrix.Realization Δ.cartanMatrix K H)
variable [FiniteDimensional K H] (hR : R.IsXRegular) (μ : Dom R) (weight : P.integralWeights)
  (hdom : P.IsDominantIntegral (weight : Dual K H))
  (hm : ∀ j, (weight : Dual K H) (P.coroot j) = (μ.1 (R.coroot j) : K))
  (w : List I)
variable (hw : (P.coxeterSystem Δ.isGeneralizedCartan_cartanMatrix).IsReduced w.reverse)
  (hlong : ∀ i, (P.coxeterSystem Δ.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem Δ.isGeneralizedCartan_cartanMatrix).wordProd w.reverse) i)
variable [Finite (P.weylGroup Δ.isGeneralizedCartan_cartanMatrix)]

local notation "μs" => dualWeight P μ weight hdom hm w hw hlong
local notation "Vμ" => IrreducibleModule R vQ (Subtype.val μ)
local notation "Vμs" =>
  IrreducibleModule R vQ (Subtype.val (dualWeight P μ weight hdom hm w hw hlong))
local notation "aμ" => dualLowestScalar P hR μ weight hdom hm w hw hlong
local notation "C₀" =>
  LinearEquiv.symm (TensorModule.mk Vμ Vμs) (coevaluationElement P hR μ weight hdom hm w hw hlong)

variable (w₀ : Fin 0 → Dom R)
variable {k m : ℕ} (wt : Fin (k + 2 + m) → Dom R) (wt' : Fin (k + m) → Dom R)
  (h₁ : ∀ i : Fin k, wt' (Fin.castAdd m i) = wt (Fin.castAdd m (Fin.castAdd 2 i)))
  (h₂ : wt (Fin.castAdd m (Fin.natAdd k 0)) = μ)
  (h₃ : wt (Fin.castAdd m (Fin.natAdd k 1)) = dualWeight P μ weight hdom hm w hw hlong)
  (h₄ : ∀ i : Fin m, wt' (Fin.natAdd k i) = wt (Fin.natAdd (k + 2) i))

/-- `coev_μ(1)` in the factors `k`, `k + 1` of `wt`. -/
abbrev coevaluationAt : Fac (wt (Fin.castAdd m (Fin.natAdd k 0))) ⊗[𝕂]
    Fac (wt (Fin.castAdd m (Fin.natAdd k 1))) :=
  TensorProduct.map (facCongr h₂.symm).toLinearMap (facCongr h₃.symm).toLinearMap C₀

/-- `ψ ⊗ ψ` of `coev_μ(1)` in the factors `k`, `k + 1` of `wt`. -/
abbrev coevaluationBarAt : Fac (wt (Fin.castAdd m (Fin.natAdd k 0))) ⊗[𝕂]
    Fac (wt (Fin.castAdd m (Fin.natAdd k 1))) :=
  TensorProduct.map (facCongr h₂.symm).toLinearMap (facCongr h₃.symm).toLinearMap
    (tensorBar hR μ μs C₀)

/-- `a⁻¹ qtr_μ` on the factors `k`, `k + 1` of `wt`. -/
abbrev quantumTraceAt : Fac (wt (Fin.castAdd m (Fin.natAdd k 0))) ⊗[𝕂]
    Fac (wt (Fin.castAdd m (Fin.natAdd k 1))) →ₗ[𝕂] 𝕂 :=
  quantumTrace P hR μ weight hdom hm w hw hlong ∘ₗ (TensorModule.mk Vμ Vμs).toLinearMap ∘ₗ
    TensorProduct.map (facCongr h₂).toLinearMap (facCongr h₃).toLinearMap

theorem tensorCoevaluation_eq_tensorInsert :
    tensorCoevaluation P hR μ weight hdom hm w hw hlong w₀ wt wt' h₁ h₂ h₃ h₄ =
      tensorInsert wt wt' h₁ h₄ (coevaluationAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) := by
  have hmid : LinearMap.lTensor (TensorSpace fun i : Fin k ↦ wt (Fin.castAdd m (Fin.castAdd 2 i)))
      (TensorProduct.map (facCongr h₂).symm.toLinearMap
        (facCongr h₃).symm.toLinearMap ∘ₗ coevaluationEmpty P hR μ weight hdom hm w hw hlong w₀) ∘ₗ
      (emptyRid w₀).symm.toLinearMap =
      (TensorProduct.mk 𝕂 (TensorSpace fun i : Fin k ↦ wt (Fin.castAdd m (Fin.castAdd 2 i)))
        _).flip (coevaluationAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) := by
    refine LinearMap.ext fun y ↦ ?_
    simp [emptyRid, coevaluationEmpty, coevaluation_apply, facCongr_symm]
  refine LinearMap.ext fun x ↦ ?_
  simp only [tensorCoevaluation, tensorInsert, tensorSplitSkip, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [← hmid]

omit [Finite (P.weylGroup Δ.isGeneralizedCartan_cartanMatrix)] in
theorem tensorQuantumTrace_eq_tensorContract :
    tensorQuantumTrace P hR μ weight hdom hm w hw hlong w₀ wt wt' h₁ h₂ h₃ h₄ =
      tensorContract wt wt' h₁ h₄ (quantumTraceAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) := by
  have hmid : (emptyRid w₀).toLinearMap ∘ₗ
      LinearMap.lTensor (TensorSpace fun i : Fin k ↦ wt (Fin.castAdd m (Fin.castAdd 2 i)))
        (quantumTraceEmpty P hR μ weight hdom hm w hw hlong w₀ ∘ₗ
        TensorProduct.map (facCongr h₂).toLinearMap (facCongr h₃).toLinearMap) =
      (TensorProduct.rid 𝕂
        (TensorSpace fun i : Fin k ↦ wt (Fin.castAdd m (Fin.castAdd 2 i)))).toLinearMap ∘ₗ
        LinearMap.lTensor _ (quantumTraceAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) := by
    refine TensorProduct.ext' fun y z ↦ ?_
    simp [emptyRid, quantumTraceEmpty]
  refine LinearMap.ext fun y ↦ ?_
  simp only [tensorQuantumTrace, tensorContract, tensorSplitSkip, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_trans_apply]
  rw [hmid, TensorProduct.congr_symm, tensorCongr_symm, tensorCongr_symm]

theorem facPairRep_coevaluationAt (u : QuantumGroup R vQ) :
    facPairRep _ _ u (coevaluationAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) =
      counit R vQ u • coevaluationAt P hR μ weight hdom hm w hw hlong wt h₂ h₃ := by
  rw [coevaluationAt, ← LinearMap.map_smul]
  refine ((Intertwines.restrict (Intertwines.tensorMap (intertwines_facCongr h₂.symm)
    (intertwines_facCongr h₃.symm)) (comul R vQ)) u C₀).symm.trans ?_
  exact congrArg _ (coevaluationElement_act P hR μ weight hdom hm w hw hlong u)

theorem quasiRAct_coevaluationBarAt :
    quasiRAct (M₁ := Fac (wt (Fin.castAdd m (Fin.natAdd k 0))))
        (isPlusLocallyNilpotent_hw (wt (Fin.castAdd m (Fin.natAdd k 1))))
        (coevaluationBarAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) =
      coevaluationAt P hR μ weight hdom hm w hw hlong wt h₂ h₃ :=
  (quasiRAct_map _ _ (facCongrU h₂.symm) (facCongrU h₃.symm) _).trans
    (congrArg _ (quasiRAct_tensorBar_coevaluationElement P hR μ weight hdom hm w hw hlong))

theorem factorwise_coevaluationBarAt (a : Fac (wt (Fin.castAdd m (Fin.natAdd k 0))))
    (b : Fac (wt (Fin.castAdd m (Fin.natAdd k 1)))) :
    TensorPairing.factorwise hR _ _ (a ⊗ₜ[𝕂] b)
        (coevaluationBarAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) =
      RatFunc.bar (((aμ)⁻¹ • quantumTraceAt P hR μ weight hdom hm w hw hlong wt h₂ h₃)
        (a ⊗ₜ[𝕂] b)) := by
  rw [coevaluationBarAt, factorwise_map_facCongr hR h₂ h₃]
  have h := correctedForm_coevaluationElement P hR μ weight hdom hm w hw hlong
    (TensorProduct.map (facCongr h₂).toLinearMap (facCongr h₃).toLinearMap (a ⊗ₜ[𝕂] b))
  rw [TensorPairing.correctedForm, websterTheta_eq,
    quasiRAct_tensorBar_coevaluationElement P hR μ weight hdom hm w hw hlong] at h
  rw [h, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- **`TensorCoevaluationTranspose` holds** (Webster, arXiv:1309.3796v3, Proposition 7.20,
convention point (a)): for the ordered forms of Proposition 4.33 (quasi-R intertwiner on the
second argument), `⟨y, (id ⊗ coev_μ ⊗ id) x⟩_{wt} = ⟨a⁻¹ (id ⊗ qtr_μ ⊗ id) y, x⟩_{wt'}`,
`Θ(v_l^{μ*}) = a v_h^μ`, at every position `k` of the inserted pair. -/
theorem tensorCoevaluationTranspose :
    TensorCoevaluationTranspose P hR μ weight hdom hm w hw hlong w₀ wt wt' h₁ h₂ h₃ h₄ := by
  intro x y
  rw [tensorCoevaluation_eq_tensorInsert, tensorQuantumTrace_eq_tensorContract,
    ← tensorContract_smul]
  have hΦ : (tensorCoproductEquiv hR wt).symm
      (tensorInsert wt wt' h₁ h₄ (coevaluationAt P hR μ weight hdom hm w hw hlong wt h₂ h₃) x) =
      tensorInsert wt wt' h₁ h₄ (coevaluationBarAt P hR μ weight hdom hm w hw hlong wt h₂ h₃)
        ((tensorCoproductEquiv hR wt').symm x) := by
    rw [LinearEquiv.symm_apply_eq, tensorCoproductEquiv_tensorInsert hR wt wt' h₁ h₄ _ _
      (facPairRep_coevaluationAt P hR μ weight hdom hm w hw hlong wt h₂ h₃)
      (quasiRAct_coevaluationBarAt P hR μ weight hdom hm w hw hlong wt h₂ h₃),
      LinearEquiv.apply_symm_apply]
  change TensorPairing.orderedFactorwise hR wt y ((tensorCoproductEquiv hR wt).symm _) =
    TensorPairing.orderedFactorwise hR wt' _ ((tensorCoproductEquiv hR wt').symm x)
  rw [hΦ, orderedFactorwise_tensorInsert wt wt' h₁ h₄ hR _ _
    (factorwise_coevaluationBarAt P hR μ weight hdom hm w hw hlong wt h₂ h₃)]

/-- **The transpose identity with Webster's scalar** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.5 and Proposition 7.20): with `a = (-1)^{2ρ^∨(μ)} v^{-2⟨μ,ρ⟩}`
(`dualLowestScalar_eq_webster`), where `2ρ^∨(μ)` and `2⟨μ,ρ⟩` are the height and the
`ρ`-degree of the divided coevaluation word of `μ`,
`⟨y, (id ⊗ coev_μ ⊗ id) x⟩_{wt} = ⟨a⁻¹ (id ⊗ qtr_μ ⊗ id) y, x⟩_{wt'}`. -/
theorem orderedForm_tensorCoevaluation_webster (x : TensorSpace wt') (y : TensorSpace wt) :
    TensorPairing.orderedForm hR wt y
        (tensorCoevaluation P hR μ weight hdom hm w hw hlong w₀ wt wt' h₁ h₂ h₃ h₄ x) =
      TensorPairing.orderedForm hR wt'
        (((-1) ^ wordHeight (Stendhal.coevaluationDividedWord
            (P.cartanDatum Δ.isGeneralizedCartan_cartanMatrix) weight w) *
          vQ ^ (-wordRhoDegree Δ (Stendhal.coevaluationDividedWord
            (P.cartanDatum Δ.isGeneralizedCartan_cartanMatrix) weight w)))⁻¹ •
          tensorQuantumTrace P hR μ weight hdom hm w hw hlong w₀ wt wt' h₁ h₂ h₃ h₄ y) x := by
  rw [← dualLowestScalar_eq_webster P hR μ weight hdom hm w hw hlong]
  exact tensorCoevaluationTranspose P hR μ weight hdom hm w hw hlong w₀ wt wt' h₁ h₂ h₃ h₄ x y

end Coevaluation

end Categorification.Stendhal.QuantumDual
