/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.EvaluationHeadClass
import Categorification.WeightedKLR.RedStrands.RightSequenceWordExpansion
import Categorification.WeightedKLR.RedStrands.TensorSplit

/-!
# The class of the wrap projective `P⁰`

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §7.1, proof of
Proposition 7.5: the class of the wrap projective `P⁰ = e_W T` of Lemma 7.3 in `V_μ ⊗ V_{μ*}`
(Theorem 4.38). The idempotent `e_W` is the divided-power idempotent `ψ(1_d)` of the coevaluation
word `d` between the two red strands, with no grading shift, used as a generator of a right
module.

* `KLRAlgebra.K0_of_map_e_eq_invert_smul`: for a multiplicative, degree-preserving additive map
  `φ` from a KLR algebra to a graded algebra `B`, the right-hand analogue of the nilHecke factorial
  splitting (KL I, §2.5): `[B φ(1_t)] = ι(∏ q^{-h_b n_b(n_b-1)/2} [n_b]!) [B φ(1_d)]`, where `ι`
  is `q ↦ q⁻¹`. The shift is inverted because the splitting is used on the other side.
* `CupCap.K0_rightSequence_wrap`: `[e(wrap t) T] = ι(q^{-a} [d]!) [P⁰]` for the coevaluation
  word, `a = divAngle2 d`.
* `CupCap.rightTensorModuleEquiv_wrapProjective`: `η'[P⁰] = v^a (F^{(d)} v_μ) ⊗ v_{μ*}` in the
  ordered tensor product, `F^{(d)} v_μ` the divided lowering word.

* `FirstWeight.tensorPairModuleEquiv`: the `U_q(g)`-equivariant identification `Φ_nat` of
  `TensorSpace (λ₁, λ₂)` with `V_{λ₁} ⊗ V_{λ₂}`;
  `CupCap.tensorPairModuleEquiv_wrapProjective`: `Φ_nat [P⁰] = v^a (v_l ⊗ v_h)`.

So `P⁰`, taken without a grading shift, is `v^a` times `v_l ⊗ v_h`: Webster's normalization
`[P⁰] = v_l ⊗ v_h` holds for `P⁰` shifted by `a` (the shift of the divided-power projectives of
KL I, §2.5). With `Φ = v^{-a} Φ_nat` (`CupCap.wrapPairEquiv`, equivariant, `Φ [P⁰] = v_l ⊗ v_h`)
the route inputs `Φ`, `hΦ`, `hΦP` of Proposition 7.5 are discharged:
`CupCap.classFunctional_coevaluationHead_eq_quantumTrace_wrapPairEquiv` (coevaluation half) and
`CupCap.tensorDot_coevaluationHead_rightSequence_eq_quantumTrace_wrapPairEquiv` (evaluation
half).
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open Categorification.Graded LaurentPolynomial KL2 QuantumGroup

variable {I k : Type*} [DecidableEq I] [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  (G : GradingDatum Q) {ν : Multiset I}
  {B : Type*} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : KLRAlgebra k Q ν →+ B) (hφ : ∀ x y, φ (x * y) = φ x * φ y)
  (hφg : ∀ {d : ℤ} {x : KLRAlgebra k Q ν}, x ∈ G.grade ν d → φ x ∈ ℬ d)

local notation "m" => Multiset.card ν

omit [Algebra k B] [GradedAlgebra ℬ] in
include hφ in
private theorem isSplitting_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E' : KLRAlgebra k Q ν} {E a b : ι → KLRAlgebra k Q ν} (h : IsSplitting E' E a b) :
    IsSplitting (φ E') (fun j => φ (E j)) (fun j => φ (a j)) (fun j => φ (b j)) where
  mul_eq i j := by
    rw [← hφ, h.mul_eq]
    split_ifs <;> simp
  sum_eq := by simp_rw [← hφ, ← map_sum, h.sum_eq]

omit [Algebra k B] [GradedAlgebra ℬ] in
include hφ in
private theorem isIdempotentElem_map {x : KLRAlgebra k Q ν} (hx : IsIdempotentElem x) :
    IsIdempotentElem (φ x) := by
  rw [IsIdempotentElem, ← hφ, hx.eq]

/-- The projective `B φ(x)` of the image of a degree-zero idempotent. -/
def mapProjective {x : KLRAlgebra k Q ν} (hx : IsIdempotentElem x) (hx0 : x ∈ G.grade ν 0) :
    GProj ℬ :=
  GProj.ofIdempotent (φ x) (isIdempotentElem_map φ hφ hx) (hφg hx0)

private theorem mapProjective_congr {x y : KLRAlgebra k Q ν} (h : x = y)
    (hx : IsIdempotentElem x) (hx0 : x ∈ G.grade ν 0) (hy : IsIdempotentElem y)
    (hy0 : y ∈ G.grade ν 0) :
    K0.of (mapProjective G φ hφ hφg hx hx0) = K0.of (mapProjective G φ hφ hφg hy hy0) := by
  subst h; rfl

private theorem sum_T_mul_sub_invert (h : ℤ) (n : ℕ) :
    ∑ j : Fin (n + 1), (T (2 * h * ((n : ℤ) - j)) : LaurentPolynomial ℤ) =
      invert (T (-(h * n)) * qint (tUnit h) (n + 1)) := by
  rw [← sum_T_mul_sub, map_sum]
  simp only [invert_T, neg_neg]

private theorem K0_map_succ {i : Seq ν} {p n : ℕ} {bs : List (ℕ × ℕ)}
    (h : IsBlocks i ((p, n + 1) :: bs)) {hh : ℤ}
    (hdeg : ∀ a : Fin m, p ≤ a → (a : ℕ) < p + (n + 1) → G.degX (i.lbl a) = 2 * hh) :
    K0.of (mapProjective G φ hφ hφg (isIdempotentElem_divIdem (h.cons_mono (Nat.le_succ n)))
        (divIdem_mem_grade G (h.cons_mono (Nat.le_succ n)))) =
      invert (T (-(hh * n)) * qint (tUnit hh) (n + 1)) •
        K0.of (mapProjective G φ hφ hφg (isIdempotentElem_divIdem h) (divIdem_mem_grade G h)) := by
  have hpn := h.le _ List.mem_cons_self
  have hc := h.const _ List.mem_cons_self
  simp only at hpn
  have hcl : ∀ a : Fin (Multiset.card ν), p ≤ a → (a : ℕ) < p + (n + 1) →
      i.lbl a = i.lbl ⟨p, by omega⟩ := fun a h1 h2 => hc a _ h1 h2 le_rfl (by simp only; omega)
  have hc2 : G.degX (i.lbl ⟨p, by omega⟩) = 2 * hh :=
    hdeg ⟨p, by omega⟩ le_rfl (by simp only; omega)
  have S := isSplitting_map φ hφ (isSplitting_divIdem_succ (k := k) (Q := Q) h)
  unfold mapProjective
  rw [K0.of_ofIdempotent_eq_sum_of_isSplitting (dg := fun j : Fin (n + 1) =>
    -(G.degX (i.lbl ⟨p, by omega⟩) * ((n : ℤ) - j))) S (fun j => ?_) (fun j => ?_) _
    (fun _ => isIdempotentElem_map φ hφ (isIdempotentElem_divIdem h)) _
    (fun _ => hφg (divIdem_mem_grade G h)), hc2, ← sum_T_mul_sub_invert, Finset.sum_smul]
  · simp only [neg_neg]
  · refine hφg ?_
    have := SetLike.mul_mem_graded (divIdem_mem_grade G h.tail)
      (blockA_mem_grade G hpn hcl hc j)
    convert this using 2
    ring
  · rw [neg_neg]
    exact hφg (blockB_mem_grade G hpn hcl hc (show (j : ℕ) ≤ n by omega))

private theorem K0_map_block {i : Seq ν} {p : ℕ} {bs : List (ℕ × ℕ)} (hbs : IsBlocks i bs)
    {hh : ℤ} :
    ∀ {n : ℕ} (h : IsBlocks i ((p, n) :: bs))
      (_hdeg : ∀ a : Fin m, p ≤ a → (a : ℕ) < p + n → G.degX (i.lbl a) = 2 * hh),
      K0.of (mapProjective G φ hφ hφg (isIdempotentElem_divIdem hbs) (divIdem_mem_grade G hbs)) =
        invert (blockFactor2 hh n) •
          K0.of (mapProjective G φ hφ hφg (isIdempotentElem_divIdem h) (divIdem_mem_grade G h))
  | 0, h, _ => by
    rw [blockFactor2_zero, map_one, one_smul]
    refine mapProjective_congr G φ hφ hφg ?_ _ _ _ _
    rw [divIdem, divIdem, blocksElt_cons]
    simp only
    rw [blockElt_zero, one_mul]
  | n + 1, h, hdeg => by
    rw [K0_map_block hbs (h.cons_mono (Nat.le_succ n))
      (fun a h1 h2 => hdeg a h1 (by omega)), K0_map_succ G φ hφ hφg h hdeg, ← mul_smul,
      blockFactor2_succ, map_mul, map_mul, map_mul]

private theorem K0_map_blocks {t : Seq ν} (hh : ℕ → ℤ) :
    ∀ {bs : List (ℕ × ℕ)} (h : IsBlocks t bs)
      (_hdeg : ∀ b ∈ bs, ∀ a : Fin m, b.1 ≤ a → (a : ℕ) < b.1 + b.2 →
        G.degX (t.lbl a) = 2 * hh b.1),
      K0.of (GProj.ofIdempotent (φ (e t)) (isIdempotentElem_map φ hφ (e_mul_self t))
          (hφg (G.e_mem_grade t))) =
        invert (bs.map fun b => blockFactor2 (hh b.1) b.2).prod •
          K0.of (mapProjective G φ hφ hφg (isIdempotentElem_divIdem h) (divIdem_mem_grade G h))
  | [], h, _ => by
    rw [List.map_nil, List.prod_nil, map_one, one_smul]
    exact mapProjective_congr G φ hφ hφg (divIdem_nil t).symm (e_mul_self t) (G.e_mem_grade t)
      _ _
  | b :: bs, h, hdeg => by
    rw [K0_map_blocks hh h.tail (fun b' hb' => hdeg b' (List.mem_cons_of_mem _ hb')),
      K0_map_block G φ hφ hφg (p := b.1) (n := b.2) h.tail h (hdeg b List.mem_cons_self),
      List.map_cons, List.prod_cons, ← mul_smul, mul_comm, map_mul]

/-- **The nilHecke factorial splitting on the side of the image** (KL I, §2.5, transported): for
a multiplicative, degree-preserving additive map `φ` from the KLR algebra to a graded algebra `B`,
`[B φ(1_t)] = ι(q^{-a} [d]!) [B φ(1_d)]` for the expansion `t` of a divided word `d`
(`a = divAngle2 C d`, `ι : q ↦ q⁻¹`). -/
theorem K0_of_map_e_eq_invert_smul (C : CartanDatum I) (hX : ∀ i, G.degX i = C.dot i i)
    (d : List (I × ℕ)) (h : (expandDiv d : Multiset I) = ν) :
    K0.of (GProj.ofIdempotent (φ (e (Seq.ofList _ h))) (isIdempotentElem_map φ hφ (e_mul_self _))
        (hφg (G.e_mem_grade _))) =
      invert (T (-divAngle2 C d) * divQFact2 C d) •
        K0.of (mapProjective G φ hφ hφg (isIdempotentElem_divIdem (isBlocks_ofList d h))
          (divIdem_mem_grade G (isBlocks_ofList d h))) := by
  have hdeg : ∀ b ∈ blocksDiv d 0, ∀ a : Fin m, b.1 ≤ a → (a : ℕ) < b.1 + b.2 →
      G.degX ((Seq.ofList (expandDiv d) h).lbl a) = 2 * labHalf C (expandDiv d) b.1 := by
    intro b hb a h1 h2
    have hm : (expandDiv d).length = m := by rw [← Multiset.coe_card, h]
    have hb1 : b.1 < m := lt_of_le_of_lt h1 a.2
    have hc := (isBlocks_ofList d h).const b hb a ⟨b.1, hb1⟩ h1 h2 le_rfl (by simp only; omega)
    rw [hc, hX, Seq.ofList_lbl, labHalf_of_lt _ (by rw [hm]; exact hb1)]
    obtain ⟨r, hr⟩ := C.dot_self_even ((expandDiv d)[b.1]'(by rw [hm]; exact hb1))
    simp only []
    omega
  rw [K0_map_blocks G φ hφ hφg _ (isBlocks_ofList d h) hdeg]
  have hprod := prod_blockFactor2_blocksDiv (C := C) d []
  simp only [List.length_nil, List.nil_append] at hprod
  rw [hprod]

end Categorification.KLR.KLRAlgebra

namespace Categorification.Stendhal.FirstWeight

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop
open scoped TensorProduct

local notation "𝕍" => (RatFunc.X : RatFunc ℚ)
local notation "𝕂" => RatFunc ℚ
local instance wrapProjectiveClassInst : NeZero 𝕍 := ⟨RatFunc.X_ne_zero⟩

section Pair

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y]
  {C : Categorification.QuantumGroup.CartanDatum I} {R : C.toLusztig.RootDatum Y}

/-- **The ordered tensor product of two red strands as a tensor product module**: the
identification `V_{λ₁} ⊗ V_{λ₂}` (Webster, arXiv:1309.3796v3, §4.7: the factors in red-strand
order, `U_q(g)` acting through the coproduct) of `TensorSpace (λ₁, λ₂)` with Lusztig's
`TensorModule`, for weights `a = λ₁`, `b = λ₂`. -/
def tensorPairModuleEquiv (wt : Fin 2 → Dom R) {a b : Dom R} (h₀ : wt 0 = a) (h₁ : wt 1 = b) :
    TensorSpace wt ≃ₗ[𝕂]
      TensorModule 𝕂 (IrreducibleModule R 𝕍 a.1) (IrreducibleModule R 𝕍 b.1) := by
  subst h₀ h₁
  exact (tensorPair wt).trans (TensorModule.mk _ _)

/-- `tensorPairModuleEquiv` is `U_q(g)`-equivariant. -/
theorem tensorPairModuleEquiv_tensorRepresentation (wt : Fin 2 → Dom R) {a b : Dom R}
    (h₀ : wt 0 = a) (h₁ : wt 1 = b) (u : LieLean.QuantumGroup R 𝕍) (x : TensorSpace wt) :
    tensorPairModuleEquiv wt h₀ h₁ (tensorRepresentation wt u x) =
      u • tensorPairModuleEquiv wt h₀ h₁ x := by
  subst h₀ h₁
  exact congrArg (TensorModule.mk _ _) (intertwines_tensorPair wt u x)

private theorem tensorOne_appendTensor (w : Fin 1 → Dom R)
    (y : IrreducibleModule R 𝕍 (w (Fin.last 0)).1) :
    tensorOne w (appendTensor w (tensorWordVector .empty _) y) = y := by
  have h := tensorSplitLast_one w (appendTensor w (tensorWordVector .empty _) y)
  rw [appendTensor, LinearEquiv.apply_symm_apply] at h
  have h' := congrArg ((TensorProduct.lid 𝕂 _).toLinearMap ∘ₗ TensorProduct.map
    (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap LinearMap.id) h
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearMap.id_apply, TensorProduct.lid_tmul, tensorWordVector,
    PiTensorProduct.isEmptyEquiv_apply_tprod, one_smul] at h'
  exact h'.symm

private theorem tensorPair_appendTensor (wt : Fin 2 → Dom R)
    (x : TensorSpace (fun j : Fin 1 => wt j.castSucc))
    (y : IrreducibleModule R 𝕍 (wt (Fin.last 1)).1) :
    tensorPair wt (appendTensor wt x y) = tensorOne _ x ⊗ₜ[𝕂] y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c z =>
    have hz : appendTensor wt (c • PiTensorProduct.tprod 𝕂 z) y =
        c • PiTensorProduct.tprod 𝕂 (Fin.lastCases y z :
          ∀ j, IrreducibleModule R 𝕍 (wt j).1) := by
      rw [appendTensor, LinearEquiv.symm_apply_eq, map_smul, tensorSplitLast_tprod,
        TensorProduct.smul_tmul']
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [hz, map_smul, tensorPair_tprod, map_smul, tensorOne_tprod, TensorProduct.smul_tmul']
    rfl
  | add x x' hx hx' => rw [appendTensor, TensorProduct.add_tmul, map_add, map_add,
      ← appendTensor, ← appendTensor, hx, hx', map_add, TensorProduct.add_tmul]

private theorem loadingVector_append_map_inl {J : Type*} {n : ℕ}
    (w : Fin n → Dom R) (s : List (I ⊕ J)) (L : List I) :
    loadingVector w (s ++ L.map .inl) =
      L.foldl (fun x i => tensorRepresentation w (F R 𝕍 i) x) (loadingVector w s) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L i ih =>
    rw [List.map_append, ← List.append_assoc, List.map_singleton, loadingVector_append_inl, ih,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The class of the wrap loading under `tensorPairModuleEquiv`**: the vector read from the
loading `(λ₁, i_1, …, i_n, λ₂)` (first red strand, black word, second red strand) is
`(F_{i_n} ⋯ F_{i_1} v_{λ₁}) ⊗ v_{λ₂}`. -/
theorem tensorPairModuleEquiv_loadingVector (wt : Fin 2 → Dom R) {a b : Dom R}
    (h₀ : wt 0 = a) (h₁ : wt 1 = b) (L : List I) :
    tensorPairModuleEquiv wt h₀ h₁
        (loadingVector wt ([.inr 0] ++ L.map .inl ++ [.inr 1] : List (I ⊕ Fin 2))) =
      TensorModule.mk _ _ (L.foldl (fun x i => F R 𝕍 i • x) (IrreducibleModule.hwv R 𝕍 a.1) ⊗ₜ
        IrreducibleModule.hwv R 𝕍 b.1) := by
  subst h₀ h₁
  change TensorModule.mk _ _ (tensorPair wt _) = _
  rw [loadingVector_append_inr, tensorPair_appendTensor, loadingVector_append_map_inl]
  congr 2
  have hone : ∀ (L : List I) (z : TensorSpace (fun j : Fin 1 => wt j.castSucc)),
      tensorOne _ (L.foldl (fun x i => tensorRepresentation _ (F R 𝕍 i) x) z) =
        L.foldl (fun x i => F R 𝕍 i • x) (tensorOne _ z) := by
    intro L
    induction L with
    | nil => intro z; rfl
    | cons i L ih =>
      intro z
      rw [List.foldl_cons, List.foldl_cons, ih]
      congr 1
      exact intertwines_tensorOne (fun j : Fin 1 => wt j.castSucc) (F R 𝕍 i) z
  rw [hone, show ([.inr 0] : List (I ⊕ Fin 2)) = [] ++ [.inr 0] from rfl,
    loadingVector_append_inr]
  exact congrArg (List.foldl _ · L) (tensorOne_appendTensor (fun j : Fin 1 => wt j.castSucc) _)

end Pair

end Categorification.Stendhal.FirstWeight

namespace Categorification.Stendhal.FirstWeight

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop KLR KLRAlgebra KLGamma
open scoped TensorProduct

local notation "𝕍" => (RatFunc.X : RatFunc ℚ)
local instance wrapProjectiveClassInst' : NeZero 𝕍 := ⟨RatFunc.X_ne_zero⟩

section Factorial

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y]
  {C : Categorification.QuantumGroup.CartanDatum I} {R : C.toLusztig.RootDatum Y}

private theorem foldl_replicate_F {M : Type*} [AddCommGroup M] [Module (QuantumGroup R 𝕍) M]
    (i : I) (n : ℕ) (x : M) :
    (List.replicate n i).foldl (fun x i => F R 𝕍 i • x) x = (F R 𝕍 i ^ n) • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, ← mul_smul, ← pow_succ]

/-- **Undivided and divided lowering words**: `F_{i_n} ⋯ F_{i_1} v_μ = [d]! F^{(d)} v_μ` for the
expansion `i` of a divided word `d`, with `[d]!` evaluated at `q = v⁻¹` (`qToV`, the symmetric
quantum factorial). -/
theorem foldl_F_expandDiv (μ : Dom R) (d : List (I × ℕ)) :
    (expandDiv d).foldl (fun x i => F R 𝕍 i • x) (IrreducibleModule.hwv R 𝕍 μ.1) =
      qToV (KL2.divQFact2 C d) • CycKLR.dividedLoweringWord μ d := by
  induction d using List.reverseRecOn with
  | nil => simp [expandDiv, KL2.divQFact2, CycKLR.dividedLoweringWord]
  | append_singleton d q ih =>
    obtain ⟨i, n⟩ := q
    have hex : expandDiv (d ++ [(i, n)]) = expandDiv d ++ List.replicate n i := by
      rw [expandDiv_append]; simp [expandDiv]
    have hdl : CycKLR.dividedLoweringWord μ (d ++ [(i, n)]) =
        qDivPow (𝕍 ^ C.toLusztig.d i) n (F R 𝕍 i) • CycKLR.dividedLoweringWord μ d := by
      simp [CycKLR.dividedLoweringWord, List.foldl_append]
    have hfac : qToV (KL2.divQFact2 C [(i, n)]) = qFactorial (𝕍 ^ C.toLusztig.d i) n := by
      rw [KL2Gamma.qToV_divQFact2]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← Categorification.QuantumGroup.PreF.qFactorial_eq_qfact,
        Categorification.QuantumGroup.PreF.val_vi]
      rfl
    have hne : qFactorial (𝕍 ^ C.toLusztig.d i) n ≠ 0 := by
      rw [← hfac]; exact KL2Gamma.qToV_divQFact2_ne_zero C _
    rw [hex, List.foldl_append, ih, foldl_replicate_F, hdl, KL2.divQFact2_append, map_mul, hfac,
      qDivPow, smul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one, smul_comm]

omit [DecidableEq I] in
/-- The quantum factorial `[d]!` is bar-invariant: its values at `q = v` and `q = v⁻¹` agree. -/
theorem integralLaurentEval_divQFact2 (d : List (I × ℕ)) :
    LusztigF.integralLaurentEval (KL2.divQFact2 C d) = qToV (KL2.divQFact2 C d) := by
  have hq : ∀ (h : ℤ) (n : ℕ), LusztigF.integralLaurentEval
      (Categorification.QuantumGroup.qint (KL2.tUnit h) n) =
        qToV (Categorification.QuantumGroup.qint (KL2.tUnit h) n) := by
    intro h n
    rw [KL2Gamma.qToV_qint_tUnit, KL2.qint_tUnit, map_sum,
      Categorification.QuantumGroup.qint_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LusztigF.integralLaurentEval_T, ← zpow_mul, Units.val_zpow_eq_zpow_val,
      Categorification.QuantumGroup.vQ_val]
  simp only [KL2.divQFact2, map_list_prod, List.map_map, Function.comp_def,
    Categorification.QuantumGroup.qfact, map_prod, hq]

end Factorial

end Categorification.Stendhal.FirstWeight

namespace Categorification.Stendhal.FirstWeight

open KLR KLRAlgebra KLGamma Categorification.Graded QuantumGroup QuantumGroup.UDot
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop LusztigF MulOpposite

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
local notation "LP" => LaurentPolynomial ℤ

variable {I : Type} {k Y : Type*} [DecidableEq I] [Field k] [AddCommGroup Y] [Finite I]
  {Q : I → I → MvPolynomial (Fin 2) k} (C : CartanDatum I) (hQ : IsRouquierQ C Q)
  {R : C.toLusztig.RootDatum Y} (hR : R.IsXRegular) {ℓ : ℕ}
  (Λ : Fin ℓ → I →₀ ℕ) (wt : Fin ℓ → Dom R) (hwt : ∀ r i, (Λ r i : ℤ) = (wt r).1 (R.coroot i))

/-- **The class of a right sequence projective is the vector read from its loading** (Webster,
arXiv:1309.3796v2, Theorem 4.38 and Lemma 4.35): `η' [e(t) T^λ] = v_t`, applying `F_i` at each
black letter and appending a highest weight vector at each red letter. -/
theorem rightTensorModuleEquiv_rightSequence_eq_loadingVector {ν : Multiset I}
    (t : Seq (stendhalWeight ℓ ν)) (ht : IsRedOrdered t) :
    (rightTensorModuleEquiv C hQ hR Λ wt hwt
        (DirectSum.lof LP _ (rightTensorProjectiveGroup C hQ Λ) ν
          (K0.of (rightSequenceProj (stendhalGradingDatum Λ hQ.gradingDatum
            (fun i => C.dot i i / 2) (dotDegree C hQ)) t ht))) : TensorSpace wt) =
      loadingVector wt (Seq.toList t) := by
  have he := Seq.ofList_toList t
  have h := tensorModuleEquiv_loading C hQ hR Λ wt hwt (Seq.toList t) (Seq.coe_toList t)
    (he.symm ▸ ht)
  rw [he, projectedSequenceClass_ordered _ _ _ _ t ht] at h
  rw [rightTensorModuleEquiv_rightSequence, h]

end Categorification.Stendhal.FirstWeight

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λ : I → ℕ)
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  (highest : X) (dw : List (I × ℕ))

set_option hygiene false in
local notation "ν₂" => (expandDiv dw : Multiset I)
set_option hygiene false in
local notation "Λ₂" => coevaluationLabels Λ RD highest ν₂
set_option hygiene false in
local notation "Gc" =>
  stendhalGradingDatum (Λ₂) hP.gradingDatum (fun i => C.dot i i / 2 : I → ℤ) (dotDegree C hP)
set_option hygiene false in
local notation "Tc" => TensorProductAlgebra k Q (Λ₂) ν₂
set_option hygiene false in
local notation "t₀" => (KLRAlgebra.Seq.ofList (expandDiv dw) rfl : Seq ν₂)

/-- The map `a ↦ op (wrapIdem (π (ψ a)))` from the KLR algebra to `(T^{(μ, μ*)})ᵐᵒᵖ`: reflect,
project to the cyclotomic quotient at the first red strand, and place the black strands between
the two red strands. It is multiplicative and preserves degrees. -/
def wrapFlip : KLRAlgebra k Q ν₂ →+ (Tc)ᵐᵒᵖ :=
  AddMonoidHom.mk' (fun a => op (TwoRedErase.wrapIdem Q (Λ₂) ν₂
    (CycKLR.mk k Q (fun i => (Polynomial.X : Polynomial k) ^ (Λ₂) 0 i) ν₂ (hflip a)))) fun a b => by
    simp only [hflip_add, map_add]
    exact (congrArg op (map_add (TwoRedErase.wrapIdemHom Q (Λ₂) ν₂) _ _)).trans (op_add _ _)

theorem wrapFlip_mul (a b : KLRAlgebra k Q ν₂) :
    wrapFlip Λ RD highest dw (a * b) = wrapFlip Λ RD highest dw a * wrapFlip Λ RD highest dw b := by
  change op _ = op _ * op _
  rw [← op_mul, hflip_mul, map_mul, TwoRedErase.wrapIdem_mul]

theorem wrapFlip_mem_grade {d : ℤ} {a : KLRAlgebra k Q ν₂} (ha : a ∈ hP.gradingDatum.grade ν₂ d) :
    wrapFlip Λ RD highest dw a ∈ oppositeGrade (tensorProductGrade (Gc) ν₂) d :=
  TwoRedErase.wrapIdem_mem_tensorProductGrade (Λ₂) ν₂ hP.gradingDatum _ (dotDegree C hP)
    (Graded.mem_map_of_mem _ (CycKLR.mk k Q _ _).toLinearMap
      (hP.gradingDatum.hflip_mem_grade (fun i j => congrArg Neg.neg (C.symm i j)) ha))

/-- **The wrap projective and the wrap sequence projective in `K₀`** (Webster,
arXiv:1309.3796v3, §7.1; KL I, §2.5): `[e(wrap t) T] = ι(q^{-a} [d]!) [P⁰]` for the expansion `t`
of the divided word `d`, `a = divAngle2 C d`, `ι : q ↦ q⁻¹`. -/
theorem K0_rightSequence_wrap :
    K0.of (rightSequenceProj (Gc) (TwoRedErase.wrap ν₂ t₀) (TwoRedErase.wrap_ordered ν₂ t₀)) =
      LaurentPolynomial.invert (LaurentPolynomial.T (-divAngle2 C dw) * divQFact2 C dw) •
        K0.of (wrapProjective hP Λ RD highest dw) := by
  have h := KLRAlgebra.K0_of_map_e_eq_invert_smul hP.gradingDatum (wrapFlip Λ RD highest dw)
    (wrapFlip_mul Λ RD highest dw) (wrapFlip_mem_grade hP Λ RD highest dw) C (fun _ => rfl) dw rfl
  refine Eq.trans ?_ (h.trans ?_)
  · refine K0.of_ofIdempotent_congr ?_ _ _ _ _
    change op _ = op _
    rw [hflip_e, TwoRedErase.wrapIdem_e]
  · rfl

omit [Fintype I] [DecidableEq I] in
/-- The loading of the wrap idempotent: the first red strand, the black word, the second red
strand. -/
theorem toList_wrap :
    FirstWeight.Seq.toList (TwoRedErase.wrap ν₂ t₀) =
      ([.inr 0] ++ (expandDiv dw).map .inl ++ [.inr 1] : List (I ⊕ Fin 2)) := by
  have hn : (expandDiv dw).length = Multiset.card ν₂ := (Multiset.coe_card _).symm
  apply List.ext_getElem
  · rw [FirstWeight.Seq.toList, List.length_ofFn, TwoRedErase.card_two]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  · intro c h1 h2
    simp only [FirstWeight.Seq.toList, List.getElem_ofFn]
    rw [TwoRedErase.wrap_lbl]
    simp only [TwoRedErase.wrapLbl]
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at h2
    split_ifs with hc0 hcn
    · subst hc0; simp
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
      rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp

section Vector

open LusztigF

local notation "LP" => LaurentPolynomial ℤ

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₂) r i : ℤ) = (wt r).1 (R.coroot i))

omit [Fintype I] [DecidableEq I] in
theorem integralLaurentEval_wrapScalar_ne_zero :
    integralLaurentEval (LaurentPolynomial.T (-divAngle2 C dw) * divQFact2 C dw) ≠ 0 := by
  rw [map_mul, integralLaurentEval_T, integralLaurentEval_divQFact2]
  exact mul_ne_zero (zpow_ne_zero _ RatFunc.X_ne_zero) (KL2Gamma.qToV_divQFact2_ne_zero C _)

/-- **Theorem 4.38 at the wrap projective** (Webster, arXiv:1309.3796v3, §7.1): the class of
`P⁰ = e_W T` (no grading shift) in the ordered tensor product is
`(v^{-a} [d]!)⁻¹ · (F_{i_n} ⋯ F_{i_1} v_{λ₁}) ⊗ v_{λ₂}`, `a = divAngle2 C d`, read from the wrap
loading. -/
theorem rightTensorModuleEquiv_wrapProjective :
    (rightTensorModuleEquiv C hP hR (Λ₂) wt hwt (DirectSum.lof LP _
        (rightTensorProjectiveGroup C hP (Λ₂)) ν₂ (K0.of (wrapProjective hP Λ RD highest dw))) :
        TensorSpace wt) =
      (integralLaurentEval (LaurentPolynomial.T (-divAngle2 C dw) * divQFact2 C dw))⁻¹ •
        loadingVector wt ([.inr 0] ++ (expandDiv dw).map .inl ++ [.inr 1] : List (I ⊕ Fin 2)) := by
  have h := rightTensorModuleEquiv_rightSequence_eq_loadingVector C hP hR (Λ₂) wt hwt
    (TwoRedErase.wrap ν₂ t₀) (TwoRedErase.wrap_ordered ν₂ t₀)
  rw [K0_rightSequence_wrap, map_smul, LinearEquiv.map_smulₛₗ, Submodule.coe_smul,
    tensor_laurent_smul, toList_wrap] at h
  rw [← h]
  change _ = _ • integralLaurentEval (LaurentPolynomial.invert (LaurentPolynomial.invert
    (LaurentPolynomial.T (-divAngle2 C dw) * divQFact2 C dw))) • _
  rw [LaurentPolynomial.involutive_invert,
    inv_smul_smul₀ (integralLaurentEval_wrapScalar_ne_zero dw)]

end Vector

end Categorification.Stendhal.CupCap

namespace Categorification.Stendhal.CupCap

open KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot MulOpposite DirectSum KL2
open Categorification.Graded Categorification.Stendhal.FirstWeight
open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop
open Categorification.Stendhal.QuantumDual _root_.Module
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local instance wrapProjectiveLongestInst : NeZero (RatFunc.X : RatFunc ℚ) :=
  ⟨RatFunc.X_ne_zero⟩

variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λ : I → ℕ)
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  (highest : X) (hΛ : ∀ i, (Λ i : ℤ) = RD.pair (RD.iY i) highest)
  (hRD : (projectiveRootDatum RD).IsXRegular)
  {Kf H : Type*} [Field Kf] [ConditionallyCompleteLinearOrder Kf] [IsStrictOrderedRing Kf]
  [AddCommGroup H] [Module Kf H] (P : Matrix.Realization C.toLusztig.cartanMatrix Kf H)
  [FiniteDimensional Kf H] (weight : P.integralWeights)
  (hweight : P.IsDominantIntegral (weight : Dual Kf H))
  (match_weight : ∀ i, (weight : Dual Kf H) (P.coroot i) =
    (RD.pair.flip highest ((projectiveRootDatum RD).coroot i) : Kf))
  (w : List I)
  (hw : (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsReduced w.reverse)
  (hlong : ∀ i, (P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).IsLeftDescent
    ((P.coxeterSystem C.toLusztig.isGeneralizedCartan_cartanMatrix).wordProd w.reverse) i)

set_option hygiene false in
local notation "dw₀" =>
  coevaluationDividedWord (P.cartanDatum C.toLusztig.isGeneralizedCartan_cartanMatrix) weight w
set_option hygiene false in
local notation "Λ₀" => coevaluationLabels Λ RD highest (expandDiv dw₀ : Multiset I)
set_option hygiene false in
local notation "a₀" => divAngle2 C dw₀

variable {Z : Type*} [AddCommGroup Z] {R : C.toLusztig.RootDatum Z} (hR : R.IsXRegular)
  (wt : Fin 2 → Dom R) (hwt : ∀ r i, ((Λ₀) r i : ℤ) = (wt r).1 (R.coroot i))
  (μ : Dom R) (hm : ∀ j, (weight : Dual Kf H) (P.coroot j) = (μ.1 (R.coroot j) : Kf))

set_option hygiene false in
local notation "Vμ" => IrreducibleModule R (RatFunc.X : RatFunc ℚ) (Subtype.val μ)
set_option hygiene false in
local notation "Vμs" => IrreducibleModule R (RatFunc.X : RatFunc ℚ)
  (Subtype.val (dualWeight P μ weight hweight hm w hw hlong))
set_option hygiene false in
local notation "wP₀" =>
  (rightTensorModuleEquiv C hP hR (Λ₀) wt hwt (DirectSum.lof (LaurentPolynomial ℤ) _
    (rightTensorProjectiveGroup C hP (Λ₀)) (expandDiv dw₀ : Multiset I)
    (K0.of (wrapProjective hP Λ RD highest dw₀))) : TensorSpace wt)
set_option hygiene false in
local notation "vlh" => TensorModule.mk (Vμ) (Vμs) (lowestVector P μ weight w ⊗ₜ
  IrreducibleModule.hwv R (RatFunc.X : RatFunc ℚ) (dualWeight P μ weight hweight hm w hw hlong).1)

omit [FiniteDimensional Kf H] in
/-- **The class of `P⁰` is `v^a (v_l ⊗ v_h)`** (Webster, arXiv:1309.3796v3, §7.1, proof of
Proposition 7.5; Theorem 4.38): under the identification `tensorPairModuleEquiv` of the ordered
tensor product with `V_μ ⊗ V_{μ*}`, the wrap projective `P⁰ = e_W T` without grading shift has
class `v^a · v_l ⊗ v_h`, `a = divAngle2 C d` for the coevaluation word `d` of `w₀`. Webster's
`[P⁰] = v_l ⊗ v_h` is the class of `P⁰` shifted by the divided-power shift `a` (KL I, §2.5). -/
theorem tensorPairModuleEquiv_wrapProjective (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) :
    tensorPairModuleEquiv wt hwt₀ hwt₁ (wP₀) =
      ((RatFunc.X : RatFunc ℚ) ^ (a₀)) • vlh := by
  rw [rightTensorModuleEquiv_wrapProjective hP Λ RD highest dw₀ hR wt hwt, map_smul,
    tensorPairModuleEquiv_loadingVector, foldl_F_expandDiv (C := C), ← TensorProduct.smul_tmul',
    map_smul, smul_smul, map_mul, LusztigF.integralLaurentEval_T, integralLaurentEval_divQFact2,
    mul_inv, mul_assoc, inv_mul_cancel₀ (KL2Gamma.qToV_divQFact2_ne_zero C _), mul_one, ← zpow_neg,
    neg_neg]
  rfl

/-- The `U_q(g)`-equivariant identification `Φ = v^{-a} Φ_nat` of the ordered tensor product
`TensorSpace (μ, μ*)` with `V_μ ⊗ V_{μ*}`, normalized so that `Φ [P⁰] = v_l ⊗ v_h` for the
unshifted wrap projective (Webster, arXiv:1309.3796v3, §7.1, proof of Proposition 7.5), where
`Φ_nat = tensorPairModuleEquiv` and `a = divAngle2 C d`. -/
def wrapPairEquiv (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) :
    TensorSpace wt ≃ₗ[RatFunc ℚ] TensorModule (RatFunc ℚ) (Vμ) (Vμs) :=
  (tensorPairModuleEquiv wt hwt₀ hwt₁).trans
    (LinearEquiv.smulOfNeZero (RatFunc ℚ) _ ((RatFunc.X : RatFunc ℚ) ^ (-(a₀)))
      (zpow_ne_zero _ RatFunc.X_ne_zero))

omit [FiniteDimensional Kf H] in
theorem wrapPairEquiv_apply (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) (x : TensorSpace wt) :
    wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁ x =
      ((RatFunc.X : RatFunc ℚ) ^ (-(a₀))) • tensorPairModuleEquiv wt hwt₀ hwt₁ x :=
  rfl

omit [FiniteDimensional Kf H] in
/-- `wrapPairEquiv` is `U_q(g)`-equivariant. -/
theorem wrapPairEquiv_tensorRepresentation (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (u : LieLean.QuantumGroup R (RatFunc.X : RatFunc ℚ)) (x : TensorSpace wt) :
    wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁ (tensorRepresentation wt u x) =
      u • wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁ x := by
  rw [wrapPairEquiv_apply, wrapPairEquiv_apply, tensorPairModuleEquiv_tensorRepresentation,
    smul_algebra_smul_comm]

omit [FiniteDimensional Kf H] in
/-- `wrapPairEquiv [P⁰] = v_l ⊗ v_h` (Webster, arXiv:1309.3796v3, §7.1, proof of
Proposition 7.5). -/
theorem wrapPairEquiv_wrapProjective (hwt₀ : wt 0 = μ)
    (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) :
    wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁ (wP₀) = vlh := by
  rw [wrapPairEquiv_apply,
    tensorPairModuleEquiv_wrapProjective hP Λ RD highest P weight hweight w hw hlong hR wt hwt μ hm,
    smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]

set_option hygiene false in
local notation "G₀" =>
  stendhalGradingDatum (Λ₀) hP.gradingDatum (fun i => C.dot i i / 2 : I → ℤ) (dotDegree C hP)

include hΛ hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.5, coevaluation half**, with the identification
constructed: for a reduced expression `w` of `w₀`, a dominant weight `μ` and two red strands of
weights `(μ, μ*)`, the class functional of `L_μ` (the head of the wrap projective of the
coevaluation word) is `qtr_μ ∘ Φ` for `Φ = wrapPairEquiv = v^{-a} Φ_nat`, the
`U_q(g)`-equivariant identification with `Φ [P⁰] = v_l ⊗ v_h`. In terms of the natural
identification `Φ_nat = tensorPairModuleEquiv` (`wrapPairEquiv_apply`) this reads
`[- ⊗ L̇_μ] = v^{-a} qtr_μ ∘ Φ_nat`, `a = divAngle2 C d`, the shift of `P⁰` by the divided-power
grading of its word. -/
theorem classFunctional_coevaluationHead_eq_quantumTrace_wrapPairEquiv
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong) :
    classFunctional C hP hR (Λ₀) wt hwt (expandDiv dw₀) (coevaluationHeadGFin hP Λ RD highest dw₀) =
      quantumTrace P hR μ weight hweight hm w hw hlong ∘ₗ
        (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁).toLinearMap :=
  classFunctional_coevaluationHead_eq_quantumTrace_longest hP Λ RD highest hΛ hRD P weight
    hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ _
    (wrapPairEquiv_tensorRepresentation P weight hweight w hw hlong wt μ hm hwt₀ hwt₁)
    (wrapPairEquiv_wrapProjective hP Λ RD highest P weight hweight w hw hlong hR wt hwt μ hm
      hwt₀ hwt₁)

include hΛ hRD match_weight in
/-- **Webster, arXiv:1309.3796v3, Proposition 7.5, evaluation half**, with the identification
constructed: for every red-ordered loading `s` of the black content of `L_μ`,
`gdim (e(s) T ⊗_T L̇_μ) = qtr_μ (Φ [e(s) T])` (at `q = v`) for `Φ = wrapPairEquiv = v^{-a} Φ_nat`,
as in `classFunctional_coevaluationHead_eq_quantumTrace_wrapPairEquiv`. -/
theorem tensorDot_coevaluationHead_rightSequence_eq_quantumTrace_wrapPairEquiv
    [Finite (P.weylGroup C.toLusztig.isGeneralizedCartan_cartanMatrix)]
    [∀ ν : Multiset I, Module.Finite k (TensorProductAlgebra k Q (Λ₀) ν)ᵐᵒᵖ]
    (hwt₀ : wt 0 = μ) (hwt₁ : wt 1 = dualWeight P μ weight hweight hm w hw hlong)
    (s : Seq (stendhalWeight 2 (expandDiv dw₀ : Multiset I))) (hs : IsRedOrdered s) :
    LusztigF.integralLaurentEval (gdimPoly (balancedGrading k
        (TensorProductAlgebra k Q (Λ₀) (expandDiv dw₀))
        (Graded.submodule (oppositeGrade (tensorProductGrade (G₀) (expandDiv dw₀)))
          (leftIdeal (op (TensorProductAlgebra.mk Q (Λ₀) (expandDiv dw₀)
            (StendhalAlgebra.e s hs)))))
        (dotGrading (tensorReflectionG C hP (Λ₀) (expandDiv dw₀))
          (coevaluationHeadGFin hP Λ RD highest dw₀).grading))) =
      quantumTrace P hR μ weight hweight hm w hw hlong
        (wrapPairEquiv P weight hweight w hw hlong wt μ hm hwt₀ hwt₁
          (rightTensorModuleEquiv C hP hR (Λ₀) wt hwt (DirectSum.lof (LaurentPolynomial ℤ) _
            (rightTensorProjectiveGroup C hP (Λ₀)) (expandDiv dw₀)
            (K0.of (rightSequenceProj (G₀) s hs))))) :=
  tensorDot_coevaluationHead_rightSequence_eq_quantumTrace hP Λ RD highest hΛ hRD P weight
    hweight match_weight w hw hlong hR wt hwt μ hm hwt₀ hwt₁ _
    (wrapPairEquiv_tensorRepresentation P weight hweight w hw hlong wt μ hm hwt₀ hwt₁)
    (wrapPairEquiv_wrapProjective hP Λ RD highest P weight hweight w hw hlong hR wt hwt μ hm
      hwt₀ hwt₁) s hs

end Categorification.Stendhal.CupCap
