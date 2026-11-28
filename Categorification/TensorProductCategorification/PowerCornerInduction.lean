/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CyclotomicConcatLastStrand
import Categorification.TensorProductCategorification.PowerCornerMorita
import Categorification.Algebra.PiTensorProductNonUnitalCons
import Categorification.Algebra.InductionAlongConjugate

/-!
# The copy-sorted corner and induction

Webster, arXiv:1309.3796v3, Corollary 5.27: under the Morita equivalence between modules over
`⊗_j R^{Λ_j}(μ_j)` and over the cyclotomic KLR algebra `R^Λ(β)` of `g^{⊕n}`
(`copySortedEquivalence`), cyclotomic induction `F_{(j,i)}` of `g^{⊕n}` corresponds to cyclotomic
induction `F_i` in the factor `j` (`copySortedInductionIso`). That is, `g^{⊕n}` acts factorwise.

Let `μ'` be `μ` with one strand of colour `i` added to the part in copy `j`, and
`copyInd : ⊗_l R^{Λ_l}(μ_l) → ⊗_l R^{Λ_l}(μ'_l)` the last-strand inclusion on the factor `j`
(`copyInd`). The two maps `lastEmb ∘ φ_μ` and `φ_{μ'} ∘ copyInd` into `R^Λ(β')` (with `φ` the
copy-sorted corner maps, `copyCornerMap`) are conjugate (`isConjugateMaps_copyCornerMap`): along
the recursion defining `φ`, the added strand moves from the end of the word past the strands of
the later copies, which it crosses freely (`cycConcatVal_lastEmb_tmul`). Induction along
conjugate maps is isomorphic (`InductionAlong.conjugateIso`).
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup QuantumGroup.UDot KLR KLR.CycKLR KLR.KLRAlgebra KLR.CyclotomicAction
  CategoryTheory
open scoped TensorProduct

universe u w

/-- The cyclotomic polynomials `X^{Λ_j(i)}` of `g^{⊕n}`. -/
local notation:max "powX" Λ:max => powerCyc fun j i => (Polynomial.X : Polynomial _) ^ Λ j i

attribute [local instance 1100] cornerAlgebra

/-! ### Conjugate maps out of tensor products -/

section Tensor

variable {R : Type*} [CommRing R] {A B C : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [Ring C] [Algebra R C]

/-- Conjugacy of two nonunital algebra maps out of `A ⊗ B` is checked on pure tensors. -/
theorem isConjugateMaps_of_tmul (F G : A ⊗[R] B →ₙₐ[R] C) {U U' : C}
    (heq : ∀ a b, G (a ⊗ₜ b) = U * F (a ⊗ₜ b) * U')
    (hint : ∀ a b, F (a ⊗ₜ b) * U' = U' * G (a ⊗ₜ b))
    (hcan : ∀ a b, F (a ⊗ₜ b) * U' * U = F (a ⊗ₜ b)) : IsConjugateMaps F G U U' where
  eq x := by
    induction x with
    | tmul a b => exact heq a b
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, add_mul]
  intertwine x := by
    induction x with
    | tmul a b => exact hint a b
    | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy, mul_add]
  cancel x := by
    induction x with
    | tmul a b => exact hcan a b
    | add x y hx hy => rw [map_add, add_mul, add_mul, hx, hy]

variable {A' B' T : Type*} [Ring A'] [Algebra R A'] [Ring B'] [Algebra R B'] [Ring T]
  [Algebra R T]

/-- **Conjugacy on the second tensor factor.** If `f₂` and `g₂` are conjugate by `V, V'`, then
`K ∘ (ρ ⊗ f₂)` and `K ∘ (ρ ⊗ g₂)` are conjugate by `K(1 ⊗ V)`, `K(1 ⊗ V')`. -/
theorem isConjugateMaps_tensor_right (K : A' ⊗[R] B' →ₙₐ[R] C) (ρ : A →ₙₐ[R] A')
    (f₂ g₂ : T →ₙₐ[R] B') {V V' : B'} (hc : IsConjugateMaps f₂ g₂ V V') :
    IsConjugateMaps (K.comp (tensorMapNonUnital ρ f₂)) (K.comp (tensorMapNonUnital ρ g₂))
      (K (1 ⊗ₜ V)) (K (1 ⊗ₜ V')) := by
  refine isConjugateMaps_of_tmul _ _ (fun a b => ?_) (fun a b => ?_) (fun a b => ?_) <;>
    simp only [NonUnitalAlgHom.comp_apply, tensorMapNonUnital_tmul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · rw [hc.eq]
  · rw [hc.intertwine]
  · rw [hc.cancel]

end Tensor

/-! ### The concatenation steps -/

section Concat

variable {J : Type u} [DecidableEq J] {k : Type u} [Field k] {P : J → J → MvPolynomial (Fin 2) k}
  (a : J → Polynomial k) {c : J} {A T : Type u} [Ring A] [Algebra k A] [Ring T] [Algebra k T]

/-- **The step on the second factor**: conjugate maps into `R^a(δ')` give conjugate maps after
concatenation with a first factor. -/
theorem isConjugateMaps_concat_right {ν ν' δ' δ : Multiset J} (h' : {c} + ν' = δ')
    (h : {c} + (ν + ν') = δ) (h₂ : ν + δ' = δ) (hd : ∀ x ∈ ν, x ∉ ν')
    (hq : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1) (hd' : ∀ x ∈ ν, x ∉ δ')
    (hq' : ∀ x ∈ ν, ∀ y ∈ δ', P x y = 1) (ρ : A →ₙₐ[k] CycKLR k P a ν)
    (φ : T →ₙₐ[k] CycKLR k P a ν') (ψ : T →ₙₐ[k] CycKLR k P a δ') {V V' : CycKLR k P a δ'}
    (hc : IsConjugateMaps (fun t => lastEmb P a c h' (φ t)) ψ V V') :
    IsConjugateMaps
      (fun x => lastEmb P a c h (cycConcatVal a hd hq (tensorMapNonUnital ρ φ x)))
      (fun x => castCyc P a h₂ (cycConcatVal a hd' hq' (tensorMapNonUnital ρ ψ x)))
      (castCyc P a h₂ (cycConcatVal a hd' hq' (1 ⊗ₜ V)))
      (castCyc P a h₂ (cycConcatVal a hd' hq' (1 ⊗ₜ V'))) := by
  let K := (castCycHom a h₂).comp (cycConcatVal a hd' hq')
  have hK := isConjugateMaps_tensor_right K ρ ((lastEmbAlg a c h').comp φ) ψ hc
  refine hK.congr (fun x => ?_) (fun _ => rfl)
  induction x with
  | tmul u z => exact cycConcatVal_tmul_lastEmb a h' h h₂ hd hq hd' hq' (ρ u) (φ z)
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, map_add]

/-- **The step on the first factor**: the added strand moves past the strands of `ν'`, which it
crosses freely. -/
theorem isConjugateMaps_concat_left (hsym : KLRSymm P) {ν ν' δ₁ δ : Multiset J}
    (hfree : CrossesFreely P c ν') (h₁ : {c} + ν = δ₁) (h₂ : δ₁ + ν' = δ) (h : {c} + (ν + ν') = δ)
    (h₃ : ν + ({c} + ν') = δ) (hd : ∀ x ∈ ν, x ∉ ν') (hq : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1)
    (hd₁ : ∀ x ∈ δ₁, x ∉ ν') (hq₁ : ∀ x ∈ δ₁, ∀ y ∈ ν', P x y = 1)
    (ρ : A →ₙₐ[k] CycKLR k P a ν) (φ : T →ₙₐ[k] CycKLR k P a ν') :
    IsConjugateMaps
      (fun x => lastEmb P a c h (cycConcatVal a hd hq (tensorMapNonUnital ρ φ x)))
      (fun x => castCyc P a h₂ (cycConcatVal a hd₁ hq₁
        (tensorMapNonUnital ((lastEmbAlg a c h₁).comp ρ) φ x)))
      (cycMoveL a h₃) (cycMoveR a h₃) := by
  have H := fun u z => cycConcatVal_lastEmb_tmul a hsym hfree h₁ h₂ h h₃ hd hq hd₁ hq₁ (ρ u) (φ z)
  exact isConjugateMaps_of_tmul
    ((lastEmbAlg a c h).comp ((cycConcatVal a hd hq).comp (tensorMapNonUnital ρ φ)))
    ((castCycHom a h₂).comp ((cycConcatVal a hd₁ hq₁).comp
      (tensorMapNonUnital ((lastEmbAlg a c h₁).comp ρ) φ)))
    (fun u z => (H u z).1) (fun u z => (H u z).2.1) (fun u z => (H u z).2.2)

end Concat

/-! ### Adding a strand in one copy -/

variable {I : Type u} [DecidableEq I] {n : ℕ}

/-- **Adding a strand of colour `i` in copy `j`**: `{(j, i)} + assemble μ = assemble μ'` when
`μ'_j = {i} + μ_j` and `μ'_l = μ_l` for `l ≠ j`. -/
theorem single_add_assemble {μ μ' : Fin n → Multiset I} {j : Fin n} {i : I}
    (hj : {i} + μ j = μ' j) (hl : ∀ l, l ≠ j → μ l = μ' l) :
    {(j, i)} + assemble μ = assemble μ' := by
  rw [← assemble_copyPart ({(j, i)} + assemble μ)]
  congr 1
  funext l
  rw [copyPart_add, copyPart_assemble]
  by_cases hlj : l = j
  · subst hlj
    rw [← hj]
    simp [copyPart, Multiset.filter_singleton]
  · rw [hl l hlj]
    simp [copyPart, Multiset.filter_singleton, Ne.symm hlj]

variable {k : Type u} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- The factor maps of induction in copy `j`: the last-strand inclusion `R^{Λ_j}(μ_j) →
R^{Λ_j}(μ'_j)` on the factor `j`, the identification `R^{Λ_l}(μ_l) = R^{Λ_l}(μ'_l)` on the
others. -/
noncomputable def copyFactor (Λ : Fin n → I → ℕ) (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I)
    (hj : {i} + μ j = μ' j) (hl : ∀ l, l ≠ j → μ l = μ' l) (l : Fin n) :
    CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ l i) (μ l) →ₙₐ[k]
      CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ l i) (μ' l) :=
  if hlj : l = j then lastEmbAlg _ i (by subst hlj; exact hj) else castCycHom _ (hl l hlj)

/-- **Cyclotomic induction in copy `j`**, `⊗_l R^{Λ_l}(μ_l) → ⊗_l R^{Λ_l}(μ'_l)`: the
last-strand inclusion of colour `i` on the factor `j`. -/
noncomputable def copyInd (Λ : Fin n → I → ℕ) (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I)
    (hj : {i} + μ j = μ' j) (hl : ∀ l, l ≠ j → μ l = μ' l) :
    CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ' :=
  PiTensorProduct.nonUnitalMap (copyFactor Λ μ μ' j i hj hl)

section Factor

variable (Λ : Fin n → I → ℕ) (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I)
  (hj : {i} + μ j = μ' j) (hl : ∀ l, l ≠ j → μ l = μ' l)

theorem copyFactor_self :
    copyFactor (k := k) (Q := Q) Λ μ μ' j i hj hl j = lastEmbAlg _ i hj := by
  unfold copyFactor
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem copyFactor_of_ne {l : Fin n} (hlj : l ≠ j) :
    copyFactor (k := k) (Q := Q) Λ μ μ' j i hj hl l = castCycHom _ (hl l hlj) := by
  unfold copyFactor
  split_ifs with h
  · exact absurd h hlj
  · rfl

end Factor

theorem copyFactor_succ {n : ℕ} (Λ : Fin (n + 1) → I → ℕ) (μ μ' : Fin (n + 1) → Multiset I)
    (j : Fin n) (i : I) (hj : {i} + μ j.succ = μ' j.succ) (hl : ∀ l, l ≠ j.succ → μ l = μ' l)
    (hl' : ∀ l, l ≠ j → μ l.succ = μ' l.succ) (l : Fin n) :
    copyFactor (k := k) (Q := Q) Λ μ μ' j.succ i hj hl l.succ =
      copyFactor (fun l => Λ l.succ) (fun l => μ l.succ) (fun l => μ' l.succ) j i hj hl' l := by
  by_cases hlj : l = j
  · subst hlj
    rw [copyFactor_self, copyFactor_self]
  · rw [copyFactor_of_ne _ _ _ _ _ _ _ (fun h => hlj (Fin.succ_injective _ h)),
      copyFactor_of_ne _ _ _ _ _ _ _ hlj]

/-! ### Compatibilities of the reindexings -/

theorem cycCongrQ_lastEmb {J : Type*} [DecidableEq J] {P P' : J → J → MvPolynomial (Fin 2) k}
    (e : P = P') (a : J → Polynomial k) (c : J) {β δ : Multiset J} (h : {c} + β = δ)
    (z : CycKLR k P a β) :
    cycCongrQ e a δ (lastEmb P a c h z) = lastEmb P' a c h (cycCongrQ e a β z) := by
  subst e
  rfl

theorem reindexSucc_lastEmb (Λ : Fin (n + 1) → I → ℕ) {γ γ' : Multiset (Fin n × I)} (c : Fin n × I)
    (h : {c} + γ = γ')
    (h' : {(c.1.succ, c.2)} + γ.map (fun c => (c.1.succ, c.2)) = γ'.map fun c => (c.1.succ, c.2))
    (z : CycKLR k (powerQ Q n) (powX (fun j => Λ j.succ)) γ) :
    reindexSucc Λ γ' (lastEmb _ _ c h z) = lastEmb _ (powX Λ) (c.1.succ, c.2) h'
      (reindexSucc Λ γ z) := by
  exact (congrArg (CycKLR.reindexEquiv succ_injective_prod (powerQ Q (n + 1)) γ' (powX Λ))
    (cycCongrQ_lastEmb powerQ_succ_succ.symm _ c h z)).trans
    (CycKLR.reindexEquiv_lastEmb succ_injective_prod (powerQ Q (n + 1)) (powX Λ) c h h' _)

theorem reindexZero_lastEmb (Λ : Fin (n + 1) → I → ℕ) {β β' : Multiset I} (i : I)
    (h : {i} + β = β') (h' : {((0 : Fin (n + 1)), i)} + β.map (Prod.mk 0) = β'.map (Prod.mk 0))
    (z : CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ 0 i) β) :
    reindexZero Λ β' (lastEmb _ _ i h z) = lastEmb _ (powX Λ) (0, i) h' (reindexZero Λ β z) := by
  exact (congrArg (CycKLR.reindexEquiv (Prod.mk_right_injective (0 : Fin (n + 1)))
    (powerQ Q (n + 1)) β' (powX Λ)) (cycCongrQ_lastEmb powerQ_zero_zero.symm _ i h z)).trans
    (CycKLR.reindexEquiv_lastEmb (Prod.mk_right_injective (0 : Fin (n + 1)))
      (powerQ Q (n + 1)) (powX Λ) i h h' _)

theorem reindexZero_castCyc (Λ : Fin (n + 1) → I → ℕ) {β β' : Multiset I} (e : β = β')
    (z : CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ 0 i) β) :
    reindexZero Λ β' (castCyc _ _ e z) =
      castCyc _ (powX Λ) (congrArg (Multiset.map (Prod.mk 0)) e) (reindexZero Λ β z) := by
  subst e
  rfl

theorem reindexSucc_castCyc (Λ : Fin (n + 1) → I → ℕ) {γ γ' : Multiset (Fin n × I)}
    (e : γ = γ') (z : CycKLR k (powerQ Q n) (powX (fun j => Λ j.succ)) γ) :
    reindexSucc Λ γ' (castCyc _ _ e z) =
      castCyc _ (powX Λ) (congrArg (Multiset.map fun c : Fin n × I => (c.1.succ, c.2)) e)
        (reindexSucc Λ γ z) := by
  subst e
  rfl

/-! ### The copy-sorted corner map along the recursion -/

theorem copyCornerMap_succ_apply (Λ : Fin (n + 1) → I → ℕ) (μ : Fin (n + 1) → Multiset I)
    (x : CopyTensor Q Λ μ) :
    copyCornerMap Λ μ x = castCyc _ (powX Λ) (assemble_succ μ).symm
      (cycConcatVal (powX Λ) (disj_of_copy copy_zero_of_mem copy_ne_zero_of_mem)
        (powerQ_eq_one_of_copy copy_zero_of_mem copy_ne_zero_of_mem)
        (tensorMapNonUnital (reindexZero Λ (μ 0)).toAlgHom.toNonUnitalAlgHom
          ((reindexSucc Λ _).toAlgHom.toNonUnitalAlgHom.comp
            (copyCornerMap (fun j => Λ j.succ) (fun j => μ j.succ)))
          (PiTensorProduct.consAlgEquiv k
            (fun r => CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ r i) (μ r)) x))) :=
  rfl

/-- The copy-sorted corner map commutes with the identifications along equal parts. -/
theorem copyCornerMap_castCyc (Λ : Fin n → I → ℕ) (μ μ'' : Fin n → Multiset I)
    (e : ∀ l, μ l = μ'' l) (x : CopyTensor Q Λ μ) :
    copyCornerMap Λ μ'' (PiTensorProduct.nonUnitalMap (fun l => castCycHom _ (e l)) x) =
      castCyc _ (powX Λ) (congrArg assemble (funext e)) (copyCornerMap Λ μ x) := by
  obtain rfl : μ = μ'' := funext e
  rw [PiTensorProduct.nonUnitalMap_apply_of_forall fun _ _ => rfl]
  rfl

/-- **The two ways of adding a strand in copy `j` are conjugate**: for `μ'` obtained from `μ` by
adding a strand of colour `i` in copy `j`, the maps `lastEmb ∘ φ_μ` and `φ_{μ'} ∘ copyInd` into
`R^Λ(assemble μ')` are conjugate, for `φ` the copy-sorted corner maps; over a field, for
symmetric `Q` (Webster, arXiv:1309.3796v3, Corollary 5.27). -/
theorem isConjugateMaps_copyCornerMap (hQ : KLRSymm Q) :
    ∀ {n : ℕ} (Λ : Fin n → I → ℕ) (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I)
      (hj : {i} + μ j = μ' j) (hl : ∀ l, l ≠ j → μ l = μ' l)
      (h : {(j, i)} + assemble μ = assemble μ'),
      ∃ U U' : CycKLR k (powerQ Q n) (powX Λ) (assemble μ'),
        IsConjugateMaps
          (fun x : CopyTensor Q Λ μ => lastEmb _ (powX Λ) (j, i) h (copyCornerMap Λ μ x))
          (fun x => copyCornerMap Λ μ' (copyInd Λ μ μ' j i hj hl x)) U U'
  | 0, _, _, _, j, _, _, _, _ => j.elim0
  | n + 1, Λ, μ, μ', j, i, hj, hl, h => by
    have hd := disj_of_copy (copy_zero_of_mem (μ := μ 0))
      (copy_ne_zero_of_mem (γ := assemble fun l => μ l.succ))
    have hq := powerQ_eq_one_of_copy (Q := Q) (copy_zero_of_mem (μ := μ 0))
      (copy_ne_zero_of_mem (γ := assemble fun l => μ l.succ))
    have hfx : ∀ hfh : {(j, i)} + ((μ 0).map (Prod.mk 0) +
        (assemble fun l => μ l.succ).map fun c => (c.1.succ, c.2)) = assemble μ',
        ∀ x : CopyTensor Q Λ μ, lastEmb _ (powX Λ) (j, i) h (copyCornerMap Λ μ x) =
          lastEmb _ (powX Λ) (j, i) hfh (cycConcatVal (powX Λ) hd hq
            (tensorMapNonUnital (reindexZero Λ (μ 0)).toAlgHom.toNonUnitalAlgHom
              ((reindexSucc Λ _).toAlgHom.toNonUnitalAlgHom.comp
                (copyCornerMap (fun j => Λ j.succ) (fun j => μ j.succ)))
              (PiTensorProduct.consAlgEquiv k
                (fun r => CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ r i) (μ r))
                x))) := fun _ x => by
      rw [copyCornerMap_succ_apply, lastEmb_castCyc]
    have hfh : {(j, i)} + ((μ 0).map (Prod.mk 0) +
        (assemble fun l => μ l.succ).map fun c => (c.1.succ, c.2)) = assemble μ' := by
      rw [← assemble_succ]; exact h
    cases j using Fin.cases with
    | zero =>
      have e_s : ∀ l : Fin n, μ l.succ = μ' l.succ := fun l => hl l.succ (Fin.succ_ne_zero l)
      have eγ : (assemble fun l => μ l.succ) = assemble fun l => μ' l.succ :=
        congrArg assemble (funext e_s)
      have h₁ : {((0 : Fin (n + 1)), i)} + (μ 0).map (Prod.mk 0) = (μ' 0).map (Prod.mk 0) := by
        rw [← hj, Multiset.map_add, Multiset.map_singleton]
      have h₂ : (μ' 0).map (Prod.mk 0) +
          (assemble fun l => μ l.succ).map (fun c => (c.1.succ, c.2)) = assemble μ' := by
        rw [assemble_succ μ', eγ]
      have h₃ : (μ 0).map (Prod.mk 0) + ({((0 : Fin (n + 1)), i)} +
          (assemble fun l => μ l.succ).map (fun c => (c.1.succ, c.2))) = assemble μ' := by
        rw [add_left_comm, ← add_assoc, h₁, h₂]
      have hd₁ := disj_of_copy (copy_zero_of_mem (μ := μ' 0))
        (copy_ne_zero_of_mem (γ := assemble fun l => μ l.succ))
      have hq₁ := powerQ_eq_one_of_copy (Q := Q) (copy_zero_of_mem (μ := μ' 0))
        (copy_ne_zero_of_mem (γ := assemble fun l => μ l.succ))
      have hfree : CrossesFreely (powerQ Q (n + 1)) ((0 : Fin (n + 1)), i)
          ((assemble fun l => μ l.succ).map fun c => (c.1.succ, c.2)) := fun y hy =>
        ⟨fun e => copy_ne_zero_of_mem y hy (by rw [e]),
          powerQ_of_ne Q (fun e => copy_ne_zero_of_mem y hy e.symm),
          powerQ_of_ne Q (copy_ne_zero_of_mem y hy)⟩
      have H := isConjugateMaps_concat_left (powX Λ) (klrSymm_powerQ hQ) hfree h₁ h₂ hfh h₃ hd hq
        hd₁ hq₁ (reindexZero Λ (μ 0)).toAlgHom.toNonUnitalAlgHom
        ((reindexSucc Λ _).toAlgHom.toNonUnitalAlgHom.comp
          (copyCornerMap (fun j => Λ j.succ) (fun j => μ j.succ)))
      refine ⟨_, _, (H.precomp (PiTensorProduct.consAlgEquiv k
        (fun r => CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ r i) (μ r)))).congr
        (fun x => (hfx hfh x).symm) (fun x => ?_)⟩
      dsimp only
      rw [copyCornerMap_succ_apply, copyInd, PiTensorProduct.consAlgEquiv_nonUnitalMap]
      generalize PiTensorProduct.consAlgEquiv k
        (fun r => CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ r i) (μ r)) x = t
      induction t with
      | tmul a b =>
        rw [tensorMapNonUnital_tmul, tensorMapNonUnital_tmul, tensorMapNonUnital_tmul,
          copyFactor_self,
          PiTensorProduct.nonUnitalMap_congr (fun l => copyFactor_of_ne Λ μ μ' 0 i hj hl
            (Fin.succ_ne_zero l))]
        change castCyc _ _ h₂ (cycConcatVal _ hd₁ hq₁ (lastEmb _ _ _ h₁ (reindexZero Λ (μ 0) a) ⊗ₜ
          reindexSucc Λ _ (copyCornerMap _ _ b))) = castCyc _ _ (assemble_succ μ').symm
          (cycConcatVal _ _ _ (reindexZero Λ (μ' 0) (lastEmb _ _ i hj a) ⊗ₜ reindexSucc Λ _
            (copyCornerMap _ _ (PiTensorProduct.nonUnitalMap _ b))))
        rw [reindexZero_lastEmb Λ i hj h₁, copyCornerMap_castCyc _ _ _ e_s, reindexSucc_castCyc,
          cycConcatVal_tmul_castCyc _ _ hd₁ hq₁, castCyc_castCyc]
      | add x y hx hy => simp only [map_add, hx, hy]
    | succ j' =>
      have hl' : ∀ l : Fin n, l ≠ j' → μ l.succ = μ' l.succ := fun l hlj =>
        hl l.succ fun e => hlj (Fin.succ_injective _ e)
      have ht := single_add_assemble (μ := fun l => μ l.succ) (μ' := fun l => μ' l.succ) hj hl'
      obtain ⟨V, V', hc⟩ := isConjugateMaps_copyCornerMap hQ (fun l => Λ l.succ)
        (fun l => μ l.succ) (fun l => μ' l.succ) j' i hj hl' ht
      have ht' : {(j'.succ, i)} + (assemble fun l => μ l.succ).map (fun c => (c.1.succ, c.2)) =
          (assemble fun l => μ' l.succ).map (fun c => (c.1.succ, c.2)) := by
        rw [← ht, Multiset.map_add, Multiset.map_singleton]
      have hc2 := (hc.map (reindexSucc (Q := Q) Λ (assemble fun l => μ' l.succ))).congr
        (f' := fun t => lastEmb _ (powX Λ) (j'.succ, i) ht'
          (reindexSucc Λ _ (copyCornerMap (fun l => Λ l.succ) (fun l => μ l.succ) t)))
        (fun t => reindexSucc_lastEmb Λ (j', i) ht ht' _) (fun _ => rfl)
      have h0 : μ 0 = μ' 0 := hl 0 (Fin.succ_ne_zero j').symm
      have h₂ : (μ 0).map (Prod.mk 0) +
          (assemble fun l => μ' l.succ).map (fun c => (c.1.succ, c.2)) = assemble μ' := by
        rw [assemble_succ μ', h0]
      have hd' := disj_of_copy (copy_zero_of_mem (μ := μ 0))
        (copy_ne_zero_of_mem (γ := assemble fun l => μ' l.succ))
      have hq' := powerQ_eq_one_of_copy (Q := Q) (copy_zero_of_mem (μ := μ 0))
        (copy_ne_zero_of_mem (γ := assemble fun l => μ' l.succ))
      have H := isConjugateMaps_concat_right (powX Λ) ht' hfh h₂ hd hq hd' hq'
        (reindexZero Λ (μ 0)).toAlgHom.toNonUnitalAlgHom
        ((reindexSucc Λ _).toAlgHom.toNonUnitalAlgHom.comp
          (copyCornerMap (fun j => Λ j.succ) (fun j => μ j.succ)))
        ((reindexSucc Λ _).toAlgHom.toNonUnitalAlgHom.comp
          ((copyCornerMap (fun j => Λ j.succ) (fun j => μ' j.succ)).comp
            (copyInd (fun l => Λ l.succ) (fun l => μ l.succ) (fun l => μ' l.succ) j' i hj hl')))
        hc2
      refine ⟨_, _, (H.precomp (PiTensorProduct.consAlgEquiv k
        (fun r => CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ r i) (μ r)))).congr
        (fun x => (hfx hfh x).symm) (fun x => ?_)⟩
      dsimp only
      rw [copyCornerMap_succ_apply, show copyInd Λ μ μ' j'.succ i hj hl x =
        PiTensorProduct.nonUnitalMap (copyFactor Λ μ μ' j'.succ i hj hl) x from rfl,
        PiTensorProduct.consAlgEquiv_nonUnitalMap]
      generalize PiTensorProduct.consAlgEquiv k
        (fun r => CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ r i) (μ r)) x = t
      induction t with
      | tmul a b =>
        rw [tensorMapNonUnital_tmul, tensorMapNonUnital_tmul, tensorMapNonUnital_tmul,
          copyFactor_of_ne _ _ _ _ _ _ _ (Fin.succ_ne_zero j').symm,
          PiTensorProduct.nonUnitalMap_congr (copyFactor_succ Λ μ μ' j' i hj hl hl')]
        change castCyc _ _ h₂ (cycConcatVal _ hd' hq' (reindexZero Λ (μ 0) a ⊗ₜ
          reindexSucc Λ _ (copyCornerMap _ _ (copyInd _ _ _ j' i hj hl' b)))) =
          castCyc _ _ (assemble_succ μ').symm (cycConcatVal _ _ _
            (reindexZero Λ (μ' 0) (castCyc _ _ h0 a) ⊗ₜ reindexSucc Λ _
              (copyCornerMap _ _ (copyInd _ _ _ j' i hj hl' b))))
        rw [reindexZero_castCyc, cycConcatVal_castCyc_tmul _ _ hd' hq', castCyc_castCyc]
      | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Induction under the Morita equivalence -/

theorem copySortedEquivalence_functor {C : CartanDatum I} (hP : IsRouquierQ C Q)
    (Λ : Fin n → I → ℕ) (μ : Fin n → Multiset I) :
    (copySortedEquivalence.{u, w} hP Λ μ).functor = InductionAlong.functor.{u, w}
      ((copyCornerMap Λ μ : CopyTensor Q Λ μ →ₙₐ[k] _) : CopyTensor Q Λ μ →ₙ+* _) :=
  rfl

/-- The conjugacy of `isConjugateMaps_copyCornerMap`, for the underlying ring maps. -/
theorem exists_isConjugateMaps_ringHom (hQ : KLRSymm Q) (Λ : Fin n → I → ℕ)
    (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I) (hj : {i} + μ j = μ' j)
    (hl : ∀ l, l ≠ j → μ l = μ' l) :
    ∃ U U' : CycKLR k (powerQ Q n) (powX Λ) (assemble μ'), IsConjugateMaps
      ⇑((lastEmb (powerQ Q n) (powX Λ) (j, i) (single_add_assemble hj hl)).comp
        ((copyCornerMap Λ μ : CopyTensor Q Λ μ →ₙₐ[k] _) : CopyTensor Q Λ μ →ₙ+* _))
      ⇑(((copyCornerMap Λ μ' : CopyTensor Q Λ μ' →ₙₐ[k] _) : CopyTensor Q Λ μ' →ₙ+* _).comp
        ((copyInd Λ μ μ' j i hj hl : CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ') :
          CopyTensor Q Λ μ →ₙ+* CopyTensor Q Λ μ')) U U' := by
  obtain ⟨U, U', hc⟩ := isConjugateMaps_copyCornerMap hQ Λ μ μ' j i hj hl
    (single_add_assemble hj hl)
  exact ⟨U, U', hc.congr (fun _ => rfl) (fun _ => rfl)⟩

/-- Induction along the copy-sorted corner map followed by `F_{(j,i)}` is induction along
`copyInd` followed by induction along the copy-sorted corner map. -/
noncomputable def copyCornerInductionIso (hQ : KLRSymm Q) (Λ : Fin n → I → ℕ)
    (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I) (hj : {i} + μ j = μ' j)
    (hl : ∀ l, l ≠ j → μ l = μ' l) :
    InductionAlong.functor.{u, w}
          ((copyCornerMap Λ μ : CopyTensor Q Λ μ →ₙₐ[k] _) : CopyTensor Q Λ μ →ₙ+* _) ⋙
        InductionAlong.functor.{u, w}
          (lastEmb (powerQ Q n) (powX Λ) (j, i) (single_add_assemble hj hl)) ≅
      InductionAlong.functor.{u, w}
          ((copyInd Λ μ μ' j i hj hl : CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ') :
            CopyTensor Q Λ μ →ₙ+* CopyTensor Q Λ μ') ⋙
        InductionAlong.functor.{u, w}
          ((copyCornerMap Λ μ' : CopyTensor Q Λ μ' →ₙₐ[k] _) : CopyTensor Q Λ μ' →ₙ+* _) :=
  InductionAlong.compIso.{u, w} _ _ ≪≫
    InductionAlong.conjugateIso.{u, w} (Classical.choose_spec (Classical.choose_spec
      (exists_isConjugateMaps_ringHom hQ Λ μ μ' j i hj hl))) ≪≫
    (InductionAlong.compIso.{u, w} _ _).symm

/-- **Webster, arXiv:1309.3796v3, Corollary 5.27: `g^{⊕n}` acts factorwise.** Under the Morita
equivalences `⊗_l R^{Λ_l}(μ_l)-mod ≌ R^Λ(assemble μ)-mod` (`copySortedEquivalence`), cyclotomic
induction `F_{(j,i)}` of `g^{⊕n}` corresponds to induction along the last-strand inclusion of
colour `i` in the factor `j` (`copyInd`); over a field, for Rouquier parameters `Q` and
cyclotomic polynomials `X^{Λ_j(i)}`. -/
noncomputable def copySortedInductionIso {C : CartanDatum I} (hP : IsRouquierQ C Q)
    (Λ : Fin n → I → ℕ) (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I) (hj : {i} + μ j = μ' j)
    (hl : ∀ l, l ≠ j → μ l = μ' l) :
    (copySortedEquivalence.{u, w} hP Λ μ).functor ⋙
        ind.{u, u, w} (powerQ Q n) (powX Λ) (j, i) (single_add_assemble hj hl) ≅
      InductionAlong.functor.{u, w}
          ((copyInd Λ μ μ' j i hj hl : CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ') :
            CopyTensor Q Λ μ →ₙ+* CopyTensor Q Λ μ') ⋙
        (copySortedEquivalence.{u, w} hP Λ μ').functor :=
  copyCornerInductionIso.{u, w} (IsRouquierQ.klrSymm hP) Λ μ μ' j i hj hl

end Categorification.TensorProductCategorification
