/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.PowerCyclotomicConcat
import Categorification.KLR.ConcatLastStrand
import Categorification.KLR.ReindexLastStrand

/-!
# Cyclotomic concatenation and the last-strand inclusion

The cyclotomic forms of `KLR.ConcatLastStrand`: for orthogonal colours `ν`, `ν'` and the
cyclotomic concatenation `ι : R^a(ν) ⊗ R^a(ν') → R^a(ν + ν')` (`cycConcatVal`),

* `ι(u ⊗ lastEmb z) = lastEmb (ι(u ⊗ z))` (`cycConcatVal_tmul_lastEmb`);
* if the added colour `c` crosses the colours of `ν'` freely, then
  `ι(lastEmb u ⊗ z) = U · lastEmb (ι(u ⊗ z)) · U'`, `lastEmb (ι t) · U' = U' · ι(lastEmb u ⊗ z)` and
  `lastEmb (ι t) · U' U = lastEmb (ι t)` for the images `U`, `U'` of `moveL`, `moveR`
  (`cycConcatVal_lastEmb_tmul`).

These are the steps of the compatibility of the copy-sorted corner of the cyclotomic KLR algebra
of `g^{⊕n}` with induction (Webster, arXiv:1309.3796v3, Corollary 5.27).
-/

namespace Categorification.TensorProductCategorification

open KLR KLR.CycKLR KLR.KLRAlgebra KLR.CyclotomicAction
open scoped TensorProduct

variable {J : Type*} [DecidableEq J] {k : Type*} [Field k] {P : J → J → MvPolynomial (Fin 2) k}
  (a : J → Polynomial k)

/-- The last-strand inclusion of cyclotomic quotients as a nonunital algebra map. -/
noncomputable def lastEmbAlg (c : J) {β δ : Multiset J} (h : {c} + β = δ) :
    CycKLR k P a β →ₙₐ[k] CycKLR k P a δ :=
  (castCycHom a h).comp (AbsentColour.cyclotomicLast P c a β)

theorem lastEmbAlg_apply (c : J) {β δ : Multiset J} (h : {c} + β = δ) (z : CycKLR k P a β) :
    lastEmbAlg a c h z = lastEmb P a c h z :=
  rfl

theorem castCyc_castCyc {μ μ' μ'' : Multiset J} (h : μ = μ') (h' : μ' = μ'')
    (z : CycKLR k P a μ) : castCyc P a h' (castCyc P a h z) = castCyc P a (h.trans h') z := by
  subst h
  subst h'
  rfl

theorem castCyc_lastEmb (c : J) {β δ δ' : Multiset J} (h : {c} + β = δ) (h' : δ = δ')
    (z : CycKLR k P a β) : castCyc P a h' (lastEmb P a c h z) = lastEmb P a c (h.trans h') z := by
  subst h'
  rfl

theorem lastEmb_castCyc (c : J) {β β' δ : Multiset J} (h' : β = β') (h : {c} + β' = δ)
    (z : CycKLR k P a β) :
    lastEmb P a c h (castCyc P a h' z) = lastEmb P a c ((congrArg _ h').trans h) z := by
  subst h'
  rfl

variable {ν ν' : Multiset J}

theorem cycConcatVal_castCyc_tmul {ν₁ : Multiset J} (e : ν = ν₁)
    (hd : ∀ x ∈ ν, x ∉ ν') (hq : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1)
    (hd₁ : ∀ x ∈ ν₁, x ∉ ν') (hq₁ : ∀ x ∈ ν₁, ∀ y ∈ ν', P x y = 1)
    (u : CycKLR k P a ν) (z : CycKLR k P a ν') :
    cycConcatVal a hd₁ hq₁ (castCyc P a e u ⊗ₜ z) =
      castCyc P a (congrArg (· + ν') e) (cycConcatVal a hd hq (u ⊗ₜ z)) := by
  subst e
  rfl

theorem cycConcatVal_tmul_castCyc {ν₁ : Multiset J} (e : ν' = ν₁)
    (hd : ∀ x ∈ ν, x ∉ ν') (hq : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1)
    (hd₁ : ∀ x ∈ ν, x ∉ ν₁) (hq₁ : ∀ x ∈ ν, ∀ y ∈ ν₁, P x y = 1)
    (u : CycKLR k P a ν) (z : CycKLR k P a ν') :
    cycConcatVal a hd₁ hq₁ (u ⊗ₜ castCyc P a e z) =
      castCyc P a (congrArg (ν + ·) e) (cycConcatVal a hd hq (u ⊗ₜ z)) := by
  subst e
  rfl

theorem cycConcatVal_mk_tmul_mk (hd : ∀ x ∈ ν, x ∉ ν') (hq : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1)
    (r : KLRAlgebra k P ν) (s : KLRAlgebra k P ν') :
    cycConcatVal a hd hq (mk k P a ν r ⊗ₜ mk k P a ν' s) =
      mk k P a (ν + ν') (concat P ν ν' (r ⊗ₜ s)) :=
  cycConcatHom_tmul_mk a hd hq r s

variable {c : J}

/-- **Cyclotomic concatenation with a last strand on the second factor.** -/
theorem cycConcatVal_tmul_lastEmb {δ' δ : Multiset J} (h' : {c} + ν' = δ')
    (h : {c} + (ν + ν') = δ) (h₂ : ν + δ' = δ) (hd : ∀ x ∈ ν, x ∉ ν')
    (hq : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1) (hd' : ∀ x ∈ ν, x ∉ δ')
    (hq' : ∀ x ∈ ν, ∀ y ∈ δ', P x y = 1) (u : CycKLR k P a ν) (z : CycKLR k P a ν') :
    castCyc P a h₂ (cycConcatVal a hd' hq' (u ⊗ₜ lastEmb P a c h' z)) =
      lastEmb P a c h (cycConcatVal a hd hq (u ⊗ₜ z)) := by
  obtain ⟨r, rfl⟩ := mk_surjective u
  obtain ⟨s, rfl⟩ := mk_surjective z
  rw [lastEmb_mk, cycConcatVal_mk_tmul_mk, cycConcatVal_mk_tmul_mk, castCyc_mk, lastEmb_mk,
    concat_tmul_lastIncl c h' h h₂]

variable (hsym : KLRSymm P) (hfree : CrossesFreely P c ν')

/-- The image `U` of `moveL` in the cyclotomic quotient. -/
noncomputable def cycMoveL {δ : Multiset J} (h : ν + ({c} + ν') = δ) : CycKLR k P a δ :=
  mk k P a δ (moveL h)

/-- The image `U'` of `moveR` in the cyclotomic quotient. -/
noncomputable def cycMoveR {δ : Multiset J} (h : ν + ({c} + ν') = δ) : CycKLR k P a δ :=
  mk k P a δ (moveR h)

include hsym hfree in
/-- **Moving the added strand past `ν'`, cyclotomic form**: the three relations between
`ι(lastEmb u ⊗ z)`, `lastEmb (ι(u ⊗ z))` and `U = cycMoveL`, `U' = cycMoveR`. -/
theorem cycConcatVal_lastEmb_tmul {δ₁ δ : Multiset J} (h₁ : {c} + ν = δ₁) (h₂ : δ₁ + ν' = δ)
    (h : {c} + (ν + ν') = δ) (h₃ : ν + ({c} + ν') = δ) (hd : ∀ x ∈ ν, x ∉ ν')
    (hq : ∀ x ∈ ν, ∀ y ∈ ν', P x y = 1) (hd₁ : ∀ x ∈ δ₁, x ∉ ν')
    (hq₁ : ∀ x ∈ δ₁, ∀ y ∈ ν', P x y = 1) (u : CycKLR k P a ν) (z : CycKLR k P a ν') :
    castCyc P a h₂ (cycConcatVal a hd₁ hq₁ (lastEmb P a c h₁ u ⊗ₜ z)) =
        cycMoveL a h₃ * lastEmb P a c h (cycConcatVal a hd hq (u ⊗ₜ z)) * cycMoveR a h₃ ∧
      lastEmb P a c h (cycConcatVal a hd hq (u ⊗ₜ z)) * cycMoveR a h₃ =
        cycMoveR a h₃ * castCyc P a h₂ (cycConcatVal a hd₁ hq₁ (lastEmb P a c h₁ u ⊗ₜ z)) ∧
      lastEmb P a c h (cycConcatVal a hd hq (u ⊗ₜ z)) * cycMoveR a h₃ * cycMoveL a h₃ =
        lastEmb P a c h (cycConcatVal a hd hq (u ⊗ₜ z)) := by
  obtain ⟨r, rfl⟩ := mk_surjective u
  obtain ⟨s, rfl⟩ := mk_surjective z
  simp only [lastEmb_mk, cycConcatVal_mk_tmul_mk, castCyc_mk, cycMoveL, cycMoveR, ← map_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [concat_lastIncl_tmul hsym hfree h₁ h₂ h h₃]
  · rw [lastIncl_concat_mul_moveR hsym h₁ h₂ h h₃]
  · rw [lastIncl_concat_mul_moveR_mul_moveL hsym hfree h h₃]

end Categorification.TensorProductCategorification
