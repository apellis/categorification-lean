/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicOrthogonalStrand
import Categorification.KLR.ConcatDisjoint

/-!
# Concatenation of cyclotomic KLR algebras with orthogonal colours

The concatenation `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` (Khovanov–Lauda I, arXiv:0803.4121v2,
§2.6) does not descend to cyclotomic quotients in general. It does when no colour of `ν` occurs
in `ν'` and `Q_{ij} = 1` for `i ∈ ν`, `j ∈ ν'`: the cyclotomic relation of the first strand of the
second block then follows from that of `R(ν + ν')` by crossing it to the front
(`KLRAlgebra.pol_aeval_mul_e_mem_cycIdeal`). The result is a unital algebra map
`R^Λ(ν) ⊗ R^Λ(ν') → 1_{ν,ν'} R^Λ(ν + ν') 1_{ν,ν'}` (`CycKLR.cycConcatHom`), whose image is the whole
corner (`CycKLR.cycConcatHom_surjective`, from the disjoint-colour case of Khovanov–Lauda I,
Proposition 2.16).

This is the cyclotomic concatenation of Webster, arXiv:1309.3796v3, Corollary 5.27, where the
colours of different copies of `g` in `g^{⊕n}` have `Q = 1`.
-/

namespace Categorification.KLR

open MvPolynomial TypeA Equiv KLRAlgebra
open scoped TensorProduct

section CornerMap

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- An algebra map `f : A → B` restricts to the corners `E A E → f(E) B f(E)`. -/
noncomputable def cornerMap (f : A →ₐ[k] B) {E : A} (hE : IsIdempotentElem E) :
    hE.Corner →ₐ[k] (hE.map f).Corner where
  toFun c := Corner.mk (f c.val) (by
    rw [← map_mul, ← map_mul, Corner.E_mul_val, Corner.val_mul_E])
  map_one' := Corner.ext rfl
  map_mul' c d := Corner.ext (by simp)
  map_zero' := Corner.ext (by simp)
  map_add' c d := Corner.ext (by simp)
  commutes' c := Corner.ext (by simp [AlgHom.commutes])

@[simp] theorem cornerMap_val (f : A →ₐ[k] B) {E : A} (hE : IsIdempotentElem E)
    (c : hE.Corner) : (cornerMap f hE c).val = f c.val := rfl

end CornerMap

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (a : I → Polynomial k) {ν ν' : Multiset I}

namespace CycKLR

variable (Q ν ν') in
/-- The corner ring `1_{ν,ν'} R^Λ(ν + ν') 1_{ν,ν'}` of the cyclotomic quotient. -/
abbrev ConcatCorner : Type _ :=
  ((eSum_idem (Q := Q) (concatSet ν ν')).map (mk k Q a (ν + ν'))).Corner

variable (Q ν ν') in
/-- Concatenation of KLR algebras followed by the cyclotomic quotient, into the corner ring. -/
noncomputable def preConcatHom :
    KLRAlgebra k Q ν ⊗[k] KLRAlgebra k Q ν' →ₐ[k] ConcatCorner Q a ν ν' :=
  (cornerMap (mk k Q a (ν + ν')) _).comp (KLRAlgebra.concatHom Q ν ν')

theorem preConcatHom_val (t : KLRAlgebra k Q ν ⊗[k] KLRAlgebra k Q ν') :
    (preConcatHom Q a ν ν' t).val = mk k Q a (ν + ν') (concat Q ν ν' t) := rfl

omit [DecidableEq I] in
private theorem append_lt (i : Seq ν) (j : Seq ν') (q : ℕ) (hq : q < Multiset.card ν) :
    (i.append j).1 ⟨q, by rw [← Seq.card_add']; omega⟩ = i.1 ⟨q, hq⟩ := by
  rw [show (⟨q, _⟩ : Fin (Multiset.card (ν + ν'))) = Seq.posL ν' ⟨q, hq⟩ from Fin.ext rfl,
    Seq.append_posL]

theorem concat_cycElt_tmul_mem (i : Seq ν) :
    concat Q ν ν' (cycElt Q a i ⊗ₜ 1) ∈ cycIdeal Q a (ν + ν') := by
  by_cases h0 : 0 < Multiset.card ν
  · rw [cycElt_of_pos Q a i h0, ← pol_aeval_X, ← sum_e, TensorProduct.tmul_sum, map_sum]
    refine sum_mem fun j _ => ?_
    have hc : (pol (Polynomial.aeval (MvPolynomial.X ⟨0, h0⟩) (a (i.1 ⟨0, h0⟩))) * e i) ⊗ₜ e j =
        ((pol (Polynomial.aeval (MvPolynomial.X ⟨0, h0⟩) (a (i.1 ⟨0, h0⟩))) * ψw [] * e i) ⊗ₜ
          (pol 1 * ψw [] * e j) : KLRAlgebra k Q ν ⊗[k] KLRAlgebra k Q ν') := by
      simp
    rw [hc, concat_pol_ψw_e _ _ (fun _ h => by simp at h) (fun _ h => by simp at h)]
    simp only [map_one, mul_one, List.nil_append, shiftWord, List.map_nil, ψw_nil,
      rename_aeval_X]
    have h0' : 0 < Multiset.card (ν + ν') := by rw [← Seq.card_add']; omega
    have hp : (Seq.posL ν' ⟨0, h0⟩ : Fin (Multiset.card (ν + ν'))) = ⟨0, h0'⟩ := Fin.ext rfl
    have hl := append_lt i j 0 h0
    rw [hp, ← hl]
    exact pol_aeval_mul_e_mem_cycIdeal a 0 h0' _ (fun q hq => absurd hq (by omega))
      (fun q hq => absurd hq (by omega))
  · simp [cycElt, h0]

theorem concat_tmul_cycElt_mem (hdisj : ∀ x ∈ ν, x ∉ ν') (hQ : ∀ x ∈ ν, ∀ y ∈ ν', Q x y = 1)
    (j : Seq ν') : concat Q ν ν' (1 ⊗ₜ cycElt Q a j) ∈ cycIdeal Q a (ν + ν') := by
  by_cases h0 : 0 < Multiset.card ν'
  · rw [cycElt_of_pos Q a j h0, ← pol_aeval_X, ← sum_e, TensorProduct.sum_tmul, map_sum]
    refine sum_mem fun i _ => ?_
    have hc : e i ⊗ₜ (pol (Polynomial.aeval (MvPolynomial.X ⟨0, h0⟩) (a (j.1 ⟨0, h0⟩))) * e j) =
        ((pol 1 * ψw [] * e i) ⊗ₜ
          (pol (Polynomial.aeval (MvPolynomial.X ⟨0, h0⟩) (a (j.1 ⟨0, h0⟩))) * ψw [] * e j) :
          KLRAlgebra k Q ν ⊗[k] KLRAlgebra k Q ν') := by
      simp
    rw [hc, concat_pol_ψw_e _ _ (fun _ h => by simp at h) (fun _ h => by simp at h)]
    simp only [map_one, one_mul, mul_one, List.nil_append, shiftWord, List.map_nil, ψw_nil,
      rename_aeval_X]
    have hp' : Multiset.card ν < Multiset.card (ν + ν') := by rw [← Seq.card_add']; omega
    have hp : (Seq.posR ν ⟨0, h0⟩ : Fin (Multiset.card (ν + ν'))) =
        ⟨Multiset.card ν, hp'⟩ := Fin.ext (by simp)
    have hr : (i.append j).1 ⟨Multiset.card ν, hp'⟩ = j.1 ⟨0, h0⟩ := by
      rw [← hp, Seq.append_posR]
    rw [hp, ← hr]
    refine pol_aeval_mul_e_mem_cycIdeal a _ hp' _ (fun q hq => ?_) (fun q hq => ?_)
    · rw [append_lt i j q hq, hr]
      intro he
      exact hdisj _ (i.mem _) (he ▸ j.mem _)
    · rw [append_lt i j q hq, hr]
      exact hQ _ (i.mem _) _ (j.mem _)
  · simp [cycElt, h0]

variable (Q ν ν') in
/-- The first factor of the cyclotomic concatenation. -/
noncomputable def concatLeft : CycKLR k Q a ν →ₐ[k] ConcatCorner Q a ν ν' :=
  lift ((preConcatHom Q a ν ν').comp Algebra.TensorProduct.includeLeft) fun i =>
    Corner.ext (by
      rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, preConcatHom_val]
      change _ = (0 : CycKLR k Q a (ν + ν'))
      rw [mk_eq_zero_iff]
      exact concat_cycElt_tmul_mem a i)

/-- The second factor of the cyclotomic concatenation. -/
noncomputable def concatRight (hdisj : ∀ x ∈ ν, x ∉ ν') (hQ : ∀ x ∈ ν, ∀ y ∈ ν', Q x y = 1) :
    CycKLR k Q a ν' →ₐ[k] ConcatCorner Q a ν ν' :=
  lift ((preConcatHom Q a ν ν').comp Algebra.TensorProduct.includeRight) fun j =>
    Corner.ext (by
      rw [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply, preConcatHom_val]
      change _ = (0 : CycKLR k Q a (ν + ν'))
      rw [mk_eq_zero_iff]
      exact concat_tmul_cycElt_mem a hdisj hQ j)

/-- **The cyclotomic concatenation** `R^Λ(ν) ⊗ R^Λ(ν') → 1_{ν,ν'} R^Λ(ν + ν') 1_{ν,ν'}` for
orthogonal colours: no colour of `ν` occurs in `ν'`, and `Q_{ij} = 1` for `i ∈ ν`, `j ∈ ν'`. -/
noncomputable def cycConcatHom (hdisj : ∀ x ∈ ν, x ∉ ν') (hQ : ∀ x ∈ ν, ∀ y ∈ ν', Q x y = 1) :
    CycKLR k Q a ν ⊗[k] CycKLR k Q a ν' →ₐ[k] ConcatCorner Q a ν ν' :=
  Algebra.TensorProduct.lift (concatLeft Q a ν ν') (concatRight a hdisj hQ) fun x y => by
    obtain ⟨u, rfl⟩ := mk_surjective x
    obtain ⟨v, rfl⟩ := mk_surjective y
    simp only [concatLeft, concatRight, lift_mk, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]

theorem cycConcatHom_tmul_mk (hdisj : ∀ x ∈ ν, x ∉ ν') (hQ : ∀ x ∈ ν, ∀ y ∈ ν', Q x y = 1)
    (u : KLRAlgebra k Q ν) (v : KLRAlgebra k Q ν') :
    (cycConcatHom a hdisj hQ (mk k Q a ν u ⊗ₜ mk k Q a ν' v)).val =
      mk k Q a (ν + ν') (concat Q ν ν' (u ⊗ₜ v)) := by
  rw [cycConcatHom, Algebra.TensorProduct.lift_tmul, Corner.val_mul]
  simp only [concatLeft, concatRight, lift_mk, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    preConcatHom_val]
  rw [← map_mul, ← concat_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **The cyclotomic concatenation is onto the corner** (from the disjoint-colour case of
Khovanov–Lauda I, arXiv:0803.4121v2, Proposition 2.16), for symmetric `Q`. -/
theorem cycConcatHom_surjective (hsym : KLRSymm Q) (hdisj : ∀ x ∈ ν, x ∉ ν')
    (hQ : ∀ x ∈ ν, ∀ y ∈ ν', Q x y = 1) : Function.Surjective (cycConcatHom a hdisj hQ) := by
  intro c
  obtain ⟨r, hr⟩ := mk_surjective c.val
  have hc : c.val = mk k Q a (ν + ν') (oneConcat Q ν ν' * r * oneConcat Q ν ν') := by
    rw [map_mul, map_mul, hr, mul_assoc]
    exact (congrArg _ (Corner.val_mul_E c)).trans (Corner.E_mul_val c) |>.symm
  obtain ⟨t, ht⟩ := oneConcat_mul_mul_oneConcat_mem_range hsym hdisj r
  let φ : KLRAlgebra k Q ν ⊗[k] KLRAlgebra k Q ν' →ₐ[k]
      CycKLR k Q a ν ⊗[k] CycKLR k Q a ν' :=
    Algebra.TensorProduct.map (mk k Q a ν) (mk k Q a ν')
  have key : ∀ t, (cycConcatHom a hdisj hQ (φ t)).val = mk k Q a (ν + ν') (concat Q ν ν' t) := by
    intro t
    induction t with
    | tmul u v => rw [Algebra.TensorProduct.map_tmul, cycConcatHom_tmul_mk]
    | add s t hs ht' => rw [map_add, map_add, Corner.val_add, hs, ht', map_add, map_add]
  exact ⟨φ t, Corner.ext (by rw [key, ht, ← hc])⟩

end CycKLR

end Categorification.KLR
