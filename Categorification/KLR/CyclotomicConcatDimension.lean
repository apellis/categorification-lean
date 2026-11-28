/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicConcat
import Categorification.KLR.CyclotomicHuShiOrthogonal
import Categorification.Algebra.OrthogonalIdempotentCorners

/-!
# The cyclotomic concatenation for orthogonal colours is an isomorphism

Let the colours split into two classes, given by `p : I → Bool`, with `A C x y = 0` for colours
of different classes, let `ν` have all its colours in the first class and `ν'` in the second, and
let `Q_{xy} = 1` for `x ∈ ν`, `y ∈ ν'`. Over a field, for `Q` satisfying Rouquier's conditions,
the cyclotomic concatenation `R^Λ(ν) ⊗ R^Λ(ν') → 1_{ν,ν'} R^Λ(ν + ν') 1_{ν,ν'}` is onto
(`cycConcatHom_surjective`), and both sides have the same dimension
(`finrank_concatCorner`): the corner is the sum of the sequence corners
`e(𝐢𝐣) R^Λ(ν + ν') e(𝐢'𝐣')`, and by the Hu–Shi formula (Hu–Shi, arXiv:2108.05508v5,
Theorem 1.1) each of them has dimension `dim e(𝐢) R^Λ(ν) e(𝐢') · dim e(𝐣) R^Λ(ν') e(𝐣')`
(`huShiPolynomial_eq_mul_filter`). So the concatenation is bijective (`cycConcatHom_bijective`).

This is the binary step of Webster, arXiv:1309.3796v3, Corollary 5.27, where the colours of the
different copies of `g` in `g^{⊕n}` are orthogonal.
-/

namespace Categorification.KLR

open QuantumGroup QuantumGroup.UDot LieLean.QuantumGroup KLRAlgebra
open scoped TensorProduct

attribute [local instance 1100] cornerAlgebra

namespace CycKLR

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k}

section Generic

/-- The sequence idempotents of a cyclotomic KLR algebra are complete orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_e (a : I → Polynomial k) (ν : Multiset I) :
    CompleteOrthogonalIdempotents (fun s : Seq ν => mk k Q a ν (e s)) where
  idem s := by rw [IsIdempotentElem, ← map_mul, e_mul_self]
  ortho s t h := by simp only [← map_mul, e_mul_e, ite_eq_right h, map_zero]
  complete := by rw [← map_sum, sum_e, map_one]

/-- A sequence corner of a cyclotomic KLR algebra is the corner of its two idempotents. -/
theorem corner_eq_cornerSpace (a : I → Polynomial k) {ν : Multiset I} (s t : Seq ν) :
    corner k Q a s t = cornerSpace k (mk k Q a ν (e s)) (mk k Q a ν (e t)) :=
  rfl

/-- The dimension of a finite-dimensional cyclotomic KLR algebra is the sum of the dimensions of
its sequence corners. -/
theorem finrank_eq_sum_corner (a : I → Polynomial k) (ν : Multiset I)
    [FiniteDimensional k (CycKLR k Q a ν)] :
    Module.finrank k (CycKLR k Q a ν) =
      ∑ p : Seq ν × Seq ν, Module.finrank k (corner k Q a p.1 p.2) := by
  have hc := completeOrthogonalIdempotents_e (Q := Q) a ν
  have h := finrank_eq_sum_of_sum_eq_one (k := k) hc.toOrthogonalIdempotents hc.complete
  simp only [corner_eq_cornerSpace]
  exact h

/-- Cyclotomic KLR algebras with Rouquier's `Q` and `a_i = X^{Λ_i}` are finite-dimensional. -/
theorem finiteDimensional_of_isRouquierQ {C : CartanDatum I} (hP : IsRouquierQ C Q)
    (Λ : I → ℕ) (ν : Multiset I) :
    FiniteDimensional k (CycKLR k Q (fun i => (Polynomial.X : Polynomial k) ^ Λ i) ν) :=
  module_finite
    (fun i j hij => by
      obtain ⟨c, hc, he⟩ := hP.polyInY_leading i j hij
      rw [he]; exact hc.map Polynomial.C)
    (fun _ => Polynomial.monic_X_pow _)

end Generic

variable (a : I → Polynomial k) {ν ν' : Multiset I}

/-- The idempotent `1_{ν,ν'}` of the concatenation corner is the sum of the idempotents of the
concatenated sequences. -/
theorem mk_eSum_concatSet :
    mk k Q a (ν + ν') (eSum Q (concatSet ν ν')) =
      ∑ q : Seq ν × Seq ν', mk k Q a (ν + ν') (e (q.1.append q.2)) := by
  rw [eSum, concatSet, Finset.sum_image fun x _ y _ h => Prod.ext_iff.2 (Seq.append_inj.1 h),
    map_sum]

variable (Q ν ν') in
/-- The inclusion of the concatenation corner into the cyclotomic quotient, as a linear map. -/
noncomputable def concatCornerVal : ConcatCorner Q a ν ν' →ₗ[k] CycKLR k Q a (ν + ν') where
  toFun c := c.val
  map_add' := Corner.val_add
  map_smul' c x := by rw [RingHom.id_apply]; exact Corner.val_smul c x

theorem concatCornerVal_injective : Function.Injective (concatCornerVal Q a ν ν') :=
  Corner.val_injective

theorem range_concatCornerVal :
    LinearMap.range (concatCornerVal Q a ν ν') =
      cornerSpace k (mk k Q a (ν + ν') (eSum Q (concatSet ν ν')))
        (mk k Q a (ν + ν') (eSum Q (concatSet ν ν'))) := by
  have hE := (eSum_idem (Q := Q) (concatSet ν ν')).map (mk k Q a (ν + ν'))
  ext z
  rw [LinearMap.mem_range, mem_cornerSpace]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c.val, ?_⟩
    change _ * (c.val * _) = c.val
    rw [Corner.val_mul_E, Corner.E_mul_val]
  · rintro ⟨b, rfl⟩
    set E := mk k Q a (ν + ν') (eSum Q (concatSet ν ν'))
    have h : E * (E * (b * E)) * E = E * (b * E) := by
      rw [← mul_assoc E E, hE.eq, mul_assoc, mul_assoc, hE.eq]
    exact ⟨Corner.mk (idem := hE) _ h, rfl⟩

/-- The concatenation corner has the dimension of the corner subspace of its idempotent. -/
theorem finrank_concatCorner_eq_cornerSpace :
    Module.finrank k (ConcatCorner Q a ν ν') =
      Module.finrank k (cornerSpace k (mk k Q a (ν + ν') (eSum Q (concatSet ν ν')))
        (mk k Q a (ν + ν') (eSum Q (concatSet ν ν')))) := by
  rw [← range_concatCornerVal, LinearMap.finrank_range_of_inj (concatCornerVal_injective a)]

omit [DecidableEq I] in
private theorem filter_ofFn_of_true (q : I → Bool) {β : Multiset I} (s : Seq β)
    (h : ∀ x ∈ β, q x = true) : (List.ofFn s.1).filter q = List.ofFn s.1 := by
  refine List.filter_eq_self.2 fun x hx => ?_
  obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hx
  exact h _ (s.mem b)

omit [DecidableEq I] in
private theorem filter_ofFn_of_false (q : I → Bool) {β : Multiset I} (s : Seq β)
    (h : ∀ x ∈ β, q x = false) : (List.ofFn s.1).filter q = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hx
  simp [h _ (s.mem b)]

variable {C : CartanDatum I} (Λ : I → ℕ) (p : I → Bool)

/-- **Concatenated sequence corners for orthogonal colours.** The corner
`e(𝐢𝐣) R^Λ(ν + ν') e(𝐢'𝐣')` has dimension `dim e(𝐢) R^Λ(ν) e(𝐢') · dim e(𝐣) R^Λ(ν') e(𝐣')`
(from Hu–Shi, arXiv:2108.05508v5, Theorem 1.1). -/
theorem finrank_corner_append (hP : IsRouquierQ C Q) (hA : ∀ x y, p x ≠ p y → A C x y = 0)
    (hp : ∀ x ∈ ν, p x = true) (hp' : ∀ y ∈ ν', p y = false) (i i' : Seq ν) (j j' : Seq ν') :
    Module.finrank k (corner k Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x)
        (i.append j) (i'.append j')) =
      Module.finrank k (corner k Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) i i') *
        Module.finrank k (corner k Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) j j') := by
  have hq : ∀ y ∈ ν', (fun x => !p x) y = true := fun y hy => by simp [hp' y hy]
  have hq' : ∀ x ∈ ν, (fun x => !p x) x = false := fun x hx => by simp [hp x hx]
  have key := finrank_corner_eq_evalOne Λ hP (i.append j) (i'.append j')
  rw [ofFn_append, ofFn_append, huShiPolynomial_eq_mul_filter Λ p hA, List.filter_append,
    List.filter_append, List.filter_append, List.filter_append, filter_ofFn_of_true p i hp,
    filter_ofFn_of_true p i' hp, filter_ofFn_of_false p j hp', filter_ofFn_of_false p j' hp',
    filter_ofFn_of_false _ i hq', filter_ofFn_of_false _ i' hq', filter_ofFn_of_true _ j hq,
    filter_ofFn_of_true _ j' hq, List.append_nil, List.append_nil, List.nil_append,
    List.nil_append, map_mul, ← finrank_corner_eq_evalOne Λ hP,
    ← finrank_corner_eq_evalOne Λ hP] at key
  exact_mod_cast key

/-- **Dimension of the concatenation corner for orthogonal colours**:
`dim 1_{ν,ν'} R^Λ(ν + ν') 1_{ν,ν'} = dim R^Λ(ν) · dim R^Λ(ν')` (from Hu–Shi,
arXiv:2108.05508v5, Theorem 1.1). -/
theorem finrank_concatCorner (hP : IsRouquierQ C Q) (hA : ∀ x y, p x ≠ p y → A C x y = 0)
    (hp : ∀ x ∈ ν, p x = true) (hp' : ∀ y ∈ ν', p y = false) :
    Module.finrank k (ConcatCorner Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) ν ν') =
      Module.finrank k (CycKLR k Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) ν) *
        Module.finrank k (CycKLR k Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) ν') := by
  have := finiteDimensional_of_isRouquierQ hP Λ ν
  have := finiteDimensional_of_isRouquierQ hP Λ ν'
  have := finiteDimensional_of_isRouquierQ hP Λ (ν + ν')
  set a : I → Polynomial k := fun x => (Polynomial.X : Polynomial k) ^ Λ x
  have hE : OrthogonalIdempotents fun q : Seq ν × Seq ν' =>
      mk k Q a (ν + ν') (e (q.1.append q.2)) :=
    (completeOrthogonalIdempotents_e (Q := Q) a (ν + ν')).toOrthogonalIdempotents.embedding
      ⟨fun q => q.1.append q.2, fun x y h => Prod.ext_iff.2 (Seq.append_inj.1 h)⟩
  rw [finrank_concatCorner_eq_cornerSpace, mk_eSum_concatSet, finrank_corner_sum hE,
    finrank_eq_sum_corner, finrank_eq_sum_corner, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.prodProdProdComm (Seq ν) (Seq ν') (Seq ν) (Seq ν')).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← corner_eq_cornerSpace]
  exact finrank_corner_append Λ p hP hA hp hp' _ _ _ _

omit [DecidableEq I] in
/-- Colours of different classes of `p` are different. -/
theorem disjoint_of_colouring (hp : ∀ x ∈ ν, p x = true) (hp' : ∀ y ∈ ν', p y = false) :
    ∀ x ∈ ν, x ∉ ν' := fun x hx hx' => by
  have h := hp x hx
  rw [hp' x hx'] at h
  exact Bool.false_ne_true h

/-- **The cyclotomic concatenation for orthogonal colours is an isomorphism**:
`R^Λ(ν) ⊗ R^Λ(ν') ≅ 1_{ν,ν'} R^Λ(ν + ν') 1_{ν,ν'}` over a field, for `Q` satisfying Rouquier's
conditions, when the colours of `ν` and `ν'` lie in different classes of `p`, with `A C x y = 0`
across the classes and `Q_{xy} = 1` for `x ∈ ν`, `y ∈ ν'` (the binary step of Webster,
arXiv:1309.3796v3, Corollary 5.27). -/
theorem cycConcatHom_bijective (hP : IsRouquierQ C Q) (hA : ∀ x y, p x ≠ p y → A C x y = 0)
    (hp : ∀ x ∈ ν, p x = true) (hp' : ∀ y ∈ ν', p y = false)
    (hQ : ∀ x ∈ ν, ∀ y ∈ ν', Q x y = 1) :
    Function.Bijective (cycConcatHom (fun x => (Polynomial.X : Polynomial k) ^ Λ x)
      (disjoint_of_colouring p hp hp') hQ) := by
  have := finiteDimensional_of_isRouquierQ hP Λ ν
  have := finiteDimensional_of_isRouquierQ hP Λ ν'
  have := finiteDimensional_of_isRouquierQ hP Λ (ν + ν')
  have : FiniteDimensional k (ConcatCorner Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) ν ν') :=
    Module.Finite.of_injective _ (concatCornerVal_injective _)
  have hsurj := cycConcatHom_surjective (fun x => (Polynomial.X : Polynomial k) ^ Λ x)
    (fun x y h => (hP.symm x y h).symm) (disjoint_of_colouring p hp hp') hQ
  refine ⟨?_, hsurj⟩
  have hdim : Module.finrank k (CycKLR k Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) ν ⊗[k]
      CycKLR k Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) ν') =
      Module.finrank k (ConcatCorner Q (fun x => (Polynomial.X : Polynomial k) ^ Λ x) ν ν') := by
    rw [Module.finrank_tensorProduct, finrank_concatCorner Λ p hP hA hp hp']
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (cycConcatHom (fun x => (Polynomial.X : Polynomial k) ^ Λ x)
      (disjoint_of_colouring p hp hp') hQ).toLinearMap)).2 hsurj

end CycKLR

end Categorification.KLR
