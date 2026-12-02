/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.RedPermutationGrading

/-!
# The degree of the pitchfork comparison diagram

Webster, arXiv:1309.3796v3, §8.3, Lemma 8.7 and Figure 12, pp. 85–86.
After composing by the first braid, the middle red strand passes the two red
legs and every black strand of the cup block. The normalized crossing degrees
cancel because the black roots sum to the two cup labels.
-/

noncomputable section

namespace Categorification.Stendhal.BraidedStendhalAlgebra

open KLR QuantumGroup TypeA Equiv

variable {I : Type} {k : Type*} [Fintype I] [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 3 → I →₀ ℕ} {ν : Multiset I}
  (C : CartanDatum I) (hQ : IsRouquierQ C Q)
  {H : Type*} [AddCommGroup H] [Module ℂ H]
  (P : Matrix.Realization (UDot.A C) ℂ H)
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)) (η : Fin 3 → Module.Dual ℂ H)

local notation "m" => Multiset.card (stendhalWeight 3 ν)

/-- The comparison diagram of Webster, arXiv:1309.3796v3, Lemma 8.7, has
internal degree zero. Red label `0` is the moving strand `μ`, and `1` and
`2` are the two cup labels `λ` and `λ*`. The inversion sum counts the
crossings of the reduced passage, which moves the first strand past the
entire cup block, retaining the order of the strands in that block. -/
theorem pitchfork_crossingDegree_eq_zero
    (hB : ∀ i x, B (P.root i) x = (UDot.di C i : ℂ) * x (P.coroot i))
    (hΛ : ∀ j i, η j (P.coroot i) = (Λ j i : ℂ)) (hSym : B.IsSymm)
    (hν : (ν.map P.root).sum = η 1 + η 2)
    {s t : Seq (stendhalWeight 3 ν)} {g : Perm (Fin m)} {h0 : 0 < m}
    (ht : t.lbl ⟨0, h0⟩ = .inr 0) (hb : EdgeBraid h0 0 g s t) :
    (∑ p ∈ invSet m g, crossingDegree (Λ := Λ) C hQ B η (t.lbl p.1) (t.lbl p.2)) = 0 := by
  let degree := crossingDegree (Λ := Λ) C hQ B η (.inr 0)
  rw [hb.invSet_eq_erase ht, Finset.sum_map]
  change (∑ b ∈ Finset.univ.erase ⟨0, h0⟩,
    crossingDegree (Λ := Λ) C hQ B η (t.lbl ⟨0, h0⟩) (t.lbl b)) = 0
  rw [ht]
  change (∑ b ∈ Finset.univ.erase ⟨0, h0⟩, degree (t.lbl b)) = 0
  have hblack : (ν.map (fun i => degree (.inl i))).sum = B (η 0) (ν.map P.root).sum := by
    rw [map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
    change (((UDot.di C i * (Λ 0 i : ℤ)) : ℤ) : ℂ) = B (η 0) (P.root i)
    rw [hSym.eq (η 0) (P.root i), hB, hΛ, Int.cast_mul, Int.cast_natCast]
  have htotal : (∑ b, degree (t.lbl b)) = degree (.inr 0) := by
    change (Finset.univ.val.map (degree ∘ t.lbl)).sum = _
    rw [← Multiset.map_map, t.2, stendhalWeight, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_map]
    change (ν.map (fun i => degree (.inl i))).sum + (∑ j : Fin 3, degree (.inr j)) = _
    rw [hblack, hν, map_add, Fin.sum_univ_three]
    simp only [degree, crossingDegree]
    abel
  have herase := Finset.sum_erase_add Finset.univ (fun b => degree (t.lbl b))
    (Finset.mem_univ (⟨0, h0⟩ : Fin m))
  rw [ht, htotal] at herase
  exact add_right_cancel (herase.trans (zero_add _).symm)

/-- Webster, arXiv:1309.3796v3, Lemma 8.7: the undotted comparison
diagram belongs to the degree-zero piece of the normalized braid coefficient
between its endpoint red orders. -/
theorem pitchfork_mem_weight [DecidableEq I]
    (hB : ∀ i x, B (P.root i) x = (UDot.di C i : ℂ) * x (P.coroot i))
    (hΛ : ∀ j i, η j (P.coroot i) = (Λ j i : ℂ)) (hSym : B.IsSymm)
    (hν : (ν.map P.root).sum = η 1 + η 2)
    {s t : Seq (stendhalWeight 3 ν)} {γ : List ℕ} {h0 : 0 < m}
    (hγ : IsReduced m γ) (ht : t.lbl ⟨0, h0⟩ = .inr 0)
    (hb : EdgeBraid h0 0 (wordProd m γ) s t) :
    ∃ x : braidingBimodule k Q Λ ν (redWord s) (redWord t),
      x.val = violMk k Q Λ ν (ofKLR k Q Λ ν (KLRAlgebra.ψw γ * KLRAlgebra.e t)) ∧
      x ∈ redPermutationWeight (Λ := Λ) (ν := ν) C hQ B η (redWord t) (redWord s) 0 := by
  have hd := pitchfork_crossingDegree_eq_zero C hQ P B η hB hΛ hSym hν ht hb
  have hx := redPermutation_mem_weight (Λ := Λ) C hQ B η (t := t) hγ (lower := redWord t)
    (upper := redWord s) rfl (congrArg redWord hb.smul_eq) (N := 0) (p := 1)
    (MvPolynomial.isWeightedHomogeneous_one k _)
  simpa only [map_one, mul_one, hd, Int.cast_zero, add_zero] using hx

end Categorification.Stendhal.BraidedStendhalAlgebra
