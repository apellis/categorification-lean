/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeyIso
import Categorification.WeightedKLR.RedStrands.PartialStandardizationAction

/-!
# The bottom loading of a cut suffix shuffle

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half. A suffix shuffle
fixes the prefix of the cut. When its inverse loading acts nontrivially on the input,
the two bottom loadings split with the weights of the leading Mackey datum.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA Equiv
open scoped TensorProduct

private theorem splitLoading_of_agree {I : Type*} {A B C : Multiset I}
    (h : A + B = C) (i : Seq A) (t : Seq C)
    (hi : ∀ p : Fin A.card, t.1 (Fin.castLE (by rw [← h]; simp) p) = i.1 p) :
    ∃ j : Seq B, seqCast h (i.append j) = t := by
  obtain ⟨A', B', h', i', j', hc, he⟩ :=
    seq_exists_split t A.card (by rw [← h]; simp)
  have hA : A' = A := seq_weight_eq i' i hc fun p => by
    let x : Fin C.card := Fin.castLE (by rw [← h]; simp) (Fin.cast hc p)
    have ht : x.val < A'.card := by simpa only [x, Fin.val_castLE, Fin.val_cast, hc] using p.2
    have hx := congrArg (fun s : Seq C => s.1 x) he
    rw [seqCast_append_apply_lt h' i' j' x ht] at hx
    exact hx.trans (hi (Fin.cast hc p))
  subst A'
  have hi' : i' = i := by
    apply Subtype.ext
    funext p
    let x : Fin C.card := Fin.castLE (by rw [← h]; simp) p
    have hx := congrArg (fun s : Seq C => s.1 x) he
    rw [seqCast_append_apply_lt h' i' j' x p.2] at hx
    exact hx.trans (hi p)
  subst i'
  have hB : B' = B := add_left_cancel (h'.trans h.symm)
  subst B'
  exact ⟨j', he⟩

private theorem e_mul_castAlg_oneConcat {I k : Type*} [DecidableEq I] [CommRing k]
    {Q : I → I → MvPolynomial (Fin 2) k} {A B C : Multiset I}
    (h : A + B = C) (i : Seq A) (j : Seq B) :
    e (seqCast h (i.append j)) * castAlg Q h (oneConcat Q A B) =
      e (seqCast h (i.append j)) := by
  rw [oneConcat, castAlg_eSum, e_mul_eSum,
    ite_eq_left (Finset.mem_image_of_mem _ (append_mem_concatSet i j))]

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}

local notation "A" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
local notation "D" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
local notation "S" => stendhalQ Q Λ

variable {N : Type*} [AddCommGroup N] [Module (cutFactorAlgebra Q Λ θ β) N]
  {ν ν' : Multiset (I ⊕ Fin (a + r))}

/-- A supported bottom loading of an inverse suffix shuffle has the four weights of
the zero-crossing Mackey datum, with the second part empty. Its idempotent is fixed
by the bottom corner projection. -/
theorem cutInput_suffixShuffle_bottom_support (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (hβ : q.β = 0) (i : Seq ν) (j : Seq ν')
    (w : List ℕ) (hw : ValidWord ν'.card w) (u : Shuffle (Seq.card_add' A D))
    (hu : u.1 = (wordProd (A + D).card (shiftWord ν.card w))⁻¹)
    (x : CutInput Q Λ θ β N)
    (hx : concatIdem (Q := S) (u.1 • seqCast h.symm (i.append j)) • x ≠ 0) :
    ∃ (iα : Seq q.α) (iβ : Seq q.β) (iγ : Seq q.γ) (iδ : Seq q.δ),
      let s := u.1 • seqCast h.symm (i.append j)
      s = (seqCast q.h₃ (iα.append iγ)).append (seqCast q.h₄ (iβ.append iδ)) ∧
      ((quadBot (Q := S) q 1 : TensorKLR S A D) * concatIdem (Q := S) s =
        concatIdem (Q := S) s) ∧
      concatIdem (Q := S) s * quadBot (Q := S) q 1 = concatIdem (Q := S) s := by
  let s := seqCast h.symm (i.append j)
  obtain ⟨l, t, hlt, _, _, _, _⟩ :=
    cutShuffle_supported_input Q Λ θ β N s u (fun hall => hx (hall x))
  have hαν : q.α = ν := by simpa only [hβ, add_zero] using q.h₁
  let iα : Seq q.α := seqCast hαν.symm i
  have hm : ν.card + ν'.card = (A + D).card := (Multiset.card_add _ _).symm.trans
    (congrArg Multiset.card h.symm)
  have hfix (p : Fin (A + D).card) (hp : p.val < ν.card) : u.1.symm p = p := by
    change (u.1⁻¹) p = p
    rw [hu, inv_inv, wordProd_shiftWord hm hw]
    obtain ⟨b | b, rfl⟩ := (blockEquiv hm).surjective p
    · rw [blockPerm_inl, Perm.one_apply]
    · rw [blockEquiv_inr_val] at hp
      omega
  have hαle : q.α.card ≤ Multiset.card A := by
    calc q.α.card ≤ q.α.card + q.γ.card := Nat.le_add_right _ _
      _ = Multiset.card A := (Multiset.card_add _ _).symm.trans (congrArg Multiset.card q.h₃)
  obtain ⟨iγ, hγ⟩ := splitLoading_of_agree q.h₃ iα l (fun p => by
    let y : Fin (A + D).card := Seq.posL D (Fin.castLE hαle p)
    have hy : y.val = p.val := rfl
    have hyn : y.val < ν.card := by
      rw [hy]
      exact lt_of_lt_of_eq p.2 (congrArg Multiset.card hαν)
    have hl := congrArg (fun z : Seq (A + D) => z.1 y) hlt
    rw [Seq.smul_apply, hfix y hyn, Seq.append_posL] at hl
    refine hl.symm.trans ((seqCast_append_apply_lt h.symm i j y hyn).trans ?_)
    rw [show iα = seqCast hαν.symm i from rfl, seqCast_apply]
    exact congrArg i.1 (Fin.ext hy))
  let iβ : Seq q.β := seqCast hβ.symm
    (⟨Fin.elim0, rfl⟩ : Seq (0 : Multiset (I ⊕ Fin (a + r))))
  obtain ⟨iδ, hδ⟩ := splitLoading_of_agree q.h₄ iβ t (fun p => by
    have hn : q.β.card = 0 := by rw [hβ, Multiset.card_zero]
    exact Fin.elim0 (Fin.cast hn p))
  refine ⟨iα, iβ, iγ, iδ, ?_, ?_, ?_⟩
  · exact hlt.trans (congrArg₂ Seq.append hγ.symm hδ.symm)
  · rw [hlt, ← hγ, ← hδ, concatIdem_append]
    exact quadBot_one_mul_e q iα iβ iγ iδ
  · rw [hlt, ← hγ, ← hδ, concatIdem_append, quadBot_one,
      Algebra.TensorProduct.tmul_mul_tmul, e_mul_castAlg_oneConcat, e_mul_castAlg_oneConcat]

/-- The loaded suffix word is right supported on the bottom corner projection
of the leading Mackey datum. -/
theorem cutInput_suffixShuffle_mul_botIdem (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (hβ : q.β = 0) (i : Seq ν) (j : Seq ν')
    (w : List ℕ) (hw : ValidWord ν'.card w) (u : Shuffle (Seq.card_add' A D))
    (hu : u.1 = (wordProd (A + D).card (shiftWord ν.card w))⁻¹)
    (x : CutInput Q Λ θ β N)
    (hx : concatIdem (Q := S) (u.1 • seqCast h.symm (i.append j)) • x ≠ 0) :
    let z : KLRAlgebra k S (A + D) := e (seqCast h.symm (i.append j)) * ψw (shiftWord ν.card w)
    z * concat S A D (quadBot q 1) = z := by
  obtain ⟨iα, iβ, iγ, iδ, hs, _, hright⟩ :=
    cutInput_suffixShuffle_bottom_support h q hβ i j w hw u hu x hx
  have he : concat S A D (concatIdem (u.1 • seqCast h.symm (i.append j))) =
      e (u.1 • seqCast h.symm (i.append j)) := by
    rw [hs, concatIdem_append, concat_e_tmul_e]
  have hgate : e (u.1 • seqCast h.symm (i.append j)) * concat S A D (quadBot q 1) =
      (e (u.1 • seqCast h.symm (i.append j)) : KLRAlgebra k S (A + D)) := by
    rw [← he, ← concat_mul, hright]
  intro z
  dsimp only [z]
  rw [e_mul_ψw, ← hu, mul_assoc, hgate]

end Categorification.Stendhal

namespace Categorification.KLR.KLRAlgebra

open TypeA
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' : Multiset I}

/-- A suffix word at a loaded top cut is the affine right factor of the
parabolic concatenation. -/
theorem e_mul_ψw_shiftWord_eq_concat (i : Seq ν) (j : Seq ν') (w : List ℕ)
    (hw : ValidWord ν'.card w) :
    (e (i.append j) * ψw (shiftWord ν.card w) : KLRAlgebra k Q (ν + ν')) =
      concat Q ν ν' (e i ⊗ₜ (e j * ψw w)) := by
  have hc : concat Q ν ν' ((1 : KLRAlgebra k Q ν) ⊗ₜ ψw w) =
      ψw (shiftWord ν.card w) * oneConcat Q ν ν' := by
    simpa only [ψw_nil, List.nil_append] using
      (concat_ψw_tmul_ψw (Q := Q) (validWord_nil ν.card) hw)
  have hcomm : (oneConcat Q ν ν' * ψw (shiftWord ν.card w) : KLRAlgebra k Q (ν + ν')) =
      ψw (shiftWord ν.card w) * oneConcat Q ν ν' := by
    simpa only [List.nil_append] using
      (oneConcat_mul_ψw (Q := Q) (validWord_nil ν.card) hw)
  rw [← mul_one (e i), ← Algebra.TensorProduct.tmul_mul_tmul,
    concat_mul, hc, ← hcomm, ← mul_assoc, concat_mul_oneConcat, concat_e_tmul_e]

end Categorification.KLR.KLRAlgebra
