/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.MackeyIso
import Categorification.KLR.MackeyBotCorner
import Categorification.KLR.SeqSplit
import Categorification.WeightedKLR.RedStrands.BlocksStandardBasis
import Categorification.WeightedKLR.RedStrands.CutStandardMackeyLayer
import Categorification.WeightedKLR.RedStrands.PartialStandardizationAction
import Categorification.WeightedKLR.RedStrands.StandardModule
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMackeyPass
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutTopOneCorner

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

private theorem cutSuffix_firstRed (t : Seq D) (ht : IsRedOrdered t) (hv : ¬ IsViolated t)
    (hr : 0 < r) (hD : 0 < (Multiset.card D)) : t.lbl ⟨0, hD⟩ = .inr (Fin.natAdd a ⟨0, hr⟩) := by
  let red := Fin.natAdd a ⟨0, hr⟩
  have hmem : Sum.inr red ∈ D :=
    Multiset.mem_map_of_mem _ (show Sum.inr (⟨0, hr⟩ : Fin r) ∈ stendhalWeight r β by
      simp [stendhalWeight])
  obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp (t.2.symm ▸ hmem)
  rcases hzero : t.lbl ⟨0, hD⟩ with b | red'
  · exact (hv ⟨hD, by simp [hzero]⟩).elim
  · by_cases h : p = ⟨0, hD⟩
    · subst p
      exact hzero.symm.trans hp
    · have hlt : (⟨0, hD⟩ : Fin (Multiset.card D)) < p :=
        Fin.lt_def.2 (Nat.pos_of_ne_zero (fun he => h (Fin.ext he)))
      have hred := Fin.lt_def.1 (ht _ p red' red hlt hzero hp)
      have hsuf := cutSuffix_red (a := a) (r := r) β t ⟨0, hD⟩ hzero
      change red'.val < a + 0 at hred
      omega

/-- In a supported inverse shuffle, the first strand in the right block maps
back to the position of its first red in the top loading. -/
theorem cutShuffle_firstTailRed_preimage (s : Seq (A + D))
    (u : Shuffle (Seq.card_add' A D))
    (x : CutInput Q Λ θ β N) (hx : concatIdem (Q := S) (u.1 • s) • x ≠ 0)
    (hr : 0 < r) (hD : 0 < Multiset.card D) (p : ℕ) (hp : p < (A + D).card)
    (hfirst : s.lbl ⟨p, hp⟩ = .inr (Fin.natAdd a ⟨0, hr⟩)) :
    u.1.symm (Seq.posR A ⟨0, hD⟩) = ⟨p, hp⟩ := by
  obtain ⟨l, t, hload, _, ht, _, hv⟩ :=
    cutShuffle_supported_input Q Λ θ β N s u (fun hall => hx (hall x))
  let b : Fin (A + D).card := Seq.posR A ⟨0, hD⟩
  have hb : (u.1 • s).lbl b = .inr (Fin.natAdd a ⟨0, hr⟩) := by
    rw [hload]
    change (l.append t).1 (Seq.posR A ⟨0, hD⟩) = _
    rw [Seq.append_posR]
    exact cutSuffix_firstRed t ht hv hr hD
  change s.lbl (u.1.symm b) = _ at hb
  have hweights : A + D = stendhalWeight (a + r) (θ + β) := cutInputWeights_add θ β
  show u.1.symm b = ⟨p, hp⟩
  apply Fin.ext
  have h1 : (seqCast hweights s).lbl (Fin.cast (congrArg Multiset.card hweights) (u.1.symm b)) =
      .inr (Fin.natAdd a ⟨0, hr⟩) := by
    change (seqCast hweights s).1 _ = _
    rw [seqCast_apply]
    exact (congrArg s.1 (Fin.ext rfl)).trans hb
  have h2 : (seqCast hweights s).lbl (Fin.cast (congrArg Multiset.card hweights) ⟨p, hp⟩) =
      .inr (Fin.natAdd a ⟨0, hr⟩) := by
    change (seqCast hweights s).1 _ = _
    rw [seqCast_apply]
    exact (congrArg s.1 (Fin.ext rfl)).trans hfirst
  exact congrArg (fun z : Fin (Multiset.card (stendhalWeight (a + r) (θ + β))) => z.val)
    (lbl_eq_inr_unique h1 h2)

/-- For a supported inverse suffix shuffle, the first tail red starts at the
end of the outgoing block and exits at position zero of the suffix. This supplies
the first-red factorization condition in Webster v3, Lemma 7.19. -/
theorem cutSuffixShuffle_firstRed_exit (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (hβ : q.β = 0) (s : Seq (A + D))
    (w : List ℕ) (hw : ValidWord ν'.card w) (u : Shuffle (Seq.card_add' A D))
    (hu : u.1 = (wordProd (A + D).card (shiftWord ν.card w))⁻¹)
    (x : CutInput Q Λ θ β N) (hx : concatIdem (Q := S) (u.1 • s) • x ≠ 0)
    (hr : 0 < r) (hp : ν.card < (A + D).card)
    (hfirst : s.lbl ⟨ν.card, hp⟩ = .inr (Fin.natAdd a ⟨0, hr⟩))
    (hd : q.γ.card < ν'.card) :
    (wordProd ν'.card w ⟨q.γ.card, hd⟩).val = 0 := by
  have hD : 0 < (Multiset.card D) := by
    simp only [Multiset.card_map, stendhalWeight, Multiset.card_add, Finset.card_val,
      Finset.card_univ, Fintype.card_fin]
    omega
  let b : Fin (A + D).card := Seq.posR A ⟨0, hD⟩
  have he : u.1.symm b = ⟨ν.card, hp⟩ :=
    cutShuffle_firstTailRed_preimage s u x hx hr hD ν.card hp hfirst
  have hα : q.α = ν := by simpa only [hβ, add_zero] using q.h₁
  have hcard : (Multiset.card A) = ν.card + q.γ.card := by
    calc
      Multiset.card A = (q.α + q.γ).card := congrArg Multiset.card q.h₃.symm
      _ = ν.card + q.γ.card := by rw [Multiset.card_add, hα]
  have hN : ν.card + ν'.card = (A + D).card :=
    (Multiset.card_add _ _).symm.trans (congrArg Multiset.card h.symm)
  have hmove : (u.1.symm b).val = ν.card + (wordProd ν'.card w ⟨q.γ.card, hd⟩).val := by
    change ((u.1⁻¹) b).val = _
    have hbpos : b = blockEquiv hN (Sum.inr ⟨q.γ.card, hd⟩) := by
      apply Fin.ext
      rw [blockEquiv_inr_val, show b.val = (Multiset.card A) + 0 from rfl, hcard, Nat.add_zero]
    rw [hu, inv_inv, wordProd_shiftWord hN hw, hbpos, blockPerm_inr, blockEquiv_inr_val]
  rw [he] at hmove
  exact Nat.add_left_cancel (hmove.symm.trans (Nat.add_zero _).symm)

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

variable {A D : Multiset I}

/-- The loaded suffix word in the top factor of its Mackey datum. -/
def mackeySuffixTop (q : MackeyQuad ν ν' A D) (i : Seq ν) (j : Seq ν') (w : List ℕ) :
    MackeyTop Q q :=
  ⟨((e i : KLRAlgebra k Q ν) ⊗ₜ (e j * ψw w : KLRAlgebra k Q ν')) * quadTop q 1, by
    rw [Graded.mem_leftIdeal, mul_assoc, quadTop_mul_one]⟩

/-- At a full-prefix zero cut both factors of the bottom idempotent are units. -/
theorem quadBot_one_eq_one_of_zero (q : MackeyQuad ν ν' A D) (hβ : q.β = 0) (hγ : q.γ = 0) :
    (quadBot q 1 : TensorKLR Q A D) = 1 := by
  have hcast {μ μ' : Multiset I} (h : μ = μ') (v : KLRAlgebra k Q μ) :
      castAlg Q h v = castKLR Q h v := by
    subst μ'
    rw [castAlg_self, castKLR_rfl]
  have hcomp {μ μ' μ'' : Multiset I} (h₁ : μ = μ') (h₂ : μ' = μ'')
      (v : KLRAlgebra k Q μ) :
      castAlg Q (h₁.trans h₂) v = castAlg Q h₂ (castAlg Q h₁ v) := by
    cases h₁
    cases h₂
    rfl
  have right {l r t : Multiset I} (h : l + r = t) (hr : r = 0) :
      castAlg Q h (oneConcat Q l r) = (1 : KLRAlgebra k Q t) := by
    subst r
    let h' : l = t := (add_zero l).symm.trans h
    calc
      castAlg Q h (oneConcat Q l 0) =
          castAlg Q h' (castAlg Q (add_zero l) (oneConcat Q l 0)) :=
        hcomp (add_zero l) h' _
      _ = 1 := by
        rw [hcast (add_zero l), castKLR_oneConcat_zero_right, map_one]
  have left {l r t : Multiset I} (h : l + r = t) (hl : l = 0) :
      castAlg Q h (oneConcat Q l r) = (1 : KLRAlgebra k Q t) := by
    subst l
    let h' : r = t := (zero_add r).symm.trans h
    calc
      castAlg Q h (oneConcat Q 0 r) =
          castAlg Q h' (castAlg Q (zero_add r) (oneConcat Q 0 r)) :=
        hcomp (zero_add r) h' _
      _ = 1 := by
        rw [hcast (zero_add r), castKLR_oneConcat_zero_left, map_one]
  rw [quadBot_one, right q.h₃ hγ, left q.h₄ hβ]
  rfl

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (TensorKLR Q A D) M]

/-- The pure Mackey tensor of a loaded suffix word and a chosen input coefficient. -/
def mackeySuffixTensor (q : MackeyQuad ν ν' A D) (i : Seq ν) (j : Seq ν') (w : List ℕ)
    (x : M) : MackeyLeftInd Q M q :=
  BalancedTensor.tmul (mackeySuffixTop (Q := Q) q i j w)
    (BalancedTensor.tmul (mackeyBotOne Q q) x)

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower in
/-- The loaded Mackey suffix tensor is the two top loading idempotents applied
to the identity-shuffle coordinate of the suffix word. -/
theorem mackeySuffixTensor_eq_loaded_topOne [IsScalarTower k (TensorKLR Q A D) M]
    (q : MackeyQuad ν ν' A D) (hsym : KLRSymm Q) (i : Seq ν) (j : Seq ν') (w : List ℕ)
    (x : botCorner Q q M) :
    mackeySuffixTensor (Q := Q) q i j w x.1 =
      (((e i : KLRAlgebra k Q ν) ⊗ₜ (e j : KLRAlgebra k Q ν')) : TensorKLR Q ν ν') •
        (topOneCornerEquiv q M hsym (BalancedTensor.tmul (topSecondProj (q := q) (ψw w)) x) :
          MackeyLeftInd Q M q) := by
  rw [topOneCornerEquiv_topSecondProj, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, BalancedTensor.smul_tmul']
  rfl

private theorem mackeySuffixTensor_zero (q : MackeyQuad ν ν' A D)
    (i : Seq ν) (j : Seq ν') (w : List ℕ) :
    mackeySuffixTensor (Q := Q) q i j w (0 : M) = 0 := by
  simp only [mackeySuffixTensor, BalancedTensor.tmul_zero]

private theorem mackeySuffixTensor_layer [IsScalarTower k (TensorKLR Q A D) M]
    (h : A + D = ν + ν') (q : MackeyQuad ν ν' A D) {c : ℕ} (hc : q.β.card = c)
    (i : Seq ν) (j : Seq ν') (w : List ℕ) (x : M) :
    let t := mackeySuffixTop (Q := Q) q i j w
    let b := mackeyBotOne Q q
    let p := concat Q ν ν' t * ψw (canWord (ν + ν').card (quadPerm h q)) * botConcat Q h b
    indMackeyLeftMap h M q hc (mackeySuffixTensor (Q := Q) q i j w x) =
      indSubquotBil h M c (subquotOf h p (concat_mul_ψD_mul_mem (Q := Q) h q hc t b)) x := by
  intro t b p
  exact (indMackeyLeftMap_tmul h M q hc t b x).trans
    (congrArg (fun y => indSubquotBil h M c y x) (mackeyMap_tmul h q hc t b))


/-- The Mackey representative of a loaded suffix word has the suffix word
before the rectangular passage, followed by its bottom projection. -/
private theorem mackeySuffixTop_blockPass_read (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (i : Seq ν) (j : Seq ν')
    (w : List ℕ) (hw : ValidWord ν'.card w) :
    let t := mackeySuffixTop (Q := Q) q i j w
    let b := mackeyBotOne Q q
    let W := blockPassWord q.α.card q.γ.card q.β.card
    castAlg Q h.symm (concat Q ν ν' t * ψw W * botConcat Q h b) =
      e (seqCast h.symm (i.append j)) * ψw (shiftWord ν.card w) * ψw W *
        concat Q A D (quadBot q 1) := by
  intro t b W
  have hi := concat_quadTop_one_mul_ψD (Q := Q) h q
  rw [← ψw_blockPassWord_eq_quadPerm h q] at hi
  change castAlg Q h.symm (concat Q ν ν' (_ * quadTop q 1) *
    ψw W * botConcat Q h (quadBot q 1)) = _
  rw [concat_mul, mul_assoc (concat Q ν ν' _) (concat Q ν ν' (quadTop q 1)) (ψw W), hi]
  simp only [mul_assoc, ← botConcat_mul, quadBot_one_mul]
  rw [← e_mul_ψw_shiftWord_eq_concat i j w hw, botConcat_apply]
  simp only [map_mul, castAlg_e, castAlg_ψw, castAlg_symm_castAlg, mul_assoc, W]

private theorem ψw_quadPerm_of_β_eq_zero (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (hβ : q.β = 0) :
    (ψw (canWord (ν + ν').card (quadPerm h q)) : KLRAlgebra k Q (ν + ν')) = 1 := by
  rw [← ψw_blockPassWord_eq_quadPerm h q]
  have hn : blockPassWord q.α.card q.γ.card q.β.card = [] := by
    rw [hβ, Multiset.card_zero, blockPassWord, List.flatMap_eq_nil_iff]
    simp
  rw [hn, ψw_nil]

private theorem mackeySuffixTop_read (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D)
    (hpass : (ψw (canWord (ν + ν').card (quadPerm h q)) : KLRAlgebra k Q (ν + ν')) = 1)
    (i : Seq ν) (j : Seq ν') (w : List ℕ) (hw : ValidWord ν'.card w) :
    let t := mackeySuffixTop (Q := Q) q i j w
    let b := mackeyBotOne Q q
    castAlg Q h.symm (concat Q ν ν' t *
      ψw (canWord (ν + ν').card (quadPerm h q)) * botConcat Q h b) =
      e (seqCast h.symm (i.append j)) * ψw (shiftWord ν.card w) *
        concat Q A D (quadBot q 1) := by
  have hi := concat_quadTop_one_mul_ψD (Q := Q) h q
  rw [hpass, mul_one, one_mul] at hi
  change castAlg Q h.symm (concat Q ν ν' (_ * quadTop q 1) *
    ψw (canWord (ν + ν').card (quadPerm h q)) * botConcat Q h (quadBot q 1)) = _
  rw [hpass, mul_one, concat_mul, hi, mul_assoc, ← botConcat_mul, quadBot_one_mul,
    ← e_mul_ψw_shiftWord_eq_concat i j w hw, botConcat_apply, map_mul, map_mul,
    castAlg_e, castAlg_ψw, castAlg_symm_castAlg]

end Categorification.KLR.KLRAlgebra

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}

local notation "A" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
local notation "D" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
local notation "S" => stendhalQ Q Λ

variable {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

local notation "In" => CutInput Q Λ θ β N
local notation "U" => cutStandardUnit Q Λ θ β N
local notation "Uaff" => indShuffleUnit (Q := S) (ν := A) (ν' := D) In
local notation "act" => cutStandardAction Q Λ θ β N
local notation "aff" => affineToTensor Q Λ θ β
local notation "Filt" n:max => cutMackeyFilt Q Λ θ β N n 0
local notation "Lay" n:max => SubLayer (Filt n) (cutMackeyFiltLower Q Λ θ β N n 0)

open Classical in
/-- Every vector at a cut loading is a sum of the projected inverse-shuffle
diagrams on standardization units. These are the cut-side generators in
Webster v3, §7.3, proof of Lemma 7.19. -/
theorem cutStandardAction_e_eq_sum_shuffle (hQ : KLRSymm Q) (s : Seq (A + D))
    (v : CutStandard Q Λ θ β N) :
    ∃ x : Shuffle (Seq.card_add' A D) → N, act hQ (aff (e s)) v =
      ∑ u, act hQ (aff (e s * ψw (shufWord u).reverse)) (U (x u)) := by
  obtain ⟨y, rfl⟩ := (Submodule.mkQ_surjective _ v)
  let Φ := indDecomp (ν := A) (ν' := D) (cutStendhalQ_symm Q Λ hQ) In
  refine ⟨fun u => (Φ y u : N), ?_⟩
  have hy : y = ∑ u, (BalancedTensor.tmul (hatWRevSub u) (Φ y u) : Ind S A D In) :=
    ((Φ).symm_apply_apply y).symm.trans
      (indDecomp_symm_apply (cutStendhalQ_symm Q Λ hQ) In (Φ y))
  conv_lhs => rw [cutStandardAction_affineToTensor, hy, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change Submodule.mkQ _ ((e s : KLRAlgebra k S (A + D)) •
    (BalancedTensor.tmul (hatWRevSub u) (Φ y u) : Ind S A D In)) =
    act hQ (aff (e s * ψw (shufWord u).reverse)) (Submodule.mkQ _ (Uaff (Φ y u)))
  rw [cutStandardAction_affineToTensor]
  apply congrArg (fun z : Ind S A D In => Submodule.mkQ _ z)
  rw [mul_smul]
  exact congrArg (fun z : Ind S A D In => (e s : KLRAlgebra k S (A + D)) • z) (by
    rw [indShuffleUnit, BalancedTensor.smul_tmul']
    rfl)

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
private theorem cutLayerClass_eq_zero {n : ℕ} {v : CutStandard Q Λ θ β N}
    (hv : v ∈ Filt n) (hz : v = 0) :
    (Submodule.Quotient.mk ⟨v, hv⟩ : Lay n) = 0 := by
  have h : (⟨v, hv⟩ : Filt n) = 0 := Subtype.ext hz
  rw [h, Submodule.Quotient.mk_zero]

private theorem cutSuffix_action (hQ : KLRSymm Q) (s : Seq (A + D))
    (w : List ℕ) (x : N) :
    act hQ (aff (e s * ψw w)) (U x) =
      act hQ (aff (ψw w)) (U (concatIdem (Q := S) ((wordProd (A + D).card w)⁻¹ • s) •
        (show In from x))) := by
  have hp : (e s * ψw w : KLRAlgebra k S (A + D)) • Uaff (show In from x) =
      (ψw w : KLRAlgebra k S (A + D)) • Uaff
        (concatIdem (Q := S) ((wordProd (A + D).card w)⁻¹ • s) • (show In from x)) := by
    rw [e_mul_ψw, mul_smul, idem_smul_indShuffleUnit]
  exact (cutStandardAction_affineToTensor Q Λ θ β hQ _ (Uaff x)).trans
    ((congrArg (Submodule.mkQ _) hp).trans
      (cutStandardAction_affineToTensor Q Λ θ β hQ _ (Uaff _)).symm)

/-- A loaded word on a standardization unit depends only on the coefficient
at its inverse loading. This includes words with a rectangular passage. -/
theorem cutStandardAction_loadedWord_unit_eq_of_projection (hQ : KLRSymm Q)
    (s : Seq (A + D)) (w : List ℕ) (x y : N)
    (hxy : concatIdem (Q := S) ((wordProd (A + D).card w)⁻¹ • s) • (show In from x) =
      concatIdem (Q := S) ((wordProd (A + D).card w)⁻¹ • s) • (show In from y)) :
    act hQ (aff (e s * ψw w)) (U x) = act hQ (aff (e s * ψw w)) (U y) :=
  (cutSuffix_action hQ s w x).trans
    ((congrArg (fun t : In => act hQ (aff (ψw w)) (U (show N from t))) hxy).trans
      (cutSuffix_action hQ s w y).symm)

/-- The projected suffix generator of the cut is the class of a specific pure
Mackey tensor. The coefficient is its inverse-shuffled loading component. If that
component is zero, both classes vanish. This is the cut-side computation in the
trace half of Webster v3, Lemma 7.19. -/
theorem cutMackeyLayerMap_suffixShuffle_unit (hQ : KLRSymm Q)
    {ν ν' : Multiset (I ⊕ Fin (a + r))} (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (hβ : q.β = 0) (i : Seq ν) (j : Seq ν')
    (w : List ℕ) (hw : ValidWord ν'.card w) (u : Shuffle (Seq.card_add' A D))
    (hu : u.1 = (wordProd (A + D).card (shiftWord ν.card w))⁻¹) (x : N)
    (hx : act hQ (aff (e (seqCast h.symm (i.append j)) * ψw (shiftWord ν.card w)))
      (U x) ∈ Filt (ν.card)) :
    let s := seqCast h.symm (i.append j)
    let x' : In := concatIdem (Q := S) (u.1 • s) • (show In from x)
    let h₀ : q.β.card = 0 := by rw [hβ, Multiset.card_zero]
    cutMackeyLayerMap Q Λ θ β N ν.card 0
      (indMackeyLeftMap h In q h₀ (mackeySuffixTensor (Q := S) q i j w x')) =
      (Submodule.Quotient.mk ⟨_, hx⟩ : Lay (ν.card)) := by
  intro s x' h₀
  let z : KLRAlgebra k S (A + D) := e s * ψw (shiftWord ν.card w)
  have hact (y : N) : act hQ (aff z) (U y) =
      act hQ (aff (ψw (shiftWord ν.card w)))
        (U (concatIdem (Q := S) (u.1 • s) • (show In from y))) := by
    rw [hu]
    exact cutSuffix_action hQ s (shiftWord ν.card w) y
  by_cases hm : x' = 0
  · have hzero : (show N from x') = (0 : N) := hm
    have hx0 : act hQ (aff z) (U x) = 0 := by
      calc act hQ (aff z) (U x) = act hQ (aff (ψw (shiftWord ν.card w))) (U x') := hact x
        _ = act hQ (aff (ψw (shiftWord ν.card w))) (U (0 : N)) :=
          congrArg (fun y : N => act hQ (aff (ψw (shiftWord ν.card w))) (U y)) hzero
        _ = 0 := by rw [map_zero, map_zero]
    have ht : mackeySuffixTensor (Q := S) q i j w x' = 0 :=
      (congrArg (mackeySuffixTensor (Q := S) q i j w) hm).trans
        (mackeySuffixTensor_zero q i j w)
    let F : MackeyLeftInd S In q →ₗ[k] Lay (ν.card) :=
      (cutMackeyLayerMap Q Λ θ β N ν.card 0).comp (indMackeyLeftMap h In q h₀)
    change F (mackeySuffixTensor (Q := S) q i j w x') = _
    exact ((congrArg (fun y => F y) ht).trans F.map_zero).trans
      (cutLayerClass_eq_zero hx hx0).symm
  · have hsame : act hQ (aff z) (U (show N from x')) = act hQ (aff z) (U x) := by
      rw [hact (show N from x'), hact x]
      change act hQ _ (U (concatIdem (Q := S) (u.1 • s) •
        (concatIdem (Q := S) (u.1 • s) • (show In from x)))) = _
      rw [smul_smul, (concatIdem_idem (Q := S) (u.1 • s)).eq]
    have hz : z * concat S A D (quadBot q 1) = z :=
      cutInput_suffixShuffle_mul_botIdem h q hβ i j w hw u hu (show In from x) hm
    have hz' : z * oneConcat S A D = z := by
      calc z * oneConcat S A D = (z * concat S A D (quadBot q 1)) * oneConcat S A D :=
            congrArg (· * oneConcat S A D) hz.symm
        _ = z := by rw [mul_assoc, concat_mul_oneConcat, hz]
    have hread := mackeySuffixTop_read (Q := S) h q
      (ψw_quadPerm_of_β_eq_zero (Q := S) h q hβ) i j w hw
    refine (congrArg (fun y => cutMackeyLayerMap Q Λ θ β N ν.card 0 y)
      (mackeySuffixTensor_layer (Q := S) h q h₀ i j w x')).trans ?_
    refine (cutMackeyLayerMap_indSubquotBil_unit Q Λ θ β N hQ h _
      (hread.trans (hz.trans hz'.symm)) (show N from x') ?_).trans ?_
    · exact hsame.symm ▸ hx
    · exact congrArg (fun y : Filt (ν.card) => (Submodule.Quotient.mk y : Lay (ν.card)))
        (Subtype.ext hsame)

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
private theorem cutLayer_mk_cast {n n' : ℕ} (hn : n = n')
    {x y : CutStandard Q Λ θ β N} (hx : x ∈ Filt n) (hy : y ∈ Filt n')
    (hxy : x = y) :
    cast (congrArg (fun i => Lay i) hn) (Submodule.Quotient.mk ⟨x, hx⟩ : Lay n) =
      (Submodule.Quotient.mk ⟨y, hy⟩ : Lay n') := by
  subst n'
  subst y
  rfl

/-- The pure suffix tensor evaluated in the cut layer at the specified position. -/
def cutMackeySuffixLayerValue (l : Seq (A + D)) (p : ℕ) (hp : p ≤ (A + D).card)
    (q : MackeyQuad (Seq.prefixWt l p hp) (Seq.suffixWt l p hp) A D)
    (h₀ : q.β.card = 0) (w : List ℕ) (u : Shuffle (Seq.card_add' A D)) (x : N) :
    Lay p :=
  let ν := Seq.prefixWt l p hp
  let i := Seq.prefixSeq l p hp
  let j := Seq.suffixSeq l p hp
  let x' : In := concatIdem (Q := S) (u.1 • l) • (show In from x)
  cast (congrArg (fun n => Lay n) (Seq.card_prefixWt l p hp))
    (cutMackeyLayerMap Q Λ θ β N ν.card 0
      (indMackeyLeftMap (Seq.prefixWt_add_suffixWt l p hp).symm In q h₀
        (mackeySuffixTensor (Q := S) q i j w x')))

/-- Read the cut suffix formula at the position of the loading split. In the
trace comparison of Webster v3, Lemma 7.19, this position is `midPos`. -/
theorem cutMackeyLayerMap_suffixShuffle_unit_at (hQ : KLRSymm Q)
    (l : Seq (A + D)) (p : ℕ) (hp : p ≤ (A + D).card)
    (q : MackeyQuad (Seq.prefixWt l p hp) (Seq.suffixWt l p hp) A D) (hβ : q.β = 0)
    (w : List ℕ) (hw : ValidWord (Seq.suffixWt l p hp).card w)
    (u : Shuffle (Seq.card_add' A D))
    (hu : u.1 = (wordProd (A + D).card (shiftWord p w))⁻¹) (x : N)
    (hx : act hQ (aff (e l * ψw (shiftWord p w))) (U x) ∈ Filt p) :
    cutMackeySuffixLayerValue l p hp q (by rw [hβ, Multiset.card_zero]) w u x =
      (Submodule.Quotient.mk ⟨_, hx⟩ : Lay p) := by
  let ν := Seq.prefixWt l p hp
  let i := Seq.prefixSeq l p hp
  let j := Seq.suffixSeq l p hp
  let x' : In := concatIdem (Q := S) (u.1 • l) • (show In from x)
  let h := (Seq.prefixWt_add_suffixWt l p hp).symm
  have hs : seqCast h.symm (i.append j) = l := Seq.seqCast_append_prefixSeq_suffixSeq l p hp
  have hn : ν.card = p := Seq.card_prefixWt l p hp
  have hword :
      (e (seqCast h.symm (i.append j)) * ψw (shiftWord ν.card w) : KLRAlgebra k S (A + D)) =
        e l * ψw (shiftWord p w) := by
    rw [hs, hn]
  have hu' : u.1 = (wordProd (A + D).card (shiftWord ν.card w))⁻¹ := by
    rw [hn]
    exact hu
  have hx' : act hQ (aff (e (seqCast h.symm (i.append j)) * ψw (shiftWord ν.card w)))
      (U x) ∈ Filt (ν.card) := by
    rw [hword, hn]
    exact hx
  have hcoef :
      (concatIdem (Q := S) (u.1 • seqCast h.symm (i.append j)) • (show In from x) : In) = x' :=
    congrArg (fun l' => concatIdem (Q := S) (u.1 • l') • (show In from x)) hs
  have he := cutMackeyLayerMap_suffixShuffle_unit hQ h q hβ i j w hw u hu' x hx'
  dsimp only at he
  rw [hcoef] at he
  refine (congrArg (cast (congrArg (fun n => Lay n) hn)) he).trans ?_
  exact cutLayer_mk_cast hn hx' hx
    (congrArg (fun z => act hQ (aff z) (U x)) hword)

/-- A compatible loading in a Mackey datum with no outgoing head strands is represented
by its loaded standardization unit. The incoming block may be nonempty, as it is on the
plus side of Webster v3, §7.3, Lemma 7.19. -/
theorem cutMackeyLayerMap_loadedUnit_no_outgoing (hQ : KLRSymm Q)
    {ν ν' : Multiset (I ⊕ Fin (a + r))} (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (hγ : q.γ = 0) {c : ℕ} (hc : q.β.card = c)
    (i : Seq ν) (j : Seq ν') (iα : Seq q.α) (iβ : Seq q.β) (iγ : Seq q.γ) (iδ : Seq q.δ)
    (hload : seqCast h.symm (i.append j) =
      (seqCast q.h₃ (iα.append iγ)).append (seqCast q.h₄ (iβ.append iδ))) (x : N)
    (hx : act hQ (aff (e (seqCast h.symm (i.append j)))) (U x) ∈
      cutMackeyFilt Q Λ θ β N ν.card c) :
    cutMackeyLayerMap Q Λ θ β N ν.card c
      (indMackeyLeftMap h In q hc (mackeySuffixTensor (Q := S) q i j [] (show In from x))) =
      (Submodule.Quotient.mk ⟨_, hx⟩ : SubLayer (cutMackeyFilt Q Λ θ β N ν.card c)
        (cutMackeyFiltLower Q Λ θ β N ν.card c)) := by
  let l := seqCast h.symm (i.append j)
  have hright : concatIdem (Q := S) l * quadBot q 1 = concatIdem (Q := S) l := by
    rw [show l = _ from hload, concatIdem_append, quadBot_one,
      Algebra.TensorProduct.tmul_mul_tmul, e_mul_castAlg_oneConcat, e_mul_castAlg_oneConcat]
  have hel : concat S A D (concatIdem (Q := S) l) = e l := by
    rw [show l = _ from hload, concatIdem_append, concat_e_tmul_e]
  have hgate : (e l : KLRAlgebra k S (A + D)) * concat S A D (quadBot q 1) = e l := by
    rw [← hel, ← concat_mul, hright]
  have hone : (e l : KLRAlgebra k S (A + D)) * oneConcat S A D = e l := by
    rw [← hel, concat_mul_oneConcat]
  have hpass : (ψw (canWord (ν + ν').card (quadPerm h q)) : KLRAlgebra k S (ν + ν')) = 1 := by
    rw [← ψw_blockPassWord_eq_quadPerm h q, hγ, Multiset.card_zero]
    simp only [blockPassWord, List.range'_zero, List.flatMap_nil, ψw_nil]
  have hread := mackeySuffixTop_read (Q := S) h q hpass i j [] (validWord_nil _)
  simp only [shiftWord, List.map_nil, ψw_nil, mul_one] at hread
  refine (congrArg (fun y => cutMackeyLayerMap Q Λ θ β N ν.card c y)
    (mackeySuffixTensor_layer (Q := S) h q hc i j [] (show In from x))).trans ?_
  exact cutMackeyLayerMap_indSubquotBil_unit Q Λ θ β N hQ h _
    (hread.trans (hgate.trans hone.symm)) x hx

/-- The identity-shuffle pure tensor with a bottom-corner coefficient is the
standardization unit in the Mackey layer when there are no outgoing head strands. -/
theorem cutMackeyLayerMap_topOneUnit_no_outgoing (hQ : KLRSymm Q)
    {ν ν' : Multiset (I ⊕ Fin (a + r))} (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) (hγ : q.γ = 0) {c : ℕ} (hc : q.β.card = c)
    (x : botCorner S q In) :
    ∃ hx : U (show N from (x : In)) ∈ cutMackeyFilt Q Λ θ β N ν.card c,
      cutMackeyLayerMap Q Λ θ β N ν.card c
        (indMackeyLeftMap h In q hc
          (BalancedTensor.tmul (mackeyTopOne q) (BalancedTensor.tmul (mackeyBotOne S q) (x : In)))) =
        (Submodule.Quotient.mk ⟨_, hx⟩ :
          SubLayer (cutMackeyFilt Q Λ θ β N ν.card c) (cutMackeyFiltLower Q Λ θ β N ν.card c)) := by
  let t : MackeyTop S q := mackeyTopOne q
  let b := mackeyBotOne S q
  let z := concat S A D (quadBot q 1)
  let r := concat S ν ν' t * ψw (blockPassWord q.α.card q.γ.card q.β.card) * botConcat S h b
  have hr : r ∈ mackeyBimodFilt S h c := by
    simpa only [r, ψw_blockPassWord_eq_quadPerm h q] using
      concat_mul_ψD_mul_mem (Q := S) h q hc t b
  have hpass : (ψw (blockPassWord q.α.card q.γ.card q.β.card) : KLRAlgebra k S (ν + ν')) = 1 := by
    rw [hγ, Multiset.card_zero]
    simp only [blockPassWord, List.range'_zero, List.flatMap_nil, ψw_nil]
  have hconcat := concat_quadTop_one_mul_ψD (Q := S) h q
  rw [← ψw_blockPassWord_eq_quadPerm h q, hpass, mul_one, one_mul] at hconcat
  have hread : castAlg S h.symm r = z * oneConcat S A D := by
    change castAlg S h.symm (concat S ν ν' (quadTop q 1) *
      ψw (blockPassWord q.α.card q.γ.card q.β.card) * botConcat S h (quadBot q 1)) = _
    rw [hpass, mul_one, hconcat, ← botConcat_mul, quadBot_one_mul, botConcat_apply,
      castAlg_symm_castAlg, concat_mul_oneConcat]
  have hunit : act hQ (aff z) (U (show N from (x : In))) = U (show N from (x : In)) :=
    (cutStandardAction_concat_unit Q Λ θ β N hQ (quadBot q 1) _).trans
      (congrArg (fun y : In => U (show N from y)) ((mem_botCorner q In).1 x.2))
  have hx := cutUnit_mem_of_mackeyRepresentative Q Λ θ β N hQ h hr hread (show N from (x : In))
  refine ⟨hunit ▸ hx, ?_⟩
  exact (congrArg (cutMackeyLayerMap Q Λ θ β N ν.card c)
    (indMackeyLeftMap_tmul_blockPass h In q hc t b (x : In))).trans
    ((cutMackeyLayerMap_indSubquotBil_unit Q Λ θ β N hQ h hr hread
      (show N from (x : In)) hx).trans
      (congrArg Submodule.Quotient.mk (Subtype.ext hunit)))

/-- On a bottom-corner coefficient, the affine word of the loaded suffix and
rectangular passage gives the class of the corresponding pure Mackey tensor.
The bottom projection is already the identity on this coefficient. -/
theorem cutMackeyLayerMap_suffixShuffle_blockPass_unit (hQ : KLRSymm Q)
    {ν ν' : Multiset (I ⊕ Fin (a + r))} (h : A + D = ν + ν')
    (q : MackeyQuad ν ν' A D) {c : ℕ} (hc : q.β.card = c)
    (i : Seq ν) (j : Seq ν') (w : List ℕ) (hw : ValidWord ν'.card w)
    (x : botCorner S q In) :
    let z : KLRAlgebra k S (A + D) :=
      e (seqCast h.symm (i.append j)) * ψw (shiftWord ν.card w) *
        ψw (blockPassWord q.α.card q.γ.card q.β.card)
    ∃ hx : act hQ (aff z) (U (show N from (x : In))) ∈ cutMackeyFilt Q Λ θ β N ν.card c,
      cutMackeyLayerMap Q Λ θ β N ν.card c
        (indMackeyLeftMap h In q hc (mackeySuffixTensor (Q := S) q i j w x.1)) =
        (Submodule.Quotient.mk ⟨_, hx⟩ : SubLayer (cutMackeyFilt Q Λ θ β N ν.card c)
          (cutMackeyFiltLower Q Λ θ β N ν.card c)) := by
  intro z
  let t := mackeySuffixTop (Q := S) q i j w
  let b := mackeyBotOne S q
  let W := blockPassWord q.α.card q.γ.card q.β.card
  let r := concat S ν ν' t * ψw W * botConcat S h b
  let E := concat S A D (quadBot q 1)
  have hr : r ∈ mackeyBimodFilt S h c := by
    simpa only [r, W, ψw_blockPassWord_eq_quadPerm h q] using
      concat_mul_ψD_mul_mem (Q := S) h q hc t b
  have hz : castAlg S h.symm r = (z * E) * oneConcat S A D := by
    rw [mul_assoc, show E * oneConcat S A D = E from concat_mul_oneConcat _]
    exact mackeySuffixTop_blockPass_read (Q := S) h q i j w hw
  have hE : act hQ (aff E) (U (show N from (x : In))) = U (show N from (x : In)) :=
    (cutStandardAction_concat_unit Q Λ θ β N hQ (quadBot q 1) _).trans
      (congrArg (fun y : In => U (show N from y)) ((mem_botCorner q In).1 x.2))
  have hsame : act hQ (aff (z * E)) (U (show N from (x : In))) =
      act hQ (aff z) (U (show N from (x : In))) := by
    rw [map_mul, map_mul, Module.End.mul_apply, hE]
  have hx := cutUnit_mem_of_mackeyRepresentative Q Λ θ β N hQ h hr hz (show N from (x : In))
  refine ⟨hsame ▸ hx, ?_⟩
  exact (congrArg (cutMackeyLayerMap Q Λ θ β N ν.card c)
    (indMackeyLeftMap_tmul_blockPass h In q hc t b (x : In))).trans
    ((cutMackeyLayerMap_indSubquotBil_unit Q Λ θ β N hQ h hr hz
      (show N from (x : In)) hx).trans
      (congrArg Submodule.Quotient.mk (Subtype.ext hsame)))


section NestedUnit

variable {I k : Type*} [DecidableEq I] [CommRing k] {a m r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (a + (m + r)) → I →₀ ℕ)
  (θ β γ : Multiset I) (hQ : KLRSymm Q)
  {N : Type*} [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebra Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N]

local notation "Λi" => blocksTailLabels Λ
local notation "InnerCoeff" => BlocksInner Q Λ θ β γ N
local notation "Mid" => BlocksMid Q Λ θ β γ N hQ
local notation "Ai" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight m β)
local notation "Di" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd m)) (stendhalWeight r γ)

/-- An outer tensor acting on the inner unit with a concatenated affine inner
factor acts directly on the three-block coefficient. -/
theorem blocksMid_tmul_affine_concat_unit (H : blocksHeadAlgebra Q Λ θ)
    (t : TensorKLR (stendhalQ Q Λi) Ai Di) (x : N) :
    ((H ⊗ₜ affineToTensor Q Λi β γ (concat (stendhalQ Q Λi) Ai Di t)) :
      cutFactorAlgebra Q Λ θ (β + γ)) •
      (show Mid from cutStandardUnit Q Λi β γ InnerCoeff (show InnerCoeff from x)) =
    (show Mid from cutStandardUnit Q Λi β γ InnerCoeff (show InnerCoeff from
      ((H ⊗ₜ cutInputMap Q Λi β γ t) : blocksFactorAlgebra Q Λ θ β γ) • x)) := by
  have hunit : cutStandardAction Q Λi β γ InnerCoeff hQ
      (affineToTensor Q Λi β γ (concat (stendhalQ Q Λi) Ai Di t))
      (cutStandardUnit Q Λi β γ InnerCoeff (show InnerCoeff from x)) =
    cutStandardUnit Q Λi β γ InnerCoeff (cutInputMap Q Λi β γ t • (show InnerCoeff from x)) :=
    cutStandardAction_concat_unit Q Λi β γ InnerCoeff hQ t (show InnerCoeff from x)
  rw [blocksMid_smul, blocksMidAction, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply,
    hunit, blocksHeadAction_apply]
  change cutStandardUnit Q Λi β γ InnerCoeff
    (blocksHeadEnd Q Λ θ β γ N H (cutInputMap Q Λi β γ t • (show InnerCoeff from x))) = _
  apply congrArg (cutStandardUnit Q Λi β γ InnerCoeff)
  change ((H ⊗ₜ (1 : cutFactorAlgebra Q Λi β γ)) : blocksFactorAlgebra Q Λ θ β γ) •
    (((1 : blocksHeadAlgebra Q Λ θ) ⊗ₜ cutInputMap Q Λi β γ t) :
      blocksFactorAlgebra Q Λ θ β γ) • x = _
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end NestedUnit

end Categorification.Stendhal
