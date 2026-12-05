/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCutOrdered
import Categorification.Algebra.IndependentImages

/-!
# The inner Mackey layers as sums of window-induced pieces

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: in a Mackey
term of the second restriction (cut at the start of the window), the prefix shuffles
(Khovanov–Lauda I, arXiv:0803.4121v2, §2.6, Proposition 2.16) and the prefix loadings
split the term into window-induced pieces, one for each shuffle `u` and loading `s`, whose
coefficients are the bottom coefficients fixed by the prefix loading `u s`. These pieces are
independent and span the Mackey term (`iSupIndep_mackeyWindowFixedRange`,
`iSup_mackeyWindowFixedRange`): the projectors onto them are complete orthogonal idempotents.

Summing over the inner Mackey data (Proposition 2.18) and passing to the nested ordered layer
of partial standardization, whose kernel is that of an idempotent preserving each piece, the
images of the window inductions are independent (`iSupIndep_cutInputWindowPiece`) and span
the image of the `1_{p,W}`-part of the inner layer (`iSup_cutInputWindowPiece`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open Equiv TypeA MulOpposite
open scoped TensorProduct

section ConcatIdem

variable {I k : Type*} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν ν' : Multiset I}

/-- The idempotents `1_t` of `R(ν) ⊗ R(ν')` are orthogonal. -/
theorem concatIdem_mul_concatIdem_eq (t t' : Seq (ν + ν')) :
    (concatIdem (Q := Q) t * concatIdem t' : TensorKLR Q ν ν') =
      if t = t' then concatIdem t else 0 := by
  split_ifs with h
  · subst h
    exact (concatIdem_idem t).eq
  · rw [concatIdem, concatIdem, Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' hp' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    rw [Algebra.TensorProduct.tmul_mul_tmul, e_mul_e, e_mul_e]
    split_ifs with h₁ h₂
    · exact absurd (hp.symm.trans (by rw [h₁, h₂, hp'])) h
    · rw [TensorProduct.tmul_zero]
    · rw [TensorProduct.zero_tmul]
    · rw [TensorProduct.zero_tmul]

/-- The idempotents `1_t` of `R(ν) ⊗ R(ν')` sum to `1`. -/
theorem sum_concatIdem : ∑ t : Seq (ν + ν'), (concatIdem (Q := Q) t : TensorKLR Q ν ν') = 1 := by
  classical
  simp only [concatIdem]
  rw [Finset.sum_fiberwise Finset.univ (fun p : Seq ν × Seq ν' => p.1.append p.2)
    (fun p => (e p.1 ⊗ₜ e p.2 : TensorKLR Q ν ν')), Fintype.sum_prod_type]
  simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_e]
  rfl

/-- The shuffled idempotents `1_{u s}` sum to `1`. -/
theorem sum_concatIdem_smul (u : Perm (Fin (Multiset.card (ν + ν')))) :
    ∑ s : Seq (ν + ν'), (concatIdem (Q := Q) (u • s) : TensorKLR Q ν ν') = 1 :=
  (Fintype.sum_bijective (u • ·) (MulAction.bijective u) _ _ fun _ => rfl).trans sum_concatIdem

end ConcatIdem

section Pieces

variable {I k : Type*} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {p W a b : Multiset I} (r : MackeyQuad p W a b)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR Q a b) N]
  (hsym : KLRSymm Q)

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower

local notation "BotN" => BalancedTensor k (QuadAlg Q r) (TensorKLR Q a b) (MackeyBot Q r) N
local notation "J" => Ind Q r.γ r.δ BotN
local notation "Sh" => Shuffle (Seq.card_add' r.α r.β)
local notation "MR" => BalancedTensor.mapRight (k := k) (M := IndBimod Q r.γ r.δ)
  (B := KLRAlgebra k Q (r.γ + r.δ))

private theorem mapRight_mapRight (P P' : Module.End (TensorKLR Q r.γ r.δ) BotN) (w : J) :
    MR P (MR P' w) = MR (P * P') w := by
  rw [Module.End.mul_eq_comp, BalancedTensor.mapRight_comp]
  rfl

private theorem mapRight_zero' (w : J) : MR (0 : Module.End (TensorKLR Q r.γ r.δ) BotN) w = 0 :=
  LinearMap.congr_fun (map_zero (BalancedTensor.endMapRight k (KLRAlgebra k Q (r.γ + r.δ))
    (IndBimod Q r.γ r.δ) (A := TensorKLR Q r.γ r.δ) (N := BotN))) w

private theorem prefixProj_mul (s s' : Seq (r.α + r.β)) (u : Sh) :
    mackeyWindowPrefixProj (Q := Q) r N s u * mackeyWindowPrefixProj r N s' u =
      if s = s' then mackeyWindowPrefixProj r N s u else 0 := by
  refine LinearMap.ext fun z => ?_
  change (concatIdem (Q := Q) (ν := r.α) (ν' := r.β) (u.1 • s) ⊗ₜ
      (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • ((concatIdem (Q := Q) (ν := r.α) (ν' := r.β)
      (u.1 • s') ⊗ₜ (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z) = _
  rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, concatIdem_mul_concatIdem_eq, one_mul]
  by_cases h : s = s'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · have hu : u.1 • s ≠ u.1 • s' := fun he => h (smul_left_cancel _ he)
    rw [ite_eq_right hu, ite_eq_right h, TensorProduct.zero_tmul, zero_smul]
    rfl

private theorem sum_prefixProj (u : Sh) :
    ∑ s, mackeyWindowPrefixProj (Q := Q) r N s u = 1 := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.sum_apply]
  change ∑ s, (concatIdem (Q := Q) (ν := r.α) (ν' := r.β) (u.1 • s) ⊗ₜ
      (1 : TensorKLR Q r.γ r.δ) : QuadAlg Q r) • z = z
  rw [← Finset.sum_smul, ← TensorProduct.sum_tmul, sum_concatIdem_smul, ← Algebra.TensorProduct.one_def,
    one_smul]

/-- **The projector onto the window-induced piece of a prefix shuffle and a prefix loading.** -/
def mackeyWindowPieceProj (u : Sh) (s : Seq (r.α + r.β)) :
    MackeyLeftInd Q N r →ₗ[k] MackeyLeftInd Q N r :=
  mackeyWindowShuffleMap r N u ∘ₗ (MR (mackeyWindowPrefixProj (Q := Q) r N s u)).restrictScalars k ∘ₗ
    mackeyWindowShuffleCoord r N hsym u

theorem mackeyWindowPieceProj_apply (u : Sh) (s : Seq (r.α + r.β)) (x : MackeyLeftInd Q N r) :
    mackeyWindowPieceProj r N hsym u s x = mackeyWindowShuffleMap r N u
      (MR (mackeyWindowPrefixProj (Q := Q) r N s u) (mackeyWindowShuffleCoord r N hsym u x)) :=
  rfl

theorem mackeyWindowPieceProj_idem (u : Sh) (s : Seq (r.α + r.β)) (x : MackeyLeftInd Q N r) :
    mackeyWindowPieceProj r N hsym u s (mackeyWindowPieceProj r N hsym u s x) =
      mackeyWindowPieceProj r N hsym u s x := by
  classical
  rw [mackeyWindowPieceProj_apply, mackeyWindowPieceProj_apply, mackeyWindowShuffleCoord_map,
    ite_eq_left rfl, mapRight_mapRight, prefixProj_mul, ite_eq_left rfl]

theorem mackeyWindowPieceProj_orth (us us' : Sh × Seq (r.α + r.β)) (hne : us ≠ us')
    (x : MackeyLeftInd Q N r) :
    mackeyWindowPieceProj r N hsym us.1 us.2 (mackeyWindowPieceProj r N hsym us'.1 us'.2 x) = 0 := by
  classical
  obtain ⟨u, s⟩ := us
  obtain ⟨u', s'⟩ := us'
  rw [mackeyWindowPieceProj_apply, mackeyWindowPieceProj_apply, mackeyWindowShuffleCoord_map]
  by_cases hu : u = u'
  · subst hu
    have hs : s ≠ s' := fun h => hne (by rw [h])
    rw [ite_eq_left rfl, mapRight_mapRight, prefixProj_mul, ite_eq_right hs, mapRight_zero', map_zero]
  · rw [ite_eq_right hu, map_zero, map_zero]

include hsym in
private theorem sum_shuffleMap_coord (x : MackeyLeftInd Q N r) :
    ∑ u, mackeyWindowShuffleMap r N u (mackeyWindowShuffleCoord r N hsym u x) = x := by
  classical
  obtain ⟨f, rfl⟩ := (mackeyWindowShuffleEquiv r N hsym).surjective x
  have hf : mackeyWindowShuffleEquiv r N hsym f = ∑ v, mackeyWindowShuffleMap r N v (f v) := by
    conv_lhs => rw [← Finset.univ_sum_single f]
    rw [map_sum]
    exact Finset.sum_congr rfl fun v _ => mackeyWindowShuffleEquiv_single r N hsym v (f v)
  rw [hf]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum, Finset.sum_eq_single u (fun v _ hv => by
    rw [mackeyWindowShuffleCoord_map, ite_eq_right (Ne.symm hv)]) (by simp),
    mackeyWindowShuffleCoord_map, ite_eq_left rfl]

theorem sum_mackeyWindowPieceProj (x : MackeyLeftInd Q N r) :
    ∑ us : Sh × Seq (r.α + r.β), mackeyWindowPieceProj r N hsym us.1 us.2 x = x := by
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← sum_shuffleMap_coord r N hsym x]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [mackeyWindowPieceProj_apply, ← map_sum]
  congr 1
  have h := LinearMap.congr_fun (map_sum (BalancedTensor.endMapRight k
    (KLRAlgebra k Q (r.γ + r.δ)) (IndBimod Q r.γ r.δ) (A := TensorKLR Q r.γ r.δ) (N := BotN))
    (fun s => mackeyWindowPrefixProj (Q := Q) r N s u) Finset.univ)
    (mackeyWindowShuffleCoord r N hsym u x)
  rw [LinearMap.sum_apply] at h
  refine h.symm.trans ?_
  rw [sum_prefixProj, map_one]
  rfl

/-- The window-induced piece of a prefix shuffle `u` and a prefix loading `s`. -/
abbrev mackeyWindowFixedRange (u : Sh) (s : Seq (r.α + r.β)) : Submodule k (MackeyLeftInd Q N r) :=
  LinearMap.range (mackeyWindowShuffleMap (Q := Q) r N u ∘ₗ
    (MR (MackeyWindowFixedCoef (Q := Q) r N s u).subtype).restrictScalars k)

theorem range_mackeyWindowPieceProj (u : Sh) (s : Seq (r.α + r.β)) :
    LinearMap.range (mackeyWindowPieceProj r N hsym u s) = mackeyWindowFixedRange r N u s := by
  classical
  let P := mackeyWindowPrefixProj (Q := Q) r N s u
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hP : P = (LinearMap.range P).subtype.comp P.rangeRestrict := LinearMap.ext fun _ => rfl
    refine ⟨MR P.rangeRestrict (mackeyWindowShuffleCoord r N hsym u x), ?_⟩
    change mackeyWindowShuffleMap r N u (MR (LinearMap.range P).subtype (MR P.rangeRestrict _)) = _
    rw [mackeyWindowPieceProj_apply, ← LinearMap.comp_apply (MR (LinearMap.range P).subtype),
      ← BalancedTensor.mapRight_comp, ← hP]
  · rintro _ ⟨z, rfl⟩
    refine ⟨mackeyWindowShuffleMap r N u (MR (LinearMap.range P).subtype z), ?_⟩
    have hPs : P.comp (LinearMap.range P).subtype = (LinearMap.range P).subtype := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨_, ⟨w, rfl⟩⟩ := y
      change P (P w) = P w
      have h := LinearMap.congr_fun (prefixProj_mul r N s s u) w
      rw [ite_eq_left rfl] at h
      exact h
    rw [mackeyWindowPieceProj_apply, mackeyWindowShuffleCoord_map, ite_eq_left rfl,
      ← LinearMap.comp_apply (MR P), ← BalancedTensor.mapRight_comp, hPs]
    rfl

include hsym in
/-- **The window-induced pieces of a Mackey term are independent.** -/
theorem iSupIndep_mackeyWindowFixedRange :
    iSupIndep fun us : Sh × Seq (r.α + r.β) => mackeyWindowFixedRange (Q := Q) r N us.1 us.2 := by
  have h := iSupIndep_range_of_orthogonal (fun us : Sh × Seq (r.α + r.β) =>
    mackeyWindowPieceProj r N hsym us.1 us.2)
    (fun us x => mackeyWindowPieceProj_idem r N hsym us.1 us.2 x)
    (fun us us' hne x => mackeyWindowPieceProj_orth r N hsym us us' hne x)
  simpa only [range_mackeyWindowPieceProj] using h

include hsym in
/-- **The window-induced pieces of a Mackey term span it.** -/
theorem iSup_mackeyWindowFixedRange :
    ⨆ us : Sh × Seq (r.α + r.β), mackeyWindowFixedRange (Q := Q) r N us.1 us.2 = ⊤ := by
  have h := iSup_range_of_sum_eq_id (fun us : Sh × Seq (r.α + r.β) =>
    mackeyWindowPieceProj r N hsym us.1 us.2) (sum_mackeyWindowPieceProj r N hsym)
  simpa only [range_mackeyWindowPieceProj] using h

end Pieces

end Categorification.KLR.KLRAlgebra

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {a b : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + b) → I →₀ ℕ) (θ β : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd b)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight b β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "N₀" => CutInput Q Λ θ β N

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν')
  {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W) (c : ℕ)

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)

/- The window-induced pieces of an inner Mackey layer are indexed by an inner Mackey datum,
a prefix shuffle and a prefix loading. -/
set_option hygiene false in
local notation "IX" => Σ r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c},
    Shuffle (Seq.card_add' r.val.α r.val.β) × Seq (r.val.α + r.val.β)

/-- **The image of a window-induced piece in the nested ordered layer.** -/
abbrev cutInputWindowPiece (x : IX) :
    Submodule k (SubLayer ((indMackeyStep S q.val.α q.val.β F p.card c).map
      (cutInputOrderedOuterMap Q Λ θ β N q t h))
      ((indMackeyLower S q.val.α q.val.β F p.card c).map
      (cutInputOrderedOuterMap Q Λ θ β N q t h))) :=
  (LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1)).map
    (cutInputOrderedNestedMap Q Λ θ β N q t h p.card c)

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
private theorem range_cutInputWindowLayerMap (x : IX) :
    LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1) =
      (mackeyWindowFixedRange (Q := S) x.1.val F x.2.1 x.2.2).map
        (indMackeyLeftMap (Q := S) h₁ F x.1.val x.1.property) :=
  LinearMap.range_comp _ _

variable (hQ : KLRSymm Q)

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hQ in
private theorem iSupIndep_range_cutInputWindowLayerMap :
    iSupIndep fun x : IX =>
      LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1) := by
  have hS := cutStendhalQ_symm Q Λ hQ
  let B := fun r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c} =>
      LinearMap.range (indMackeyLeftMap (Q := S) h₁ F r.val r.property)
  let C := fun (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
      (us : Shuffle (Seq.card_add' r.val.α r.val.β) × Seq (r.val.α + r.val.β)) =>
        (mackeyWindowFixedRange (Q := S) r.val F us.1 us.2).map
          (indMackeyLeftMap (Q := S) h₁ F r.val r.property)
  have hC : ∀ r, iSupIndep (C r) := fun r =>
    LinearMap.iSupIndep_map (indMackeyLeftMap (Q := S) h₁ F r.val r.property)
      (indMackeyLeftMap_injective_of_klrSymm (Q := S) h₁ F hS r)
      (iSupIndep_mackeyWindowFixedRange (Q := S) r.val F hS)
  have hB : iSupIndep B := (indMackeyLeftMap_iSupIndep (Q := S) h₁ F hS
      (σ := fun u => Classical.choose (exists_reduced (Multiset.card (q.val.α + q.val.β)) u.1))
      (fun u => Classical.choose_spec (exists_reduced (Multiset.card (q.val.α + q.val.β)) u.1)) c)
  have key := iSupIndep_sigma_of_le hB hC fun r _ => LinearMap.map_le_range
  intro x
  have hx := key x
  simp only [range_cutInputWindowLayerMap Q Λ θ β N q t h₁ c]
  exact hx

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hQ in
private theorem iSup_range_cutInputWindowLayerMap :
    ⨆ x : IX,
      LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1) =
        LinearMap.range (indTopAct (Q := S) h₁ F c 1) := by
  have hS := cutStendhalQ_symm Q Λ hQ
  have hR := iSup_range_indMackeyLeftMap (Q := S) h₁ F hS
    (σ := fun u => Classical.choose (exists_reduced (Multiset.card (q.val.α + q.val.β)) u.1))
    (fun u => Classical.choose_spec (exists_reduced (Multiset.card (q.val.α + q.val.β)) u.1)) c
  refine Eq.trans ?_ hR
  apply le_antisymm
  · refine iSup_le fun x => ?_
    have hx := range_cutInputWindowLayerMap Q Λ θ β N q t h₁ c x
    refine hx.le.trans ?_
    exact le_iSup_of_le x.1 LinearMap.map_le_range
  · refine iSup_le fun r => ?_
    have hr : LinearMap.range (indMackeyLeftMap (Q := S) h₁ F r.val r.property) =
        ⨆ us : Shuffle (Seq.card_add' r.val.α r.val.β) × Seq (r.val.α + r.val.β),
          (mackeyWindowFixedRange (Q := S) r.val F us.1 us.2).map
            (indMackeyLeftMap (Q := S) h₁ F r.val r.property) :=
      (Submodule.map_top _).symm.trans ((congrArg (Submodule.map
        (indMackeyLeftMap (Q := S) h₁ F r.val r.property))
        (iSup_mackeyWindowFixedRange (Q := S) r.val F hS).symm).trans (Submodule.map_iSup _ _))
    refine hr.le.trans (iSup_le fun us => ?_)
    have hx := range_cutInputWindowLayerMap Q Λ θ β N q t h₁ c ⟨r, us⟩
    have hle := le_iSup (fun x : IX =>
      LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1)) ⟨r, us⟩
    dsimp only at hx hle
    exact hx.symm.le.trans hle

include hQ in
/-- **The window-induced pieces of a nested ordered layer are independent.** -/
theorem iSupIndep_cutInputWindowPiece :
    iSupIndep (cutInputWindowPiece Q Λ θ β N q t h h₁ c) := by
  have hA := iSupIndep_range_cutInputWindowLayerMap Q Λ θ β N q t h₁ c hQ
  have hP : ∀ (x : IX), ∀ y ∈ LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1),
      indMackeyLayerAct F (eSum S (cutInputOrderedFirstLoadings θ β q t h)) (eSum_preserves _) c y ∈
        LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1) := by
    intro x y hy
    obtain ⟨v, rfl⟩ := hy
    exact ⟨_, (cutInputOrderedWindow_action Q Λ θ β N q t h h₁ x.1 x.2.2 x.2.1 hQ v).symm⟩
  have key := iSupIndep_map_of_ker_eq (cutInputOrderedNestedMap Q Λ θ β N q t h p.card c)
    (indMackeyLayerAct F (eSum S (cutInputOrderedFirstLoadings θ β q t h)) (eSum_preserves _) c)
    (cutInputOrderedNestedMap_eq_zero_iff Q Λ θ β N q t h p.card c hQ) hP hA
  exact key

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hQ in
/-- **The window-induced pieces of a nested ordered layer span the image of its
`1_{p,W}`-part.** -/
theorem iSup_cutInputWindowPiece :
    ⨆ x, cutInputWindowPiece Q Λ θ β N q t h h₁ c x =
      (LinearMap.range (indTopAct (Q := S) h₁ F c 1)).map
        (cutInputOrderedNestedMap Q Λ θ β N q t h p.card c) :=
  (Submodule.map_iSup _ _).symm.trans
    (congrArg _ (iSup_range_cutInputWindowLayerMap Q Λ θ β N q t h₁ c hQ))

end Categorification.Stendhal.CupCap
