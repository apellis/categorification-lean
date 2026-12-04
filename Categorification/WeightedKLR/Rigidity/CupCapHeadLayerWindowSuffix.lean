/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.EndCornerIndependent
import Categorification.KLR.CyclotomicSplit
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerStendhalAction
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyOuterSum
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonSpec

/-!
# The window acts on the strands left of its end

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: the window
`ι_s(g)` at a loading `s` changes only the strands left of the end `midPos s + N` of the window,
and right of it it is the idempotent of the strands of `s` right of `midPos s`. Precisely, every
`ι_s(g)` is `ι_{ν,ν'}(Z ⊗ e(t₀))` for some `Z`, with `ν = windowPrefixWt s`,
`ν' = windowSuffixWt s` and `t₀` the common suffix of the window loadings
(`windowAffine_mem_range_concatSuffix`). Unlike `windowConcatElement_eq_windowAffine` this needs
no leading Mackey datum.

Hence the window preserves each suffix-fixed term of the outer Mackey layers of `𝕊(S_+ X)`
(`windowLayerAct_mem_windowOuterPiece`), and the window corner of each outer layer is the
independent sum of the window corners of these terms (`iSupIndep_headLayerMackeyCornerPiece`,
`iSup_headLayerMackeyCornerPiece`).

Webster's proof does not spell this out. No new hypothesis.

## Main definitions

* `KLR.KLRAlgebra.concatSuffix`, `Stendhal.CupCap.windowSuffixLoading`,
  `Stendhal.CupCap.windowOuterPiece`.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open TypeA
open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' ρ : Multiset I}

/-- **Concatenation with a fixed loading of the second block**, `Z ↦ ι_{ν,ν'}(Z ⊗ e(t₀))`. -/
def concatSuffix (h : ν + ν' = ρ) (t₀ : Seq ν') : KLRAlgebra k Q ν →ₗ[k] KLRAlgebra k Q ρ where
  toFun Z := castAlg Q h (concat Q ν ν' (Z ⊗ₜ e t₀))
  map_add' Z Z' := by simp only [TensorProduct.add_tmul, map_add]
  map_smul' c Z := by
    simp only [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply]

theorem concatSuffix_apply (h : ν + ν' = ρ) (t₀ : Seq ν') (Z : KLRAlgebra k Q ν) :
    concatSuffix h t₀ Z = castAlg Q h (concat Q ν ν' (Z ⊗ₜ e t₀)) := rfl

theorem concatSuffix_mul (h : ν + ν' = ρ) (t₀ : Seq ν') (Z Z' : KLRAlgebra k Q ν) :
    concatSuffix h t₀ Z * concatSuffix h t₀ Z' = concatSuffix h t₀ (Z * Z') :=
  (castAlg_concat_tmul_mul_left h (e_mul_self t₀) Z Z').symm

theorem x_mul_concatSuffix (h : ν + ν' = ρ) (t₀ : Seq ν') (b : Fin (Multiset.card ν))
    (Z : KLRAlgebra k Q ν) :
    (x (Fin.cast (congrArg Multiset.card h) (Seq.posL ν' b)) : KLRAlgebra k Q ρ) *
        concatSuffix h t₀ Z = concatSuffix h t₀ (x b * Z) :=
  (castAlg_concat_x_mul_tmul h b Z (e t₀)).symm

theorem ψ_mul_concatSuffix (h : ν + ν' = ρ) (t₀ : Seq ν') {p : ℕ}
    (hp : p + 1 < Multiset.card ν) (Z : KLRAlgebra k Q ν) :
    (ψ p : KLRAlgebra k Q ρ) * concatSuffix h t₀ Z = concatSuffix h t₀ (ψ p * Z) :=
  (castAlg_concat_ψ_mul_tmul h hp Z (e t₀)).symm

/-- **A loading idempotent is the concatenation of the idempotents of its prefix and suffix.** -/
theorem e_eq_concatSuffix (l : Seq ρ) (n : ℕ) (hn : n ≤ Multiset.card ρ)
    (hν : Seq.prefixWt l n hn = ν) (hν' : Seq.suffixWt l n hn = ν') (h : ν + ν' = ρ) :
    (e l : KLRAlgebra k Q ρ) = concatSuffix h (seqCast hν' (Seq.suffixSeq l n hn))
      (e (seqCast hν (Seq.prefixSeq l n hn))) := by
  subst hν hν'
  rw [concatSuffix_apply, concat_e_tmul_e, castAlg_e]
  exact congrArg e (Seq.seqCast_append_prefixSeq_suffixSeq l n hn).symm

end Categorification.KLR.KLRAlgebra

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

section Generic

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

/-- The layers of `𝕊(N)` at two equal cuts. -/
def cutLayerCast {n n' : ℕ} (hn : n = n') (c : ℕ) :
    SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c) ≃ₗ[k]
      SubLayer (cutMackeyFilt Q Λ θ β N n' c) (cutMackeyFiltLower Q Λ θ β N n' c) := by
  subst hn
  exact LinearEquiv.refl k _

variable (hQ : KLRSymm Q)

theorem cutLayerAct_cutLayerCast {n n' : ℕ} (hn : n = n') {z : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (hz' : PreservesMackeyFilt n' (Multiset.card α) z) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerAct hQ hz' c (cutLayerCast Q Λ θ β N hn c y) =
      cutLayerCast Q Λ θ β N hn c (cutLayerAct hQ hz c y) := by
  subst hn
  rfl

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} (c₀ : ℕ) (h : α + δ = ν + ν')

include hQ in
/-- **A concatenation with a fixed suffix loading preserves each suffix-fixed term.** -/
theorem cutLayerAct_concatSuffix_mem_cutOuterPiece (t₀ : Seq ν') (Z : KLRAlgebra k S ν)
    (hz : PreservesMackeyFilt (Multiset.card ν) (Multiset.card α) (concatSuffix h.symm t₀ Z))
    (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀}) (t : Seq (q.val.γ + q.val.δ))
    {y : SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀) (cutMackeyFiltLower Q Λ θ β N ν.card c₀)}
    (hy : y ∈ cutOuterPiece Q Λ θ β N c₀ h q t) :
    cutLayerAct hQ hz c₀ y ∈ cutOuterPiece Q Λ θ β N c₀ h q t :=
  cutLayerAct_concat_mem_cutOuterPiece Q Λ θ β N c₀ h hQ q t Z t₀ hy

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
/-- The action on the layers of `Ind N` of an element of the top parabolic is `indTopAct`. -/
theorem indLayerAct_eq_indTopAct (t : TensorKLR S ν ν')
    (hz : PreservesMackeyFilt (Multiset.card ν) (Multiset.card α)
      (castAlg S h.symm (concat S ν ν' t)))
    (u : SubLayer (indMackeyFilt Q Λ θ β N ν.card c₀) (indMackeyFiltLower Q Λ θ β N ν.card c₀)) :
    (indLayerAct hz c₀ u : IndMackeyLayer S α δ N₀ (Multiset.card ν) c₀) =
      indTopAct (Q := S) h N₀ c₀ t u := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rfl

include hQ in
/-- **A concatenation with a fixed suffix loading lands in the image of the `1_{ν,ν'}`-part.** -/
theorem cutLayerAct_concatSuffix_mem_range (t₀ : Seq ν') (Z : KLRAlgebra k S ν)
    (hz : PreservesMackeyFilt (Multiset.card ν) (Multiset.card α) (concatSuffix h.symm t₀ Z))
    (y : SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀) (cutMackeyFiltLower Q Λ θ β N ν.card c₀)) :
    cutLayerAct hQ hz c₀ y ∈ (LinearMap.range (indTopAct (Q := S) h N₀ c₀ 1)).map
        (cutMackeyLayerMap Q Λ θ β N ν.card c₀) := by
  obtain ⟨u, rfl⟩ := cutMackeyLayerMap_surjective Q Λ θ β N ν.card c₀ y
  have h1 := cutMackeyLayerMap_act (N := N) hQ hz c₀ u
  have h2 := indLayerAct_eq_indTopAct Q Λ θ β N c₀ h (Z ⊗ₜ e t₀) hz u
  have hmem : indTopAct (Q := S) h N₀ c₀ (Z ⊗ₜ e t₀) u ∈
      LinearMap.range (indTopAct (Q := S) h N₀ c₀ 1) :=
    ⟨indTopAct (Q := S) h N₀ c₀ (Z ⊗ₜ e t₀) u,
      (indTopAct_mul (Q := S) h N₀ c₀ 1 (Z ⊗ₜ e t₀) u).trans (by rw [one_mul])⟩
  refine (congrArg (· ∈ (LinearMap.range (indTopAct (Q := S) h N₀ c₀ 1)).map
      (cutMackeyLayerMap Q Λ θ β N ν.card c₀)) h1).mp ?_
  refine (congrArg (fun w => cutMackeyLayerMap Q Λ θ β N ν.card c₀ w ∈
      (LinearMap.range (indTopAct (Q := S) h N₀ c₀ 1)).map
        (cutMackeyLayerMap Q Λ θ β N ν.card c₀)) h2).mpr ?_
  exact Submodule.mem_map_of_mem hmem

end Generic

section Window

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δP" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) (ν₀ + γ))
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "nCut" => midPos j s + Multiset.card (stendhalWeight 2 ν₀)

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

omit [DecidableEq I] in
/-- **Right of the window, all window loadings agree.** -/
theorem windowLoading_apply_of_ge (w w' : Seq (stendhalWeight 2 ν₀))
    (y : Fin (Multiset.card (αP + δP))) (hy : nCut ≤ y.val) :
    (windowLoading j hj θ γ ν₀ s w).1 y = (windowLoading j hj θ γ ν₀ s w').1 y := by
  have hc := card_windowLoading_weight (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)
  have hp := card_plus (I := I) j hj (θ + γ) ν₀
  rw [Multiset.card_map] at hp
  have hy' : y.val < Multiset.card (stendhalWeight (ℓ + 2) ((θ + γ) + ν₀)) := hc ▸ y.2
  have hm : y.val - Multiset.card (stendhalWeight 2 ν₀) <
      Multiset.card (stendhalWeight ℓ (θ + γ)) := by omega
  rw [windowLoading_lbl (hj := hj) s w y ⟨y.val, hy'⟩ rfl,
    windowLoading_lbl (hj := hj) s w' y ⟨y.val, hy'⟩ rfl,
    insertSeq_lbl_ge s (midPos_le j s) _ ⟨_, hm⟩ (by simp only; omega) (by simp only; omega),
    insertSeq_lbl_ge s (midPos_le j s) _ ⟨_, hm⟩ (by simp only; omega) (by simp only; omega)]

variable (j hj θ γ ν₀) in
/-- **The common loading right of the window**, read at the weight `windowSuffixWt s`. -/
def windowSuffixLoading : Seq (windowSuffixWt j hj s) :=
  seqCast (windowSuffixWt_eq (θ := θ) (γ := γ) s (windowSeqWitness ν₀)).symm
    (Seq.suffixSeq (windowLoading j hj θ γ ν₀ s (windowSeqWitness ν₀)) _
      (midPos_add_le_card (hj := hj) s))

omit [DecidableEq I] in
theorem seqCast_suffixSeq_windowLoading (w : Seq (stendhalWeight 2 ν₀)) :
    seqCast (windowSuffixWt_eq (θ := θ) (γ := γ) s w).symm
        (Seq.suffixSeq (windowLoading j hj θ γ ν₀ s w) _ (midPos_add_le_card (hj := hj) s)) =
      windowSuffixLoading j hj θ γ ν₀ s := by
  refine Subtype.ext (funext fun b => ?_)
  rw [windowSuffixLoading, seqCast_apply, seqCast_apply, Seq.suffixSeq_apply,
    Seq.suffixSeq_apply]
  exact windowLoading_apply_of_ge s w _ _ (by simp only; omega)

theorem windowAffine_e_eq_concatSuffix (w : Seq (stendhalWeight 2 ν₀)) :
    windowAffine j hj Q Λ Λc θ γ ν₀ s (e w) =
      concatSuffix (windowPrefixWt_add_windowSuffixWt s).symm (windowSuffixLoading j hj θ γ ν₀ s)
        (e (seqCast (windowPrefixWt_eq (θ := θ) (γ := γ) s w).symm
          (Seq.prefixSeq (windowLoading j hj θ γ ν₀ s w) _ (midPos_add_le_card (hj := hj) s)))) :=
  (windowAffine_e Q Λ Λc s w).trans ((e_eq_concatSuffix _ _ _ _ _ _).trans
    (congrArg (fun t => concatSuffix (windowPrefixWt_add_windowSuffixWt s).symm t _)
      (seqCast_suffixSeq_windowLoading s w)))

/-- **Every window element is a concatenation with the common suffix loading.** -/
theorem windowAffine_mem_range_concatSuffix (g : Rw) :
    windowAffine j hj Q Λ Λc θ γ ν₀ s g ∈ LinearMap.range
      (concatSuffix (Q := Sp) (windowPrefixWt_add_windowSuffixWt s).symm
        (windowSuffixLoading j hj θ γ ν₀ s)) := by
  have hcard := card_windowPrefixWt (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) s
  set f := concatSuffix (Q := Sp) (windowPrefixWt_add_windowSuffixWt (ν₀ := ν₀) s).symm
    (windowSuffixLoading j hj θ γ ν₀ s)
  have he : ∀ w, windowAffine j hj Q Λ Λc θ γ ν₀ s (e w) ∈ LinearMap.range f := fun w =>
    ⟨_, (windowAffine_e_eq_concatSuffix s w).symm⟩
  have h1 : windowAffine j hj Q Λ Λc θ γ ν₀ s 1 ∈ LinearMap.range f := by
    rw [← sum_e, ← windowAffineLinear_apply, map_sum]
    exact Submodule.sum_mem _ fun w _ => he w
  have hmul : ∀ z z', z ∈ LinearMap.range f → z' ∈ LinearMap.range f →
      z * z' ∈ LinearMap.range f := by
    rintro _ _ ⟨Z, rfl⟩ ⟨Z', rfl⟩
    exact ⟨Z * Z', (concatSuffix_mul _ _ Z Z').symm⟩
  have h0 : windowAffine j hj Q Λ Λc θ γ ν₀ s 0 = 0 :=
    (windowAffineLinear j hj Q Λ Λc θ γ ν₀ s).map_zero
  induction g using KLRAlgebra.klr_induction with
  | hadd u v hu hv =>
    rw [← windowAffineLinear_apply, map_add]
    exact add_mem hu hv
  | hmul u v hu hv =>
    rw [windowAffine_mul]
    exact hmul _ _ hu hv
  | hr r =>
    rw [Algebra.algebraMap_eq_smul_one, ← windowAffineLinear_apply, map_smul]
    exact Submodule.smul_mem _ r h1
  | he w => exact he w
  | hx b =>
    rw [windowAffine_x]
    obtain ⟨Z, hZ⟩ := h1
    have hb : midPos j s + b.val < Multiset.card (windowPrefixWt j hj ν₀ s) := by
      have := b.2; omega
    refine ⟨x ⟨_, hb⟩ * Z, ?_⟩
    rw [← hZ, ← x_mul_concatSuffix]
    exact congrArg (fun c => (x c : KLRAlgebra k Sp (αP + δP)) * f Z) (Fin.ext rfl)
  | hψ p =>
    by_cases hp : p + 1 < Multiset.card (stendhalWeight 2 ν₀)
    · rw [windowAffine_ψ s hp]
      obtain ⟨Z, hZ⟩ := h1
      have hb : midPos j s + p + 1 < Multiset.card (windowPrefixWt j hj ν₀ s) := by omega
      exact ⟨ψ (midPos j s + p) * Z, by rw [← hZ, ← ψ_mul_concatSuffix _ _ hb]⟩
    · rw [KLRAlgebra.ψ_eq_zero p (by omega), h0]
      exact zero_mem _

theorem exists_concatSuffix_eq_windowAffine (g : Rw) :
    ∃ Z, concatSuffix (Q := Sp) (windowPrefixWt_add_windowSuffixWt s).symm
      (windowSuffixLoading j hj θ γ ν₀ s) Z = windowAffine j hj Q Λ Λc θ γ ν₀ s g :=
  windowAffine_mem_range_concatSuffix s g

end Window

section WindowLayers

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Lp" => plusBlockLabels Λ Λc j hj
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "nCut" => midPos j s + Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "N" => Multiset.card (stendhalWeight 2 ν₀)

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "OI" c:max => CutOuterIndex (a := j) (b := 2 + (ℓ - j)) θ (ν₀ + γ)
  (windowPrefixWt j hj ν₀ s) (windowSuffixWt j hj s) c

set_option hygiene false in
local notation:max "LC[" c "]" => cutLayerCast Q Lp θ (ν₀ + γ) Bp
  (card_windowPrefixWt (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) s).symm c

set_option hygiene false in
local notation:max "PC[" c ", " p "]" => cutOuterPiece Q Lp θ (ν₀ + γ) Bp c
  (windowPrefixWt_add_windowSuffixWt s) (Sigma.fst p) (Sigma.snd p)

variable (j hj Q Λ Λc θ γ ν₀) in
/-- **The suffix-fixed terms of the outer layer `c`** of `𝕊(S_+ X)` at the end of the window. -/
def windowOuterPiece (c : ℕ) (p : OI c) :
    Submodule k (SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp nCut c)
      (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp nCut c)) :=
  PC[c, p].comap (LC[c]).symm.toLinearMap

theorem iSupIndep_windowOuterPiece (c : ℕ) :
    iSupIndep (windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c) :=
  iSupIndep_comap_symm LC[c]
    (iSupIndep_cutOuterPiece Q Lp θ (ν₀ + γ) Bp c (windowPrefixWt_add_windowSuffixWt s) hQ)

/-- The window acts on the layer `c` at the end of the window as the concatenation
`ι_{ν,ν'}(Z ⊗ e(t₀))` at the cut `|ν|`. -/
theorem windowLayerAct_cutLayerCast (g : Rw) (c : ℕ) (Z : KLRAlgebra k (stendhalQ Q Lp)
      (windowPrefixWt j hj ν₀ s))
    (hZ : concatSuffix (windowPrefixWt_add_windowSuffixWt s).symm
      (windowSuffixLoading j hj θ γ ν₀ s) Z = windowAffine j hj Q Λ Λc θ γ ν₀ s g)
    (y₀ : SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp (windowPrefixWt j hj ν₀ s).card c)
      (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp (windowPrefixWt j hj ν₀ s).card c)) :
    windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c (LC[c] y₀) =
      LC[c] (cutLayerAct hQ
        (preservesMackeyFilt_castAlg_concat (n'' := Multiset.card αP)
          (windowPrefixWt_add_windowSuffixWt s).symm
          (Z ⊗ₜ e (windowSuffixLoading j hj θ γ ν₀ s))) c y₀) := by
  have hzB : PreservesMackeyFilt nCut (Multiset.card αP)
      (concatSuffix (windowPrefixWt_add_windowSuffixWt s).symm
        (windowSuffixLoading j hj θ γ ν₀ s) Z) := by
    rw [hZ]
    exact preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g (Multiset.card αP)
  have e1 := LinearMap.congr_fun (windowLayerAct_eq_cutLayerAct X hQ s g c) (LC[c] y₀)
  have e2 := LinearMap.congr_fun (cutLayerAct_congr Q Lp θ (ν₀ + γ) Bp hQ hZ.symm
    (preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g (Multiset.card αP)) hzB c)
    (LC[c] y₀)
  exact e1.trans (e2.trans (cutLayerAct_cutLayerCast Q Lp θ (ν₀ + γ) Bp hQ _ _ hzB c y₀))

/-- The window, pulled back to the cut `|ν|`. -/
theorem symm_windowLayerAct (g : Rw) (c : ℕ) (Z : KLRAlgebra k (stendhalQ Q Lp)
      (windowPrefixWt j hj ν₀ s))
    (hZ : concatSuffix (windowPrefixWt_add_windowSuffixWt s).symm
      (windowSuffixLoading j hj θ γ ν₀ s) Z = windowAffine j hj Q Λ Λc θ γ ν₀ s g)
    (y : SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp nCut c)
      (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp nCut c)) :
    (LC[c]).symm (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c y) =
      cutLayerAct hQ
        (preservesMackeyFilt_castAlg_concat (n'' := Multiset.card αP)
          (windowPrefixWt_add_windowSuffixWt s).symm
          (Z ⊗ₜ e (windowSuffixLoading j hj θ γ ν₀ s))) c ((LC[c]).symm y) := by
  have e0 := congrArg (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c)
    ((LC[c]).apply_symm_apply y)
  have e1 := windowLayerAct_cutLayerCast (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
    (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s g c Z hZ ((LC[c]).symm y)
  exact (congrArg (LC[c]).symm (e0.symm.trans e1)).trans ((LC[c]).symm_apply_apply _)

/-- **The window preserves each suffix-fixed term.** -/
theorem windowLayerAct_mem_windowOuterPiece (g : Rw) (c : ℕ) (p : OI c)
    {y : SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp nCut c)
      (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp nCut c)}
    (hy : y ∈ windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c p) :
    windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c y ∈
      windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c p := by
  have hex := exists_concatSuffix_eq_windowAffine (j := j) (hj := hj)
    (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) s g
  obtain ⟨Z, hZ⟩ := hex
  have hy0 : (LC[c]).symm y ∈ PC[c, p] := hy
  change (LC[c]).symm (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c y) ∈ PC[c, p]
  refine (congrArg (· ∈ PC[c, p]) (symm_windowLayerAct (j := j) (hj := hj) (Q := Q) (Λ := Λ)
    (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s g c Z hZ y)).mpr ?_
  exact cutLayerAct_concatSuffix_mem_cutOuterPiece Q Lp θ (ν₀ + γ) Bp hQ c
    (windowPrefixWt_add_windowSuffixWt s) _ Z _ p.1 p.2 hy0

/-- **The image of the window lies in the sum of the suffix-fixed terms.** -/
theorem windowLayerAct_mem_iSup_windowOuterPiece (g : Rw) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp nCut c)
      (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp nCut c)) :
    windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c y ∈
      ⨆ p, windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c p := by
  have hex := exists_concatSuffix_eq_windowAffine (j := j) (hj := hj)
    (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) s g
  obtain ⟨Z, hZ⟩ := hex
  refine (congrArg (_ ∈ ·) (iSup_comap_symm LC[c] fun p : OI c => PC[c, p]).symm).mp ?_
  change (LC[c]).symm (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c y) ∈ ⨆ p : OI c, PC[c, p]
  refine (congrArg (· ∈ ⨆ p : OI c, PC[c, p]) (symm_windowLayerAct (j := j) (hj := hj)
    (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s g c Z hZ y)).mpr ?_
  refine (congrArg (_ ∈ ·) (iSup_cutOuterPiece Q Lp θ (ν₀ + γ) Bp c
    (windowPrefixWt_add_windowSuffixWt s) hQ)).mpr ?_
  exact cutLayerAct_concatSuffix_mem_range Q Lp θ (ν₀ + γ) Bp hQ c
    (windowPrefixWt_add_windowSuffixWt s) _ Z _ _

variable (m : ℕ)

variable (j hj Q Λ Λc θ γ ν₀) in
/-- **The window corner of a suffix-fixed term** of the outer Mackey layer `N - m`. -/
def headLayerMackeyCornerPiece (p : OI (N - m)) :
    Submodule (KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀))
      (HeadLayerMackeyCorner j hj Q Λ Λc θ γ ν₀ X hQ s m) :=
  endCornerSub _ _ _ _ (windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s (N - m) p)
    (fun g _ hv => windowLayerAct_mem_windowOuterPiece (j := j) (hj := hj) (Q := Q)
        (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀)
      X hQ s g (N - m) p hv)

/-- **The window corners of the suffix-fixed terms are independent.** -/
theorem iSupIndep_headLayerMackeyCornerPiece :
    iSupIndep (headLayerMackeyCornerPiece j hj Q Λ Λc θ γ ν₀ X hQ s m) :=
  iSupIndep_endCornerSub _ _ _ _ _ _ (iSupIndep_windowOuterPiece (j := j) (hj := hj) (Q := Q)
      (Λ := Λ) (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀)
      X hQ s (N - m))

/-- **The window corners of the suffix-fixed terms span the window corner of the layer.** -/
theorem iSup_headLayerMackeyCornerPiece :
    ⨆ p, headLayerMackeyCornerPiece j hj Q Λ Λc θ γ ν₀ X hQ s m p = ⊤ := by
  refine iSup_endCornerSub_eq_top _ _ _ _ _ _ ?_
    (fun p _ hv => windowLayerAct_mem_windowOuterPiece (j := j) (hj := hj) (Q := Q) (Λ := Λ)
      (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s _ (N - m) p hv)
    (fun v => windowLayerAct_mem_iSup_windowOuterPiece (j := j) (hj := hj) (Q := Q) (Λ := Λ)
      (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s _ (N - m) v)
  exact (map_mul _ _ _).symm.trans (congrArg _ redOrderedKLR_mul_self)

end WindowLayers

end Categorification.Stendhal.CupCap
