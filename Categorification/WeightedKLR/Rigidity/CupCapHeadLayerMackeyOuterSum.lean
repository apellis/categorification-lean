/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.IndependentImages
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCutAction

/-!
# The outer Mackey layer of partial standardization as a sum over suffix-fixed terms

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, consider the
outer Mackey layer of partial standardization `𝕊(N)` at a cut `ν | ν'` of the weight. By
Khovanov–Lauda I, arXiv:0803.4121v2, §2.6, Proposition 2.18, the `1_{ν,ν'}`-part of the layer of
`Ind N` is the direct sum over the Mackey data `q` of the images of `Ξ_q`, and the term of `q` is
the direct sum over the suffix loadings `t` of its suffix-fixed parts (the idempotents `1 ⊗ e(t)`).
The passage to `𝕊(N)` has the kernel of the ordered-loading projector, which preserves each of
these pieces. Hence the images of the suffix-fixed terms (`cutOuterPiece`) are independent in
the layer of `𝕊(N)` (`iSupIndep_cutOuterPiece`) and span the image of the `1_{ν,ν'}`-part
(`iSup_cutOuterPiece`). A diagram `ζ ⊗ e(t₀)` of the top parabolic, with an idempotent on the
second block, preserves each piece (`cutLayerAct_concat_mem_cutOuterPiece`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν ν' a b : Multiset I} (q : MackeyQuad ν ν' a b)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (TensorKLR Q a b) N]

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

/-- The idempotent `1 ⊗ e(t)` on the outer Mackey term. -/
def mackeySuffixProj (t : Seq (q.γ + q.δ)) : MackeyLeftInd Q N q →ₗ[k] MackeyLeftInd Q N q :=
  DistribSMul.toLinearMap k _ ((1 : KLRAlgebra k Q ν) ⊗ₜ castAlg Q q.h₂ (e t) : TensorKLR Q ν ν')

theorem mackeySuffixProj_mul (t t' : Seq (q.γ + q.δ)) (v : MackeyLeftInd Q N q) :
    mackeySuffixProj q N t (mackeySuffixProj q N t' v) =
      ((1 : KLRAlgebra k Q ν) ⊗ₜ castAlg Q q.h₂ (e t * e t') : TensorKLR Q ν ν') • v := by
  change ((1 : KLRAlgebra k Q ν) ⊗ₜ castAlg Q q.h₂ (e t) : TensorKLR Q ν ν') •
    (((1 : KLRAlgebra k Q ν) ⊗ₜ castAlg Q q.h₂ (e t') : TensorKLR Q ν ν') • v) = _
  rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]

theorem range_mackeySuffixProj (t : Seq (q.γ + q.δ)) :
    LinearMap.range (mackeySuffixProj q N t) =
      LinearMap.range (mackeySpectatorFixedInclusion (Q := Q) q N t) := by
  ext v
  rw [mem_range_mackeySpectatorFixedInclusion]
  constructor
  · rintro ⟨w, rfl⟩
    have h := mackeySuffixProj_mul q N t t w
    rw [e_mul_self] at h
    exact h
  · intro hv
    exact ⟨v, hv⟩

theorem iSupIndep_range_mackeySpectatorFixedInclusion :
    iSupIndep fun t : Seq (q.γ + q.δ) =>
      LinearMap.range (mackeySpectatorFixedInclusion (Q := Q) q N t) := by
  simp only [← range_mackeySuffixProj]
  refine iSupIndep_range_of_orthogonal _ (fun t v => ?_) (fun t t' htt' v => ?_)
  · rw [mackeySuffixProj_mul, e_mul_self]; rfl
  · simp [mackeySuffixProj_mul, e_mul_e, htt']

theorem iSup_range_mackeySpectatorFixedInclusion :
    ⨆ t : Seq (q.γ + q.δ), LinearMap.range (mackeySpectatorFixedInclusion (Q := Q) q N t) = ⊤ := by
  simp only [← range_mackeySuffixProj]
  refine iSup_range_of_sum_eq_id _ fun v => ?_
  change ∑ t, ((1 : KLRAlgebra k Q ν) ⊗ₜ castAlg Q q.h₂ (e t) : TensorKLR Q ν ν') • v = v
  rw [← Finset.sum_smul, ← TensorProduct.tmul_sum, ← map_sum, sum_e]
  simp only [map_one]
  exact one_smul (TensorKLR Q ν ν') v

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

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} (c₀ : ℕ) (h : α + δ = ν + ν')

variable (ν ν') in
/-- The suffix-fixed terms of the outer Mackey layer: a Mackey datum with `c₀` strands crossing
the cut, and a loading of its second top block. -/
abbrev CutOuterIndex :=
  Σ q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀}, Seq (q.val.γ + q.val.δ)

set_option hygiene false in
local notation "Y" => SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀)
  (cutMackeyFiltLower Q Λ θ β N ν.card c₀)

/-- The image of a suffix-fixed term in the outer layer of `Ind N`. -/
abbrev cutOuterAffinePiece (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
    (t : Seq (q.val.γ + q.val.δ)) :
    Submodule k (IndMackeyLayer S α δ N₀ (Multiset.card ν) c₀) :=
  (LinearMap.range (mackeySpectatorFixedInclusion (Q := S) q.val N₀ t)).map
    (indMackeyLeftMap (Q := S) h N₀ q.val q.property)

/-- **The image of a suffix-fixed term in the outer layer of `𝕊(N)`.** -/
abbrev cutOuterPiece (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
    (t : Seq (q.val.γ + q.val.δ)) : Submodule k Y :=
  (cutOuterAffinePiece Q Λ θ β N c₀ h q t).map (cutMackeyLayerMap Q Λ θ β N ν.card c₀)

set_option hygiene false in
local notation "QT" => {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀}

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
theorem cutInputOrderedOuterMap_mem_cutOuterPiece (q : QT) (t : Seq (q.val.γ + q.val.δ))
    (v : Ind S q.val.α q.val.β ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)) :
    cutInputOrderedOuterMap Q Λ θ β N q t h v ∈ cutOuterPiece Q Λ θ β N c₀ h q t :=
  ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
theorem exists_of_mem_cutOuterPiece (q : QT) (t : Seq (q.val.γ + q.val.δ)) {y : Y}
    (hy : y ∈ cutOuterPiece Q Λ θ β N c₀ h q t) :
    ∃ v, cutInputOrderedOuterMap Q Λ θ β N q t h v = y := by
  obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩ := hy
  exact ⟨v, rfl⟩

variable (hQ : KLRSymm Q)

include hQ in
theorem iSupIndep_cutOuterAffinePiece :
    iSupIndep fun p : CutOuterIndex θ β ν ν' c₀ => cutOuterAffinePiece Q Λ θ β N c₀ h p.1 p.2 := by
  have hB := @indMackeyLeftMap_iSupIndep _ _ _ _ S ν ν' α δ h N₀ _ _ _ _
    (cutStendhalQ_symm Q Λ hQ) _ shufWord_spec c₀
  have hC (q : QT) : iSupIndep fun t : Seq (q.val.γ + q.val.δ) =>
      cutOuterAffinePiece Q Λ θ β N c₀ h q t := by
    have hinj := @indMackeyLeftMap_injective_of_klrSymm _ _ _ _ S ν ν' α δ h N₀ _ _ _ _
      (cutStendhalQ_symm Q Λ hQ) c₀ q
    have hi : iSupIndep fun t : Seq (q.val.γ + q.val.δ) =>
        LinearMap.range (mackeySpectatorFixedInclusion (Q := S) q.1 N₀ t) :=
      iSupIndep_range_mackeySpectatorFixedInclusion (Q := S) q.1 N₀
    exact LinearMap.iSupIndep_map _ hinj hi
  have hle (q : QT) (t : Seq (q.val.γ + q.val.δ)) : cutOuterAffinePiece Q Λ θ β N c₀ h q t ≤
      LinearMap.range (indMackeyLeftMap (Q := S) h N₀ q.1 q.2) :=
    LinearMap.map_le_range
  exact iSupIndep_sigma_of_le hB hC hle

include hQ in
theorem iSup_cutOuterAffinePiece :
    ⨆ p : CutOuterIndex θ β ν ν' c₀, cutOuterAffinePiece Q Λ θ β N c₀ h p.1 p.2 =
      LinearMap.range (indTopAct (Q := S) h N₀ c₀ 1) := by
  have hC (q : QT) : ⨆ t : Seq (q.val.γ + q.val.δ), cutOuterAffinePiece Q Λ θ β N c₀ h q t =
      LinearMap.range (indMackeyLeftMap (Q := S) h N₀ q.1 q.2) := by
    have hs : ⨆ t : Seq (q.val.γ + q.val.δ),
        LinearMap.range (mackeySpectatorFixedInclusion (Q := S) q.1 N₀ t) = ⊤ :=
      iSup_range_mackeySpectatorFixedInclusion (Q := S) q.1 N₀
    refine (Submodule.map_iSup (indMackeyLeftMap (Q := S) h N₀ q.val q.property)
      fun t => LinearMap.range (mackeySpectatorFixedInclusion (Q := S) q.val N₀ t)).symm.trans ?_
    rw [hs, Submodule.map_top]
  have hR := @iSup_range_indMackeyLeftMap _ _ _ _ S ν ν' α δ h N₀ _ _ _ _
    (cutStendhalQ_symm Q Λ hQ) _ shufWord_spec c₀
  exact (iSup_sigma_eq hC).trans hR

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
/-- The ordered-loading projector preserves each suffix-fixed term. -/
theorem cutExcludedIdem_mem_cutOuterAffinePiece (p : CutOuterIndex θ β ν ν' c₀)
    (x : IndMackeyLayer S α δ N₀ (Multiset.card ν) c₀)
    (hx : x ∈ cutOuterAffinePiece Q Λ θ β N c₀ h p.1 p.2) :
    subLayerAct (cutExcludedIdem Q Λ θ β N)
        (cutExcludedIdem_mem Q Λ θ β N (Multiset.card ν) c₀)
        (cutExcludedIdem_mem_lower Q Λ θ β N (Multiset.card ν) c₀) x ∈
      cutOuterAffinePiece Q Λ θ β N c₀ h p.1 p.2 := by
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hx
  have e1 := cutExcludedIdem_indMackeyLeftMap (N := N) h p.1.1 p.1.2
    (mackeySpectatorFixedInclusion (Q := S) p.1.val N₀ p.2 v)
  have e2 := concatLoadIdem_smul_mackeySpectatorFixedInclusion (Q := S) p.1.val N₀ p.2 h
    (cutOrderedLoadings (a := a) (r := b) θ β) v
  exact (congrArg (· ∈ cutOuterAffinePiece Q Λ θ β N c₀ h p.1 p.2)
    (e1.trans (congrArg (indMackeyLeftMap (Q := S) h N₀ p.1.val p.1.property) e2))).mpr
    (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _))

include hQ in
/-- **The suffix-fixed terms are independent in the outer layer of `𝕊(N)`.** -/
theorem iSupIndep_cutOuterPiece :
    iSupIndep fun p : CutOuterIndex θ β ν ν' c₀ => cutOuterPiece Q Λ θ β N c₀ h p.1 p.2 :=
  iSupIndep_map_of_ker_eq (cutMackeyLayerMap Q Λ θ β N ν.card c₀)
    (subLayerAct (cutExcludedIdem Q Λ θ β N)
      (cutExcludedIdem_mem Q Λ θ β N (Multiset.card ν) c₀)
      (cutExcludedIdem_mem_lower Q Λ θ β N (Multiset.card ν) c₀))
    cutMackeyLayerMap_eq_zero_iff (cutExcludedIdem_mem_cutOuterAffinePiece Q Λ θ β N c₀ h)
    (iSupIndep_cutOuterAffinePiece Q Λ θ β N c₀ h hQ)

include hQ in
/-- **The suffix-fixed terms span the image of the `1_{ν,ν'}`-part.** -/
theorem iSup_cutOuterPiece :
    ⨆ p : CutOuterIndex θ β ν ν' c₀, cutOuterPiece Q Λ θ β N c₀ h p.1 p.2 =
      (LinearMap.range (indTopAct (Q := S) h N₀ c₀ 1)).map
        (cutMackeyLayerMap Q Λ θ β N ν.card c₀) :=
  (Submodule.map_iSup _ _).symm.trans
    (congrArg (Submodule.map _) (iSup_cutOuterAffinePiece Q Λ θ β N c₀ h hQ))

/-- The action on the layer of `𝕊(N)` of a product of elements preserving the filtration. -/
theorem cutLayerAct_mul {n : ℕ} {z z' : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (hz' : PreservesMackeyFilt n (Multiset.card α) z')
    (hzz' : PreservesMackeyFilt n (Multiset.card α) (z * z')) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerAct hQ hz c (cutLayerAct hQ hz' c y) = cutLayerAct hQ hzz' c y := by
  induction y using Submodule.Quotient.induction_on with
  | H v =>
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change cutStandardAction Q Λ θ β N hQ (affineToTensor Q Λ θ β z)
      (cutStandardAction Q Λ θ β N hQ (affineToTensor Q Λ θ β z') v.1) =
    cutStandardAction Q Λ θ β N hQ (affineToTensor Q Λ θ β (z * z')) v.1
  rw [map_mul, map_mul, Module.End.mul_apply]

/-- The action on the layer of `𝕊(N)` depends only on the element. -/
theorem cutLayerAct_congr {n : ℕ} {z z' : KLRAlgebra k S (α + δ)} (hzz : z = z')
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (hz' : PreservesMackeyFilt n (Multiset.card α) z') (c : ℕ) :
    cutLayerAct (N := N) hQ hz c = cutLayerAct hQ hz' c := by
  subst hzz
  rfl

/-- An element acting by zero acts by zero on the layer of `𝕊(N)`. -/
theorem cutLayerAct_eq_zero {n : ℕ} {z : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z) (hz0 : z = 0) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerAct hQ hz c y = 0 := by
  subst hz0
  induction y using Submodule.Quotient.induction_on with
  | H v =>
  refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
  change cutStandardAction Q Λ θ β N hQ (affineToTensor Q Λ θ β 0) v.1 = 0
  rw [map_zero, map_zero, LinearMap.zero_apply]

/-- A top diagram `ζ ⊗ e(t₀)` acts on a suffix-fixed term through its first factor when `t₀` is
the fixed suffix, and by zero otherwise. -/
theorem cutLayerAct_concat_cutInputOrderedOuterMap (q : QT) (t : Seq (q.val.γ + q.val.δ))
    (ζ : KLRAlgebra k S ν) (t₀ : Seq ν')
    (v : Ind S q.val.α q.val.β ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)) :
    cutLayerAct hQ (preservesMackeyFilt_castAlg_concat h.symm (ζ ⊗ₜ e t₀ : TensorKLR S ν ν')) c₀
        (cutInputOrderedOuterMap Q Λ θ β N q t h v) =
      if t₀ = seqCast q.val.h₂ t then
        cutInputOrderedOuterMap Q Λ θ β N q t h ((castAlg S q.val.h₁).symm ζ • v)
      else 0 := by
  have hf : cutInputOrderedOuterMap Q Λ θ β N q t h v =
      cutInputOrderedFirstAct Q Λ θ β N q t h hQ 1 (cutInputOrderedOuterMap Q Λ θ β N q t h v) :=
    (congrArg (cutInputOrderedOuterMap Q Λ θ β N q t h)
      (one_smul (KLRAlgebra k S (q.val.α + q.val.β)) v)).symm.trans
      (cutInputOrderedOuterMap_smul Q Λ θ β N q t h hQ 1 v)
  have hprod := preservesMackeyFilt_castAlg_concat (n'' := Multiset.card α) h.symm
    ((ζ ⊗ₜ e t₀ : TensorKLR S ν ν') * (castAlg S q.val.h₁ 1 ⊗ₜ castAlg S q.val.h₂ (e t)))
  have hmul := cutLayerAct_mul Q Λ θ β N hQ
    (preservesMackeyFilt_castAlg_concat h.symm (ζ ⊗ₜ e t₀ : TensorKLR S ν ν'))
    (preservesMackeyFilt_castAlg_concat h.symm
      (castAlg S q.val.h₁ 1 ⊗ₜ castAlg S q.val.h₂ (e t) : TensorKLR S ν ν'))
    (by rw [← map_mul, ← concat_mul]; exact hprod) c₀ (cutInputOrderedOuterMap Q Λ θ β N q t h v)
  refine ((congrArg (cutLayerAct hQ _ c₀) hf).trans hmul).trans ?_
  have hc : castAlg S q.val.h₂ (e t) = e (seqCast q.val.h₂ t) := castAlg_e _ _
  split_ifs with ht
  · refine Eq.trans ?_ (cutInputOrderedOuterMap_smul Q Λ θ β N q t h hQ _ v).symm
    refine LinearMap.congr_fun (cutLayerAct_congr Q Λ θ β N hQ ?_ _
      (preservesMackeyFilt_castAlg_concat h.symm (castAlg S q.val.h₁ ((castAlg S q.val.h₁).symm ζ)
        ⊗ₜ castAlg S q.val.h₂ (e t) : TensorKLR S ν ν')) c₀) _
    rw [← map_mul, ← concat_mul, Algebra.TensorProduct.tmul_mul_tmul, map_one, mul_one, hc, ht,
      e_mul_self, AlgEquiv.apply_symm_apply]
  · have h0 : ((ζ ⊗ₜ e t₀ : TensorKLR S ν ν') *
        (castAlg S q.val.h₁ 1 ⊗ₜ castAlg S q.val.h₂ (e t))) = 0 := by
      rw [hc, Algebra.TensorProduct.tmul_mul_tmul, e_mul_e]
      simp [ht]
    exact cutLayerAct_eq_zero Q Λ θ β N hQ _
      (by rw [← map_mul, ← concat_mul, h0, map_zero, map_zero]) c₀ _

include hQ in
/-- **A top diagram `ζ ⊗ e(t₀)` preserves each suffix-fixed term.** -/
theorem cutLayerAct_concat_mem_cutOuterPiece (q : QT) (t : Seq (q.val.γ + q.val.δ))
    (ζ : KLRAlgebra k S ν) (t₀ : Seq ν') {y : Y} (hy : y ∈ cutOuterPiece Q Λ θ β N c₀ h q t) :
    cutLayerAct hQ (preservesMackeyFilt_castAlg_concat h.symm (ζ ⊗ₜ e t₀ : TensorKLR S ν ν')) c₀
      y ∈ cutOuterPiece Q Λ θ β N c₀ h q t := by
  obtain ⟨v, rfl⟩ := exists_of_mem_cutOuterPiece Q Λ θ β N c₀ h q t hy
  rw [cutLayerAct_concat_cutInputOrderedOuterMap Q Λ θ β N c₀ h hQ]
  split_ifs
  · exact cutInputOrderedOuterMap_mem_cutOuterPiece Q Λ θ β N c₀ h q t _
  · exact zero_mem _

end Categorification.Stendhal.CupCap
