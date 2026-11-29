/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedKCutPhi
import Categorification.WeightedKLR.Rigidity.CupCapLemma719KPhiPsi
import Categorification.WeightedKLR.Rigidity.GradedSingStd

/-!
# Lemma 7.19 (K) at the cut as a graded isomorphism

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, Lemma 7.19
(K), `K S(Z) ≅ S_+(Z ⊠ L)`, at the cut, with the gradings of §5 and §7.3.

The three blocks `λ_1…λ_j; μ μ*; λ_{j+1}…λ_ℓ` of `λ⁺` carry the gradings restricted from the
grading of red and black strands, which are those of the blocks of `λ` and of `T^{μ μ*}`
(`redSubfamilyGrading_stendhalGradingDatum`, `plusHead_relabel_mem`, `plusMid_relabel_mem`,
`plusTail_relabel_mem`). So the three blocks act on `Y ⊠ L'` by graded maps when `Y` and `L'`
are graded modules (`plusInput_tmul_smul_mem`), and the grading of `S_+(Y ⊠ L')` is a grading
(`kCutSourceDecomposition`). The comparison map `Φ` lowers degrees by `s`
(`kCutPhi_mem_kCutTargetGrading`), so the isomorphism `kCutPhiEquiv` is a graded isomorphism
onto the left side translated by `s` (`kCutPhiGradedEquiv`).

The grading of the cap coefficients `CapCoef L'` may be taken to be that of `L'`
(`capCoefGrading`); it satisfies the hypothesis `IsGradedCoeff` of the grading of `K^{λ⁺}_λ`
for symmetric crossing degrees (`isGradedCoeff_capCoefGrading`), and then the compatibility
hypothesis of `kCutPhiGradedEquiv` holds by definition (`kCutPhiGradedEquivOfCoef`). The
crossing degrees of the homogeneous Rouquier grading are symmetric
(`IsRouquierQ.gradingDatum_degΨ_comm`).

## Main definitions

* `Stendhal.CupCap.kCutSourceDecomposition`, `Stendhal.CupCap.kCutPhiGradedEquiv`,
  `Stendhal.CupCap.capCoefGrading`, `Stendhal.CupCap.kCutPhiGradedEquivOfCoef`.

## Main results

* `Stendhal.CupCap.isGradedCoeff_capCoefGrading`.
* `KLR.IsRouquierQ.gradingDatum_degΨ_comm`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.KLR.IsRouquierQ

variable {I : Type*} {k : Type*} [CommRing k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- **The crossing degrees of the homogeneous Rouquier grading are symmetric**:
`deg ψ_{ij} = -(i · j) = -(j · i)`. -/
theorem gradingDatum_degΨ_comm (hQ : IsRouquierQ C Q) (a b : I) :
    hQ.gradingDatum.degΨ a b = hQ.gradingDatum.degΨ b a := by
  rw [gradingDatum_degΨ, gradingDatum_degΨ, C.symm a b]

end Categorification.KLR.IsRouquierQ

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra Categorification.Graded DirectSum MulOpposite
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} (j : ℕ) (hj : j ≤ ℓ)
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) (Λc : Fin 2 → I →₀ ℕ)
  (θ γ ν₀ : Multiset I)
  (Y : Type) [AddCommGroup Y] [Module k Y]
  [Module (cutFactorAlgebra Q (cutLabels j hj Λ) θ γ) Y]
  [IsScalarTower k (cutFactorAlgebra Q (cutLabels j hj Λ) θ γ) Y] (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']
  (G : KLR.GradingDatum Q) (d : I → ℤ) (hd : ∀ i, G.degX i = 2 * d i)
  (ℒ : ℤ → AddSubgroup (CapCoef Q Λc ν₀ L')) [Decomposition ℒ]
  (hbal : CapBalanced Λc ν₀ G d) (hℒ : IsGradedCoeff (Λc := Λc) (ν₀ := ν₀) G d hd ℒ)
  (𝒴 : ℤ → Submodule k Y) (ℒk : ℤ → Submodule k L')

set_option hygiene false in
local notation "Gpb" => stendhalGradingDatum (plusBlockLabels Λ Λc j hj) G d hd
set_option hygiene false in
local notation "KSrc" => KCutSource j hj Q Λ Λc θ γ ν₀ Y hQ L'
set_option hygiene false in
local notation "Pin" => PlusInput Q Λ Λc j hj θ ν₀ γ (MidSpect (k := k) Y L')

/-! ### Restricted gradings of the blocks of `λ⁺` -/

section Restrict

variable {I' : Type} [DecidableEq I'] {k' : Type} [Field k']
  {Q' : I' → I' → MvPolynomial (Fin 2) k'}

/-- Relabelling the red strands along equal labels preserves degrees. -/
theorem relabelTensorProductAlgebra_mem_grade {n : ℕ} {Λ₁ Λ₂ : Fin n → I' →₀ ℕ} (h : Λ₁ = Λ₂)
    (G' : KLR.GradingDatum Q') (d' : I' → ℤ) (hd' : ∀ i, G'.degX i = 2 * d' i)
    {ν : Multiset I'} {e : ℤ} {z : TensorProductAlgebra k' Q' Λ₁ ν}
    (hz : z ∈ tensorProductGrade (stendhalGradingDatum Λ₁ G' d' hd') ν e) :
    relabelTensorProductAlgebra Q' h ν z ∈
      tensorProductGrade (stendhalGradingDatum Λ₂ G' d' hd') ν e := by
  subst h
  exact hz

end Restrict

set_option hygiene false in
local notation "Gc" => stendhalGradingDatum (cutLabels j hj Λ) G d hd
set_option hygiene false in
local notation "pbl" => plusBlockLabels Λ Λc j hj

/-- The first block of `λ⁺` carries the grading of the first block of `λ`. -/
theorem plusHead_relabel_mem {i : ℤ} {t : blocksHeadAlgebra Q (pbl) θ}
    (ht : t ∈ tensorProductGrade (cutPrefixGrading (pbl) (Gpb)) θ i) :
    relabelTensorProductAlgebra Q (plusBlockLabels_head Λ Λc j hj) θ t ∈
      tensorProductGrade (cutPrefixGrading (cutLabels j hj Λ) (Gc)) θ i :=
  tensorProductGrade_mem_of_eq
    (redSubfamilyGrading_stendhalGradingDatum (cutLabels j hj Λ) _ _ G d hd).symm
    (relabelTensorProductAlgebra_mem_grade (plusBlockLabels_head Λ Λc j hj) G d hd
      (tensorProductGrade_mem_of_eq
        (redSubfamilyGrading_stendhalGradingDatum (pbl) _ _ G d hd) ht))

omit [DecidableEq I] in
/-- The grading of the last two blocks of `λ⁺`, restricted to the middle block. -/
theorem plusMidGrading_eq :
    cutPrefixGrading (blocksTailLabels (pbl)) (cutSuffixGrading (pbl) (Gpb)) =
      stendhalGradingDatum (blocksTailLabels (pbl) ∘ Fin.castAdd (ℓ - j)) G d hd := by
  rw [show cutSuffixGrading (pbl) (Gpb) = stendhalGradingDatum (pbl ∘ Fin.natAdd j) G d hd from
    redSubfamilyGrading_stendhalGradingDatum _ _ _ G d hd]
  exact redSubfamilyGrading_stendhalGradingDatum _ _ _ G d hd

omit [DecidableEq I] in
/-- The grading of the last two blocks of `λ⁺`, restricted to the last block. -/
theorem plusTailGrading_eq :
    cutSuffixGrading (blocksTailLabels (pbl)) (cutSuffixGrading (pbl) (Gpb)) =
      stendhalGradingDatum (blocksTailLabels (pbl) ∘ Fin.natAdd 2) G d hd := by
  rw [show cutSuffixGrading (pbl) (Gpb) = stendhalGradingDatum (pbl ∘ Fin.natAdd j) G d hd from
    redSubfamilyGrading_stendhalGradingDatum _ _ _ G d hd]
  exact redSubfamilyGrading_stendhalGradingDatum _ _ _ G d hd

/-- The middle block of `λ⁺` carries the grading of `T^{μ μ*}`. -/
theorem plusMid_relabel_mem {i : ℤ} {b : TensorProductAlgebra k Q (blocksTailLabels (pbl) ∘
    Fin.castAdd (ℓ - j)) ν₀}
    (hb : b ∈ tensorProductGrade (cutPrefixGrading (blocksTailLabels (pbl))
      (cutSuffixGrading (pbl) (Gpb))) ν₀ i) :
    relabelTensorProductAlgebra Q (plusBlockLabels_cup Λ Λc j hj) ν₀ b ∈
      tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀ i :=
  relabelTensorProductAlgebra_mem_grade (plusBlockLabels_cup Λ Λc j hj) G d hd
    (tensorProductGrade_mem_of_eq (plusMidGrading_eq j hj Q Λ Λc G d hd) hb)

/-- The last block of `λ⁺` carries the grading of the last block of `λ`. -/
theorem plusTail_relabel_mem {i : ℤ} {c : TensorProductAlgebra k Q (blocksTailLabels (pbl) ∘
    Fin.natAdd 2) γ}
    (hc : c ∈ tensorProductGrade (cutSuffixGrading (blocksTailLabels (pbl))
      (cutSuffixGrading (pbl) (Gpb))) γ i) :
    relabelTensorProductAlgebra Q (plusBlockLabels_tail Λ Λc j hj) γ c ∈
      tensorProductGrade (cutSuffixGrading (cutLabels j hj Λ) (Gc)) γ i :=
  tensorProductGrade_mem_of_eq
    (redSubfamilyGrading_stendhalGradingDatum (cutLabels j hj Λ) _ _ G d hd).symm
    (relabelTensorProductAlgebra_mem_grade (plusBlockLabels_tail Λ Λc j hj) G d hd
      (tensorProductGrade_mem_of_eq (plusTailGrading_eq j hj Q Λ Λc G d hd) hc))

/-! ### The grading of `Y ⊠ L'` is compatible with the three blocks -/

section Input

variable [h𝒴 : SetLike.GradedSMul (tensorGrading
    (tensorProductGrade (cutPrefixGrading (cutLabels j hj Λ) (Gc)) θ)
    (tensorProductGrade (cutSuffixGrading (cutLabels j hj Λ) (Gc)) γ)) 𝒴]
  [hℒkS : SetLike.GradedSMul (tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀) ℒk]

set_option hygiene false in
local notation "D₃" => blocksFactorAlgebra Q (pbl) θ ν₀ γ

/-- **Pure tensors of the three blocks act on `Y ⊠ L'` by graded maps.** -/
theorem plusInput_tmul_smul_mem {i₁ i₂ i₃ e : ℤ} {a : blocksHeadAlgebra Q (pbl) θ}
    {b : TensorProductAlgebra k Q (blocksTailLabels (pbl) ∘ Fin.castAdd (ℓ - j)) ν₀}
    {c : TensorProductAlgebra k Q (blocksTailLabels (pbl) ∘ Fin.natAdd 2) γ}
    (ha : a ∈ tensorProductGrade (cutPrefixGrading (pbl) (Gpb)) θ i₁)
    (hb : b ∈ tensorProductGrade (cutPrefixGrading (blocksTailLabels (pbl))
      (cutSuffixGrading (pbl) (Gpb))) ν₀ i₂)
    (hc : c ∈ tensorProductGrade (cutSuffixGrading (blocksTailLabels (pbl))
      (cutSuffixGrading (pbl) (Gpb))) γ i₃)
    {n : Pin} (hn : n ∈ kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk e) {D : ℤ}
    (hD : i₁ + i₂ + i₃ + e = D) :
    ((a ⊗ₜ[k] (b ⊗ₜ[k] c) : D₃) • n : Pin) ∈ kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk D := by
  subst hD
  refine tensorGrading_map_mem 𝒴 ℒk (fun e' => tensorGrading 𝒴 ℒk (i₁ + i₂ + i₃ + e'))
    (midSpectRep (k := k) Y L' (plusFactorEquiv Q Λ Λc j hj θ ν₀ γ (a ⊗ₜ[k] (b ⊗ₜ[k] c))))
    (fun ey ev y v hy hv => ?_) hn
  rw [show midSpectRep (k := k) Y L' (plusFactorEquiv Q Λ Λc j hj θ ν₀ γ (a ⊗ₜ[k] (b ⊗ₜ[k] c)))
      (y ⊗ₜ[k] v) = ((relabelTensorProductAlgebra Q (plusBlockLabels_head Λ Λc j hj) θ a ⊗ₜ[k]
          relabelTensorProductAlgebra Q (plusBlockLabels_tail Λ Λc j hj) γ c :
            cutFactorAlgebra Q (cutLabels j hj Λ) θ γ) • y) ⊗ₜ[k]
        (relabelTensorProductAlgebra Q (plusBlockLabels_cup Λ Λc j hj) ν₀ b • v) from
    midSpectRep_tmul Y L' _ _ _ y v]
  have hy' := h𝒴.smul_mem (tmul_mem_tensorGrading (plusHead_relabel_mem j hj Q Λ Λc θ G d hd ha)
    (plusTail_relabel_mem j hj Q Λ Λc γ G d hd hc)) hy
  have hv' := hℒkS.smul_mem (plusMid_relabel_mem j hj Q Λ Λc ν₀ G d hd hb) hv
  exact mem_of_degree_eq (tensorGrading 𝒴 ℒk) (by simp only [vadd_eq_add]; ring)
    (tmul_mem_tensorGrading hy' hv')

/-- The first block of `λ⁺` acts on `Y ⊠ L'` by graded maps. -/
theorem plusInput_head_smul_mem {i e : ℤ} {t : blocksHeadAlgebra Q (pbl) θ}
    (ht : t ∈ tensorProductGrade (cutPrefixGrading (pbl) (Gpb)) θ i) {n : Pin}
    (hn : n ∈ kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk e) :
    ((t ⊗ₜ[k] (1 : cutFactorAlgebra Q (blocksTailLabels (pbl)) ν₀ γ) : D₃) • n : Pin) ∈
      kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk (i + e) := by
  rw [Algebra.TensorProduct.one_def]
  exact plusInput_tmul_smul_mem j hj Q Λ Λc θ γ ν₀ Y L' G d hd 𝒴 ℒk ht
    (SetLike.GradedOne.one_mem (A := tensorProductGrade _ ν₀))
    (SetLike.GradedOne.one_mem (A := tensorProductGrade _ γ)) hn (by ring)

/-- The last two blocks of `λ⁺` act on `Y ⊠ L'` by graded maps. -/
theorem plusInput_tail_smul_mem {i e : ℤ} {x : cutFactorAlgebra Q (blocksTailLabels (pbl)) ν₀ γ}
    (hx : x ∈ tensorGrading (tensorProductGrade (cutPrefixGrading (blocksTailLabels (pbl))
      (cutSuffixGrading (pbl) (Gpb))) ν₀) (tensorProductGrade (cutSuffixGrading
        (blocksTailLabels (pbl)) (cutSuffixGrading (pbl) (Gpb))) γ) i) {n : Pin}
    (hn : n ∈ kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk e) :
    (((1 : blocksHeadAlgebra Q (pbl) θ) ⊗ₜ[k] x : D₃) • n : Pin) ∈
      kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk (i + e) := by
  refine tensorGrading_map_mem _ _
    (fun i' => kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk (i' + e))
    { toFun := fun x => (((1 : blocksHeadAlgebra Q (pbl) θ) ⊗ₜ[k] x : D₃) • n : Pin)
      map_add' := fun x y => by
        rw [TensorProduct.tmul_add]
        exact add_smul (R := D₃) _ _ _
      map_smul' := fun c x => by
        rw [TensorProduct.tmul_smul, RingHom.id_apply]
        exact smul_assoc (M := k) (N := D₃) (α := Pin) c _ _ }
    (fun i₂ i₃ b c hb hc => ?_) hx
  exact plusInput_tmul_smul_mem j hj Q Λ Λc θ γ ν₀ Y L' G d hd 𝒴 ℒk
    (SetLike.GradedOne.one_mem (A := tensorProductGrade _ θ)) hb hc hn (by ring)

variable [Decomposition 𝒴] [Decomposition ℒk]

/-- The tensor product grading of `Y ⊠ L'` is a grading. -/
@[instance_reducible] def kCutInputDecomposition :
    Decomposition (kCutInputGrading j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk) :=
  let h := tensorDecomposition 𝒴 ℒk
  ⟨h.decompose', h.left_inv, h.right_inv⟩

/-- **The grading of the right side `S_+(Y ⊠ L')` of (K) at the cut is a grading.** -/
@[instance_reducible] noncomputable def kCutSourceDecomposition :
    Decomposition (kCutSourceGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk) :=
  letI := kCutInputDecomposition j hj Q Λ Λc θ γ ν₀ Y L' 𝒴 ℒk
  blocksStdDecomposition (pbl) (Gpb) θ ν₀ γ hQ
    (fun _ _ _ _ ht hn => plusInput_head_smul_mem j hj Q Λ Λc θ γ ν₀ Y L' G d hd 𝒴 ℒk ht hn)
    (fun _ _ _ _ hx hn => plusInput_tail_smul_mem j hj Q Λ Λc θ γ ν₀ Y L' G d hd 𝒴 ℒk hx hn)

end Input

/-! ### The grading of the cap coefficients induced by a grading of `L'` -/

section CapCoef

/-- **The grading of the cap coefficients `CapCoef L'` induced by a grading of `L'`**: the same
subgroups of the underlying group. -/
def capCoefGrading (b : ℤ) : AddSubgroup (CapCoef Q Λc ν₀ L') := (ℒk b).toAddSubgroup

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
theorem toCapCoef_mem_capCoefGrading {b : ℤ} {v : L'} (hv : v ∈ ℒk b) :
    toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v ∈ capCoefGrading Q Λc ν₀ L' ℒk b := hv

/-- The induced grading of the cap coefficients is a grading. -/
@[instance_reducible] def capCoefGradingDecomposition [h : Decomposition ℒk] :
    Decomposition (capCoefGrading Q Λc ν₀ L' ℒk) :=
  ⟨h.decompose', h.left_inv, h.right_inv⟩

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
/-- **A graded left `T^{μ μ*}`-module gives graded cap coefficients**: the induced grading of
`CapCoef L'` is a grading of right `T̃^{μ μ*}`-modules, for symmetric crossing degrees (the
coefficients are acted on through the horizontal reflection). -/
theorem isGradedCoeff_capCoefGrading (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)
    [hℒkS : SetLike.GradedSMul (tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀) ℒk] :
    IsGradedCoeff (Λc := Λc) (ν₀ := ν₀) G d hd (capCoefGrading Q Λc ν₀ L' ℒk) := by
  intro r p x hx v hv
  have h1 : TensorProductAlgebra.mk Q Λc ν₀ x ∈
      tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀ r :=
    Graded.mem_map_of_mem _ _ hx
  have h2 := tensorFlip_mem_grade _ (stendhalGradingDatum_degΨ_symm_of_symm Λc G d hd hΨ) h1
  have h3 := hℒkS.smul_mem h2 (show (v : L') ∈ ℒk p from hv)
  exact mem_of_degree_eq ℒk (add_comm r p) h3

end CapCoef

/-! ### The graded isomorphism of (K) at the cut -/

section Equiv

variable [h𝒴 : SetLike.GradedSMul (tensorGrading
    (tensorProductGrade (cutPrefixGrading (cutLabels j hj Λ) (Gc)) θ)
    (tensorProductGrade (cutSuffixGrading (cutLabels j hj Λ) (Gc)) γ)) 𝒴]
  [hℒkS : SetLike.GradedSMul (tensorProductGrade (stendhalGradingDatum Λc G d hd) ν₀) ℒk]
  [Decomposition 𝒴] [Decomposition ℒk]

set_option hygiene false in
local notation "Lc" => CapCoef Q Λc ν₀ L'

variable {hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : Lc), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0}
  (hR : MidKLRRel j hj Q Λ Λc (θ + γ) ν₀ Lc hL)
  (hP : PullOff k Q Λc ν₀ Lc) (hPL : PullOffLeft k Q Λc ν₀ Lc)
  (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))

/-- **Webster, arXiv:1309.3796v3, Lemma 7.19 (K) at the cut, graded**: the isomorphism
`Φ : S_+(Y ⊠ L') ≅ K^σ ⊗_{T^λ} S_cut(Y)` (`kCutPhiEquiv`) is an isomorphism of graded
`k`-modules onto the left side translated by `s`, i.e. with degree `e` part the degree `e - s`
part of `kCutTargetGrading`. Hypotheses besides those of `kCutPhiEquiv`: symmetric crossing
degrees `hΨ`, and the grading `ℒ` of the cap coefficients restricts that of `L'` (`hℒk`). -/
noncomputable def kCutPhiGradedEquiv (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)
    (hℒk : ∀ ⦃b : ℤ⦄ ⦃v : L'⦄, v ∈ ℒk b → toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v ∈ ℒ b) :
    letI := kCutSourceDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk
    letI := kCutTargetDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
    kCutSourceGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk ≃ᵍ[k]
      shift (kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ) s :=
  letI := kCutSourceDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk
  letI := kCutTargetDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ
  GradedEquiv.ofPreserves (kCutPhiEquiv Y hQ hR hP hPL hκ) fun e _ hu =>
    mem_of_degree_eq (kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 s hΨ)
      (sub_eq_add_neg e s).symm
      (kCutPhi_mem_kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 ℒk s hΨ hℒk hu)

theorem kCutPhiGradedEquiv_apply (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)
    (hℒk : ∀ ⦃b : ℤ⦄ ⦃v : L'⦄, v ∈ ℒk b → toCapCoef (Q := Q) (Λc := Λc) (ν₀ := ν₀) v ∈ ℒ b)
    (u : KSrc) :
    kCutPhiGradedEquiv j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd ℒ hbal hℒ 𝒴 ℒk hR hP hPL hκ s hΨ hℒk u =
      kCutPhi j hj Q Λ Λc θ γ ν₀ Y hQ L' u := rfl

/-- **Lemma 7.19 (K) at the cut, graded, with the cap coefficients graded by `L'`**
(Webster, arXiv:1309.3796v3): `kCutPhiGradedEquiv` for the grading `capCoefGrading` of the
cap coefficients induced by the grading of `L'`. Hypotheses besides those of `kCutPhiEquiv`:
symmetric crossing degrees `hΨ` (`IsRouquierQ.gradingDatum_degΨ_comm` for the homogeneous
Rouquier grading). -/
noncomputable def kCutPhiGradedEquivOfCoef (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a) :
    letI := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
    letI := kCutSourceDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk
    letI := kCutTargetDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd
      (capCoefGrading Q Λc ν₀ L' ℒk) hbal (isGradedCoeff_capCoefGrading Q Λc ν₀ L' G d hd ℒk hΨ)
      𝒴 s hΨ
    kCutSourceGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk ≃ᵍ[k]
      shift (kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd (capCoefGrading Q Λc ν₀ L' ℒk)
        hbal (isGradedCoeff_capCoefGrading Q Λc ν₀ L' G d hd ℒk hΨ) 𝒴 s hΨ) s :=
  letI := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
  kCutPhiGradedEquiv j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd (capCoefGrading Q Λc ν₀ L' ℒk) hbal
    (isGradedCoeff_capCoefGrading Q Λc ν₀ L' G d hd ℒk hΨ) 𝒴 ℒk hR hP hPL hκ s hΨ
    (fun _ _ hv => hv)

include hR hP hPL hκ in
/-- **Graded dimensions in Lemma 7.19 (K) at the cut** (Webster, arXiv:1309.3796v3): for a
finite-dimensional left side, `gdim S_+(Y ⊠ L') = q^s gdim (K^σ ⊗_{T^λ} S_cut(Y))`, the cap
coefficients graded by `L'`. -/
theorem gdimPoly_kCutSource (s : ℤ) (hΨ : ∀ a b, G.degΨ a b = G.degΨ b a)
    [FiniteDimensional k (KCutTarget j hj Q Λ Λc θ γ ν₀ Y hQ L')] :
    letI := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
    letI := kCutTargetDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd
      (capCoefGrading Q Λc ν₀ L' ℒk) hbal (isGradedCoeff_capCoefGrading Q Λc ν₀ L' G d hd ℒk hΨ)
      𝒴 s hΨ
    gdimPoly (kCutSourceGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd 𝒴 ℒk) =
      LaurentPolynomial.T s * gdimPoly (kCutTargetGrading j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd
        (capCoefGrading Q Λc ν₀ L' ℒk) hbal
        (isGradedCoeff_capCoefGrading Q Λc ν₀ L' G d hd ℒk hΨ) 𝒴 s hΨ) := by
  let _ := capCoefGradingDecomposition Q Λc ν₀ L' ℒk
  let _ := kCutTargetDecomposition j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd
    (capCoefGrading Q Λc ν₀ L' ℒk) hbal (isGradedCoeff_capCoefGrading Q Λc ν₀ L' G d hd ℒk hΨ)
    𝒴 s hΨ
  rw [gdimPoly_congr (kCutPhiGradedEquivOfCoef j hj Q Λ Λc θ γ ν₀ Y hQ L' G d hd hbal 𝒴 ℒk
    hR hP hPL hκ s hΨ), gdimPoly_shift]

end Equiv

end Categorification.Stendhal.CupCap
