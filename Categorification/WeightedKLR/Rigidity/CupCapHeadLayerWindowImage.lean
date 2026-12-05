/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerWindowInductionStendhal
import Categorification.WeightedKLR.RedStrands.BlackLeftOrderedQuotient
import Categorification.Algebra.RightOrthogonalKerKilled

/-!
# Ordered images of window-induced modules

In the head-strand layers of the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of
Lemma 7.19, each inner Mackey term is the image of a module induced from a nonempty black block
and the window, by a map that is linear along the Stendhal quotient and whose kernel is the kernel
of the projector to red-ordered loadings. Such an image is the induced module of the quotient of
the coefficients by the kernel of the ordered projector of the window factor
(`indMapRight_mkQ_eq_zero_iff_redOrdered`), so all Ext groups from the cap coefficients to it
vanish (`allExtVanish_of_windowInd_image`).
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA
open scoped TensorProduct

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {Λc : Fin 2 → I →₀ ℕ} {γ η : Multiset I}

set_option hygiene false in
local notation "S" => stendhalQ Q Λc
set_option hygiene false in
local notation "νb" => Multiset.map (Sum.inl : I → I ⊕ Fin 2) γ
set_option hygiene false in
local notation "νw" => stendhalWeight 2 η
set_option hygiene false in
local notation "D" => TensorKLR S νb νw
set_option hygiene false in
local notation "J" => Ind S νb νw
set_option hygiene false in
local notation "Rw" => KLRAlgebra k S (νb + νw)
set_option hygiene false in
local notation "Tw" => StendhalAlgebra k Q Λc (γ + η)

variable (Q Λc γ η) in
/-- The Stendhal quotient of the window with a black block, read on the original labels. -/
def windowStendhalQuot : Rw →ₐ[k] Tw :=
  (stendhalOfKLR Q Λc (γ + η)).comp (castAlg S (windowWeight_eq γ η)).toAlgHom

theorem windowStendhalQuot_apply (a : Rw) :
    windowStendhalQuot Q Λc γ η a = stendhalOfKLR Q Λc (γ + η) (castAlg S (windowWeight_eq γ η) a) :=
  rfl

theorem windowStendhalQuot_surjective : Function.Surjective (windowStendhalQuot Q Λc γ η) :=
  (stendhalOfKLR_surjective Q Λc (γ + η)).comp (castAlg S (windowWeight_eq γ η)).surjective

open Classical

omit [DecidableEq I] [Field k] in
private theorem mem_blackBlock_isLeft (x : I ⊕ Fin 2) (hx : x ∈ νb) : x.isLeft := by
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
  rfl

variable (N : Type) [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]
  (hQ : KLRSymm Q)
  {P : Type} [AddCommGroup P] [Module Tw P] (φ : J N →+ P)
  (hφs : Function.Surjective φ)
  (hφ : ∀ (a : Rw) (x : J N), φ (a • x) = windowStendhalQuot Q Λc γ η a • φ x)
  (hker : ∀ x : J N, φ x = 0 ↔
    eSum S (Finset.univ.filter (IsRedOrdered (μ := νb + νw))) • x = 0)

set_option hygiene false in
local notation "Eright" =>
  ((1 : KLRAlgebra k S νb) ⊗ₜ eSum S (Finset.univ.filter (IsRedOrdered (μ := νw))) : D)

include hQ hφ hker in
private theorem orderedKer_smul_mem (d : D) (n : N) (hn : Eright • n = 0) :
    Eright • (d • n) = 0 := by
  have hsym : KLRSymm S := stendhalQ_symm (Q := Q) (Λ := Λc) hQ
  have hu : φ (indShuffleUnit (Q := S) (ν := νb) (ν' := νw) N n) = 0 := by
    rw [hker, redOrdered_smul_indShuffleUnit hsym N mem_blackBlock_isLeft, hn]
    exact map_zero (indShuffleUnitLinear (Q := S) (ν := νb) (ν' := νw) N)
  have hdu : φ (indShuffleUnit (Q := S) (ν := νb) (ν' := νw) N (d • n)) = 0 := by
    rw [← concat_smul_indShuffleUnit, hφ, hu, smul_zero]
  rw [hker, redOrdered_smul_indShuffleUnit hsym N mem_blackBlock_isLeft] at hdu
  apply indShuffleUnit_injective (Q := S) (ν := νb) (ν' := νw) hsym N
  rw [hdu]
  exact (map_zero (indShuffleUnitLinear (Q := S) (ν := νb) (ν' := νw) N)).symm

/-- The kernel of the ordered projector of the window factor on the coefficients. -/
private def orderedKer : Submodule D N where
  carrier := {n | Eright • n = 0}
  add_mem' {x y} hx hy := by
    change Eright • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  zero_mem' := smul_zero _
  smul_mem' d n hn := orderedKer_smul_mem N hQ φ hφ hker d n hn

variable {L' : Type} [AddCommGroup L'] [Module (TensorProductAlgebra k Q Λc (γ + η)) L']

include hQ hφs hφ hker in
/-- **All Ext groups from the cap coefficients to the ordered image of a window-induced module
vanish** (Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half). Let
`φ : Ind N → P` be surjective onto a module over the Stendhal algebra of the window, linear along
the Stendhal quotient, with kernel the kernel of the projector to red-ordered loadings. If the
black block is nonempty, all Ext groups to `P` from the cap coefficients supported at the cap
loadings vanish. -/
theorem allExtVanish_of_windowInd_image (hγ : γ ≠ 0)
    (hL' : ∀ (w : Seq (stendhalWeight 2 (γ + η))) (v : L'), ¬ IsCapGood (γ + η) w →
      TensorProductAlgebra.mk Q Λc (γ + η) (cupMap k Q Λc (γ + η) (e w)) • v = 0) :
    AllExtVanish Tw (WindowCoef Q Λc (γ + η) L') P := by
  have hsym : KLRSymm S := stendhalQ_symm (Q := Q) (Λ := Λc) hQ
  let K := orderedKer N hQ φ hφ hker
  let ψ : J N →ₗ[Rw] J (N ⧸ K) :=
    BalancedTensor.mapRight (k := k) (B := Rw) (M := IndBimod S νb νw) K.mkQ
  have hψs : Function.Surjective ψ :=
    BalancedTensor.mapRight_surjective (Submodule.mkQ_surjective K)
  have hψker (x : J N) : ψ x = 0 ↔ φ x = 0 :=
    (indMapRight_mkQ_eq_zero_iff_redOrdered hsym N mem_blackBlock_isLeft K
      (fun _ => Iff.rfl) x).trans (hker x).symm
  have hkerEq : ψ.toAddMonoidHom.ker = φ.ker := by
    ext x
    exact hψker x
  let e : J (N ⧸ K) ≃+ P :=
    ((QuotientAddGroup.quotientKerEquivOfSurjective ψ.toAddMonoidHom hψs).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hkerEq)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφs)
  have he (x : J N) : e (ψ x) = φ x := by
    have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective ψ.toAddMonoidHom hψs).symm (ψ x) =
        (x : J N ⧸ ψ.toAddMonoidHom.ker) := (AddEquiv.symm_apply_eq _).2 rfl
    simp only [e, AddEquiv.trans_apply, h1]
    rfl
  let ρ : Rw →+* Tw := (windowStendhalQuot Q Λc γ η).toRingHom
  have hρ : Function.Surjective ρ := windowStendhalQuot_surjective
  have hequiv (a : Rw) (y : J (N ⧸ K)) : e (a • y) = ρ a • e y := by
    obtain ⟨x, rfl⟩ := hψs y
    rw [← map_smul, he, he, hφ]
    rfl
  have hkill (a : Rw) (ha : ρ a = 0) (y : J (N ⧸ K)) : a • y = 0 := by
    apply e.injective
    rw [hequiv, ha]
    exact (zero_smul Tw (e y)).trans (map_zero e).symm
  let _ := moduleOfKerKilled ρ hρ (J (N ⧸ K)) hkill
  have hM (a : Rw) (y : J (N ⧸ K)) :
      stendhalOfKLR Q Λc (γ + η) (castAlg S (windowWeight_eq γ η) a) • y = a • y :=
    moduleOfKerKilled_smul ρ hρ (J (N ⧸ K)) hkill a y
  have hJ := allExtVanish_windowInd_of_stendhalAction (N ⧸ K) hQ hγ hL' hM
  refine (AllExtVanish.extensionClosed _ _).of_linearEquiv hJ
    (linearEquivOfKerKilled ρ hρ e fun a y => ?_)
  rw [moduleOfKerKilled_smul ρ hρ (J (N ⧸ K)) hkill a y]
  exact hequiv a y

end Categorification.Stendhal.CupCap
