/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackLeftInducedStendhal
import Categorification.KLR.IndCornerLeftIdeal
import Categorification.Algebra.CornerInducedBaseChange

/-!
# Right orthogonality of a module induced from a black block, by base change

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, Claim B, steps (B-d)–(B-e) in
abstract form. Let `R = R(ν + ν')` be the KLR algebra of black and red labels with `ν` black and
`ν + ν' = stendhalWeight ℓ η`, and `N` a module over `R(ν) ⊗ R(ν')` on which the second factor
acts through Webster's algebra (`hNe`, `hNd`). Let `φ : R → Ā` be a surjection whose kernel lies
in that of `R → T̃^λ(η)` (for instance `T̃^λ(η)` itself, or an algebra isomorphic to it), and
`π : R(ν) ⊗ R(ν') → D̄` a surjection with a non-unital `ῑ : D̄ → Ā` such that
`φ ∘ concat = ῑ ∘ π`, with `N` a `D̄`-module through `π`. Then:

* the kernel of `φ` kills `Ind N` (`ker_smul_ind_of_le`, from `stendhalOfKLR_ker_smul_ind`), so
  `Ind N` is an `Ā`-module (`indQuotModule`);
* `Ind N ≅ Ā ῑ(1) ⊗_{D̄} N` (`indBaseChangeEquiv`, from `indCornerEquiv` and
  `cornerBaseChangeEquiv`), compatibly with `Ā`;
* so `Ind N` is right orthogonal over `Ā` to every `Ā`-module `L` to which `Ā ῑ(1) ⊗_{D̄} N` is
  (`isRightOrthogonal_ind_of_baseChange`).

With `Ā` the algebra `T̃^{(μ,μ*)}` of the window, `ῑ` the juxtaposition with the black block on
the left (`CupCap.blockTensor`) and `L = WindowCoef L'`, the last hypothesis is
`CupCap.isRightOrthogonal_inducedEndCorner` together with (B-f). Webster's proof does not spell
this out. Symmetric `Q`.

## Main definitions

* `Stendhal.indQuotModule`, `Stendhal.indBaseChangeEquiv`.

## Main results

* `Stendhal.ker_smul_ind_of_le`, `Stendhal.isRightOrthogonal_ind_of_baseChange`.
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra MulOpposite
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  {ν ν' : Multiset (I ⊕ Fin ℓ)} {η : Multiset I} (hη : ν + ν' = stendhalWeight ℓ η)
  (hsym : KLRSymm (stendhalQ Q Λ)) (hν : ∀ x ∈ ν, x.isLeft)

set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "R" => KLRAlgebra k S (ν + ν')
set_option hygiene false in
local notation "D" => TensorKLR S ν ν'

variable {Ab Db : Type} [Ring Ab] [Algebra k Ab] [Ring Db] [Algebra k Db]
  {φ : R →ₐ[k] Ab} (hφ : Function.Surjective φ)
  (hφker : ∀ a : R, φ a = 0 → stendhalOfKLR Q Λ η (castAlg S hη a) = 0)
  {π : D →ₐ[k] Db} (hπ : Function.Surjective π) {ιb : Db →ₙₐ[k] Ab}
  (hcomp : ∀ d, φ (concatNonUnitalAlgHom S ν ν' d) = ιb (π d))
  (N : Type) [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N] [Module Db N]
  (hN : ∀ (d : D) (n : N), π d • n = d • n)
  (hNe : ∀ (i : Seq ν) (j : Seq ν'), ¬ IsRedOrdered j → ∀ n : N, ((e i ⊗ₜ e j : D) • n) = 0)
  (hNd : ∀ (r : Fin ℓ) (n : N), ((1 ⊗ₜ klrRedDotSum Q Λ ν' r : D) • n) = 0)

include hη hsym hν hφker hNe hNd in
/-- **The kernel of `φ` kills `Ind N`.** -/
theorem ker_smul_ind_of_le (a : R) (ha : φ a = 0) (y : Ind S ν ν' N) : a • y = 0 := by
  have h := stendhalOfKLR_ker_smul_ind hη hsym N hν hNe hNd (castAlg S hη a) (hφker a ha) y
  rw [indCastModule_smul, AlgEquiv.symm_apply_apply] at h
  exact h

/-- **`Ind N` as an `Ā`-module**, through `φ`. -/
abbrev indQuotModule : Module Ab (Ind S ν ν' N) :=
  moduleOfKerKilled (φ : R →+* Ab) hφ _ (ker_smul_ind_of_le hη hsym hν hφker N hNe hNd)

set_option hygiene false in
local notation "Mc" => BalancedTensor k R D (CornerLeftIdeal (concatNonUnitalAlgHom S ν ν')) N
set_option hygiene false in
local notation "Mb" => BalancedTensor k Ab Db (CornerLeftIdeal ιb) N

include hη hsym hν hφker hNe hNd in
theorem ker_smul_indCorner (a : R) (ha : φ a = 0) (y : Mc) : a • y = 0 := by
  apply (indCornerEquiv N).symm.injective
  rw [map_smul, map_zero]
  exact ker_smul_ind_of_le hη hsym hν hφker N hNe hNd a ha _

/-- **Base change of a module induced from a black block**: `Ind N ≅ Ā ῑ(1) ⊗_{D̄} N`,
`r ⊗ n ↦ φ(r) ⊗ n`. -/
def indBaseChangeEquiv : Ind S ν ν' N ≃ₗ[k] Mb :=
  ((indCornerEquiv N).restrictScalars k).trans
    (cornerBaseChangeEquiv (ι := concatNonUnitalAlgHom S ν ν') hcomp N hN hφ hπ
      (ker_smul_indCorner hη hsym hν hφker N hNe hNd))

theorem indBaseChangeEquiv_smul (a : R) (y : Ind S ν ν' N) :
    indBaseChangeEquiv hη hsym hν hφ hφker hπ hcomp N hN hNe hNd (a • y) =
      φ a • indBaseChangeEquiv hη hsym hν hφ hφker hπ hcomp N hN hNe hNd y := by
  change cornerBaseChangeMap hcomp N hN ((indCornerEquiv N) (a • y)) =
    φ a • cornerBaseChangeMap hcomp N hN ((indCornerEquiv N) y)
  rw [map_smul, cornerBaseChangeMap_smul]

include hπ hcomp hN in
/-- The base-change equivalence is linear over the quotient algebra. Lift a quotient scalar
along `φ` to compute its action. -/
def indQuotBaseChangeEquiv :
    letI := indQuotModule hη hsym hν hφ hφker N hNe hNd
    Ind S ν ν' N ≃ₗ[Ab] Mb := by
  letI := indQuotModule hη hsym hν hφ hφker N hNe hNd
  have hsmul : ∀ (a : R) (y : Ind S ν ν' N), φ a • y = a • y :=
    moduleOfKerKilled_smul (φ : R →+* Ab) hφ _ (ker_smul_ind_of_le hη hsym hν hφker N hNe hNd)
  exact
    { indBaseChangeEquiv hη hsym hν hφ hφker hπ hcomp N hN hNe hNd with
      map_smul' := fun ab y => by
        obtain ⟨a, rfl⟩ := hφ ab
        change indBaseChangeEquiv hη hsym hν hφ hφker hπ hcomp N hN hNe hNd (φ a • y) =
          φ a • indBaseChangeEquiv hη hsym hν hφ hφker hπ hcomp N hN hNe hNd y
        rw [hsmul, indBaseChangeEquiv_smul] }

include hπ hcomp hN in
/-- **`Ind N` is right orthogonal over `Ā` to every `Ā`-module to which its base change
`Ā ῑ(1) ⊗_{D̄} N` is** (Webster v3, proof of Lemma 7.19, trace half, Claim B (B-e)). -/
theorem isRightOrthogonal_ind_of_baseChange {L : Type} [AddCommGroup L] [Module Ab L]
    (h : IsRightOrthogonal Ab L Mb) :
    letI := indQuotModule hη hsym hν hφ hφker N hNe hNd
    IsRightOrthogonal Ab L (Ind S ν ν' N) := by
  letI := indQuotModule hη hsym hν hφ hφker N hNe hNd
  exact h.of_linearEquiv (indQuotBaseChangeEquiv hη hsym hν hφ hφker hπ hcomp N hN hNe hNd).symm

end Categorification.Stendhal
