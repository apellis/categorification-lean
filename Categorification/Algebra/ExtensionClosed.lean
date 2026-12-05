/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.RightOrthogonalKerKilled

/-!
# Properties of modules closed under isomorphisms and extensions

A property `P` of `C`-modules is *extension closed* (`ExtensionClosed C P`) if it is invariant
under isomorphisms, holds for zero modules, and holds for `G` whenever it holds for a submodule
`S` and for `G / S`. Right orthogonality to a fixed module (`IsRightOrthogonal.extensionClosed`)
and vanishing of all Ext groups from a fixed module are examples.

Such a property is closed under finite direct sums (`ExtensionClosed.of_iSupIndep`) and finite
filtrations (`ExtensionClosed.of_filtration_zero`), also over a quotient ring `R̄` of a ring `R`
when the decomposition is only known over `R` (`ExtensionClosed.kerKilled_of_iSupIndep`,
`ExtensionClosed.kerKilled_of_filtration_zero`).

In the trace half of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the head-strand layers are assembled from induced
pieces by these closure properties, first for right orthogonality and then for the vanishing of
all Ext groups from the cap coefficients.
-/

set_option linter.style.haveILetI false

universe u

noncomputable section

namespace Categorification

open Submodule

/-- **A property of `C`-modules closed under isomorphisms and extensions**, true for zero
modules. -/
structure ExtensionClosed (C : Type u) [Ring C]
    (P : ∀ (G : Type u) [AddCommGroup G] [Module C G], Prop) : Prop where
  of_linearEquiv {G G' : Type u} [AddCommGroup G] [Module C G] [AddCommGroup G'] [Module C G'] :
    P G → (G ≃ₗ[C] G') → P G'
  of_subsingleton {G : Type u} [AddCommGroup G] [Module C G] [Subsingleton G] : P G
  of_submodule {G : Type u} [AddCommGroup G] [Module C G] (S : Submodule C G) :
    P S → P (G ⧸ S) → P G

/-- Right orthogonality to a fixed module is extension closed. -/
theorem IsRightOrthogonal.extensionClosed (C : Type u) [Ring C] (L : Type u) [AddCommGroup L]
    [Module C L] : ExtensionClosed C (fun G _ _ => IsRightOrthogonal C L G) where
  of_linearEquiv h e := h.of_linearEquiv e
  of_subsingleton := IsRightOrthogonal.of_subsingleton
  of_submodule _ hS hQ := IsRightOrthogonal.of_submodule hS hQ

namespace ExtensionClosed

open IsRightOrthogonal

section Sum

variable {C : Type u} [Ring C] {P : ∀ (G : Type u) [AddCommGroup G] [Module C G], Prop}
  (hP : ExtensionClosed C P) {G : Type u} [AddCommGroup G] [Module C G]

include hP in
/-- Closure under complements. -/
theorem of_isCompl {A B : Submodule C G} (hAB : IsCompl A B) (hA : P A) (hB : P B) : P G :=
  hP.of_submodule A hA (hP.of_linearEquiv hB (Submodule.quotientEquivOfIsCompl A B hAB).symm)

include hP in
/-- `A ⊔ B` has the property when the disjoint submodules `A` and `B` have it. -/
theorem sup_of_disjoint {A B : Submodule C G} (hAB : Disjoint A B) (hA : P A) (hB : P B) :
    P ↥(A ⊔ B) :=
  hP.of_isCompl (IsRightOrthogonal.isCompl_comap_sup hAB)
    (hP.of_linearEquiv hA (Submodule.comapSubtypeEquivOfLe le_sup_left).symm)
    (hP.of_linearEquiv hB (Submodule.comapSubtypeEquivOfLe le_sup_right).symm)

include hP in
/-- **Closure under finite direct sums of submodules.** -/
theorem of_iSupIndep {ι : Type*} [Finite ι] {A : ι → Submodule C G} (hind : iSupIndep A)
    (htop : ⨆ i, A i = ⊤) (h : ∀ i, P (A i)) : P G := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, P (⨆ i ∈ s, A i : Submodule C G) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset ι), A i) = ⊥ := by simp
      rw [hbot]
      exact hP.of_subsingleton
    | insert a s has ih =>
      rw [Finset.iSup_insert]
      refine hP.sup_of_disjoint ?_ (h a) ih
      exact (hind a).mono_right (iSup₂_le fun i hi =>
        le_iSup₂_of_le i (fun (h' : i = a) => has (h' ▸ hi)) le_rfl)
  have h1 := key Finset.univ
  have hu : (⨆ i ∈ (Finset.univ : Finset ι), A i) = ⊤ := by simpa using htop
  rw [hu] at h1
  exact hP.of_linearEquiv h1 Submodule.topEquiv

variable (Fl : ℕ → Submodule C G) (hanti : ∀ m, Fl (m + 1) ≤ Fl m)

include hP hanti in
theorem of_filtration_step (m : ℕ) (hm : P (Fl (m + 1)))
    (hlay : P ((Fl m).map (Fl (m + 1)).mkQ)) : P (Fl m) :=
  hP.of_submodule ((Fl (m + 1)).comap (Fl m).subtype)
    (hP.of_linearEquiv hm (Submodule.comapSubtypeEquivOfLe (hanti m)).symm)
    (hP.of_linearEquiv hlay (IsRightOrthogonal.layerEquiv Fl m).symm)

include hP hanti in
/-- **The top of a finite filtration whose layers have the property has it.** -/
theorem of_filtration_zero (n : ℕ) (hn : Fl n = ⊥)
    (hlay : ∀ m, m < n → P ((Fl m).map (Fl (m + 1)).mkQ)) : P (Fl 0) := by
  have key : ∀ d, d ≤ n → P (Fl (n - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, hn]
      exact hP.of_subsingleton
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hnd : n - d = n - (d + 1) + 1 := by omega
      rw [hnd] at h1
      exact hP.of_filtration_step Fl hanti _ h1 (hlay _ (by omega))
  have h := key n le_rfl
  rwa [Nat.sub_self] at h

end Sum

section KerKilled

variable {R Rb : Type u} [Ring R] [Ring Rb] {ρ : R →+* Rb} {hρ : Function.Surjective ρ}
  {P : ∀ (G : Type u) [AddCommGroup G] [Module Rb G], Prop} (hP : ExtensionClosed Rb P)
  {M : Type u} [AddCommGroup M] [Module R M]

include hP in
/-- **The property over the quotient is invariant under `R`-linear isomorphisms.** -/
theorem kerKilled_of_linearEquiv {M' : Type u} [AddCommGroup M'] [Module R M']
    (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0) (hM' : ∀ a, ρ a = 0 → ∀ x : M', a • x = 0)
    (e : M ≃ₗ[R] M') (h : letI := moduleOfKerKilled ρ hρ M hM; P M) :
    letI := moduleOfKerKilled ρ hρ M' hM'; P M' := by
  letI := moduleOfKerKilled ρ hρ M hM
  letI := moduleOfKerKilled ρ hρ M' hM'
  refine hP.of_linearEquiv h (linearEquivOfKerKilled ρ hρ e.toAddEquiv fun a x => ?_)
  change e (ρ a • x) = ρ a • e x
  rw [moduleOfKerKilled_smul ρ hρ M hM, moduleOfKerKilled_smul ρ hρ M' hM']
  exact e.map_smul a x

include hP in
/-- **The property over the quotient from a finite `R`-linear direct sum.** -/
theorem kerKilled_of_iSupIndep (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0) {ι : Type*} [Finite ι]
    {A : ι → Submodule R M} (hind : iSupIndep A) (htop : ⨆ i, A i = ⊤)
    (h : ∀ i, letI := moduleOfKerKilled ρ hρ (A i) (ker_smul_submodule (A i) hM)
      P (A i)) :
    letI := moduleOfKerKilled ρ hρ M hM; P M := by
  letI := moduleOfKerKilled ρ hρ M hM
  let e := IsRightOrthogonal.submoduleKerKilledOrderIso (ρ := ρ) (hρ := hρ) hM
  letI := fun i =>
    moduleOfKerKilled ρ hρ (A i) (IsRightOrthogonal.ker_smul_submodule (A i) hM)
  refine hP.of_iSupIndep (A := fun i => e (A i)) (hind.map_orderIso e) ?_
    fun i => hP.of_linearEquiv (h i)
      (IsRightOrthogonal.submoduleOfKerKilledEquiv hM (A i)).symm
  rw [← e.map_iSup, htop]
  exact e.map_top

include hP in
/-- **The property over the quotient of the top of a finite filtration by `R`-submodules.** -/
theorem kerKilled_of_filtration_zero (hM : ∀ a, ρ a = 0 → ∀ x : M, a • x = 0)
    (Fl : ℕ → Submodule R M) (hanti : ∀ m, Fl (m + 1) ≤ Fl m) (n : ℕ) (hn : Fl n = ⊥)
    (hlay : ∀ m, m < n →
      letI := moduleOfKerKilled ρ hρ ((Fl m).map (Fl (m + 1)).mkQ)
        (ker_smul_layer ρ (Fl m) (Fl (m + 1)) hM)
      P ((Fl m).map (Fl (m + 1)).mkQ)) :
    letI := moduleOfKerKilled ρ hρ (Fl 0) (IsRightOrthogonal.ker_smul_submodule (Fl 0) hM)
    P (Fl 0) := by
  letI := moduleOfKerKilled ρ hρ M hM
  let e := IsRightOrthogonal.submoduleKerKilledOrderIso (ρ := ρ) (hρ := hρ) hM
  letI := fun m => moduleOfKerKilled ρ hρ ((Fl m).map (Fl (m + 1)).mkQ)
    (ker_smul_layer ρ (Fl m) (Fl (m + 1)) hM)
  letI := moduleOfKerKilled ρ hρ (Fl 0) (IsRightOrthogonal.ker_smul_submodule (Fl 0) hM)
  have h := hP.of_filtration_zero (fun m => e (Fl m)) (fun m => e.monotone (hanti m)) n
    (by rw [hn]; exact e.map_bot)
    fun m hm => hP.of_linearEquiv (hlay m hm)
      (layerOfKerKilledEquiv ρ hρ hM (Fl m) (Fl (m + 1))).symm
  exact hP.of_linearEquiv h (IsRightOrthogonal.submoduleOfKerKilledEquiv hM (Fl 0))

end KerKilled

end ExtensionClosed

end Categorification
