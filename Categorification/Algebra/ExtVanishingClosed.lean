/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.ExtensionClosed
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Vanishing of all Ext groups from a fixed module is extension closed

For a `C`-module `L`, the property of a `C`-module `G` that `Extⁿ_C(L, G) = 0` for every `n`
(`AllExtVanish C L G`) is invariant under isomorphisms, holds for zero modules and is closed
under extensions (`AllExtVanish.extensionClosed`), by the long exact Ext sequence. It implies right
orthogonality (`AllExtVanish.isRightOrthogonal`).

In the trace half of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, this assembles the vanishing of all Ext groups
from the cap coefficients into the head-strand layers from the induced pieces.
-/

universe u

noncomputable section

namespace Categorification

open CategoryTheory CategoryTheory.Abelian

variable (C : Type u) [Ring C] [HasExt.{u} (ModuleCat.{u} C)] (L : Type u) [AddCommGroup L]
  [Module C L]

/-- **`Extⁿ_C(L, G) = 0` in every degree `n`.** -/
def AllExtVanish (G : Type u) [AddCommGroup G] [Module C G] : Prop :=
  ∀ n : ℕ, Subsingleton (Ext (ModuleCat.of C L) (ModuleCat.of C G) n)

namespace AllExtVanish

variable {C L}

theorem of_iso {X Y : ModuleCat.{u} C} (e : X ≅ Y) {n : ℕ}
    (h : Subsingleton (Ext (ModuleCat.of C L) Y n)) :
    Subsingleton (Ext (ModuleCat.of C L) X n) := by
  have hx : ∀ x : Ext (ModuleCat.of C L) X n,
      x = (x.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) := fun x => by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  refine ⟨fun a b => ?_⟩
  rw [hx a, hx b, Subsingleton.elim (a.comp (Ext.mk₀ e.hom) (add_zero n))
    (b.comp (Ext.mk₀ e.hom) (add_zero n))]

variable (C L) in
/-- **Vanishing of all Ext groups from `L` is extension closed.** -/
theorem extensionClosed : ExtensionClosed C (fun G _ _ => AllExtVanish C L G) where
  of_linearEquiv h e n := of_iso e.symm.toModuleIso (h n)
  of_subsingleton {G} _ _ _ n := by
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ x : Ext (ModuleCat.of C L) (ModuleCat.of C G) n, x = 0 := fun x => by
      rw [← Ext.comp_mk₀_id x, (ModuleCat.isZero_of_subsingleton (ModuleCat.of C G)).eq_of_src
        (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
    exact (h0 a).trans (h0 b).symm
  of_submodule {G} _ _ S hS hQ n := by
    let K := S.mkQ.shortComplexKer
    have hK : K.ShortExact := LinearMap.shortExact_shortComplexKer S.mkQ_surjective
    have h1 : Subsingleton (Ext (ModuleCat.of C L) K.X₁ n) :=
      of_iso (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ S)).toModuleIso (hS n)
    have h3 : Subsingleton (Ext (ModuleCat.of C L) K.X₃ n) := hQ n
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ x : Ext (ModuleCat.of C L) K.X₂ n, x = 0 := fun x => by
      obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ (ModuleCat.of C L) hK x
        (Subsingleton.elim _ _)
      rw [← hx₁, Subsingleton.elim x₁ 0, Ext.zero_comp]
    exact (h0 a).trans (h0 b).symm

/-- **Vanishing of all Ext groups gives right orthogonality**: `Ext⁰` is `Hom`, and the vanishing
of `Ext¹` splits every extension. -/
theorem isRightOrthogonal {G : Type u} [AddCommGroup G] [Module C G] (h : AllExtVanish C L G) :
    IsRightOrthogonal C L G where
  hom_eq_zero g := by
    have h0 := h 0
    have h1 := (Ext.mk₀_bijective (ModuleCat.of C L) (ModuleCat.of C G)).1
      (Subsingleton.elim (Ext.mk₀ (ModuleCat.ofHom g)) (Ext.mk₀ 0))
    exact congrArg ModuleCat.Hom.hom h1
  exists_lift E _ _ F eF g := by
    let K := F.mkQ.shortComplexKer
    have hK : K.ShortExact := LinearMap.shortExact_shortComplexKer F.mkQ_surjective
    have h1 : Subsingleton (Ext (ModuleCat.of C L) K.X₁ 1) :=
      of_iso ((LinearEquiv.ofEq _ _ (Submodule.ker_mkQ F)).trans eF).toModuleIso (h 1)
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of C L) hK
      (Ext.mk₀ (ModuleCat.ofHom g)) (zero_add 1) (Subsingleton.elim _ _)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
    rw [Ext.mk₀_comp_mk₀] at hx₂
    exact ⟨f.hom, congrArg ModuleCat.Hom.hom ((Ext.mk₀_bijective _ _).1 hx₂)⟩

end AllExtVanish

end Categorification
