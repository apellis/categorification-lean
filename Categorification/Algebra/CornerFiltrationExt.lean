/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Ext into a filtered module and its leading quotient

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the window module
has a finite descending filtration. If each lower layer has vanishing Ext from the cap
coefficient, the leading quotient induces isomorphisms on Ext in every degree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace Categorification

variable {R : Type} [Ring R] [HasExt.{0} (ModuleCat.{0} R)]
  {L E : Type} [AddCommGroup L] [Module R L]
  [AddCommGroup E] [Module R E]

private theorem ext_factor_bijective {F G : Submodule R E} (h : F ≤ G) (n : ℕ)
    (hn : Subsingleton (Ext (ModuleCat.of R L) (ModuleCat.of R (G.map F.mkQ)) n))
    (hn' : Subsingleton (Ext (ModuleCat.of R L) (ModuleCat.of R (G.map F.mkQ)) (n + 1))) :
    Function.Bijective ((Ext.mk₀ (ModuleCat.ofHom (Submodule.factor h))).postcomp
      (ModuleCat.of R L) (add_zero n)) := by
  let f := (G.map F.mkQ).subtype
  let g := Submodule.factor h
  have hfg : Function.Exact f g := by
    rw [LinearMap.exact_iff, show LinearMap.ker g = G.map F.mkQ by
      simp [g, Submodule.ker_mapQ], show LinearMap.range f = G.map F.mkQ from Submodule.range_subtype _]
  let S := ShortComplex.moduleCatMk f g (LinearMap.ext hfg.apply_apply_eq_zero)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 hfg
      mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.factor_surjective h) }
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ _ hS x hx
    have hy : y = (0 : Ext (ModuleCat.of R L) S.X₁ n) := @Subsingleton.elim _ hn y 0
    rw [hy, Ext.zero_comp]
    rfl
  · intro z
    exact Ext.covariant_sequence_exact₃ _ hS z rfl (@Subsingleton.elim _ hn' _ _)

/-- The projection to the leading quotient induces a bijection on Ext when every lower
filtration layer has vanishing Ext from the source in the relevant two degrees. -/
theorem bijective_ext_mkQ_of_layers (Fl : ℕ → Submodule R E)
    (hanti : ∀ m, Fl (m + 1) ≤ Fl m) (N : ℕ) (hN : Fl N = ⊥) (n : ℕ)
    (hlay : ∀ m, 1 ≤ m → m < N →
      Subsingleton (Ext (ModuleCat.of R L)
        (ModuleCat.of R ((Fl m).map (Fl (m + 1)).mkQ)) n) ∧
      Subsingleton (Ext (ModuleCat.of R L)
        (ModuleCat.of R ((Fl m).map (Fl (m + 1)).mkQ)) (n + 1))) :
    Function.Bijective ((Ext.mk₀ (ModuleCat.ofHom (Fl 1).mkQ)).postcomp
      (ModuleCat.of R L) (add_zero n)) := by
  have hbottom {m : ℕ} (hm : N ≤ m) : Fl m = ⊥ :=
    le_bot_iff.1 (hN ▸ (antitone_nat_of_succ_le hanti) hm)
  have base (m : ℕ) (hm : N ≤ m) :
      Function.Bijective ((Ext.mk₀ (ModuleCat.ofHom (Fl m).mkQ)).postcomp
        (ModuleCat.of R L) (add_zero n)) := by
    let e := (Submodule.quotEquivOfEqBot _ (hbottom hm)).symm.toModuleIso
    exact ConcreteCategory.bijective_of_isIso ((extFunctorObj (ModuleCat.of R L) n).map e.hom)
  have go (d m : ℕ) (hm : 1 ≤ m) (hd : N - m = d) :
      Function.Bijective ((Ext.mk₀ (ModuleCat.ofHom (Fl m).mkQ)).postcomp
        (ModuleCat.of R L) (add_zero n)) := by
    induction d generalizing m with
    | zero => exact base m (by omega)
    | succ d ih =>
      obtain ⟨hn, hn'⟩ := hlay m hm (by omega)
      have hstep := ext_factor_bijective (L := L) (hanti m) n hn hn'
      have hrest := ih (m + 1) (by omega) (by omega)
      change Function.Bijective ((extFunctorObj (ModuleCat.of R L) n).map
        (ModuleCat.ofHom (Fl m).mkQ))
      have hfactor : ModuleCat.ofHom (Fl (m + 1)).mkQ ≫
          ModuleCat.ofHom (Submodule.factor (hanti m)) = ModuleCat.ofHom (Fl m).mkQ :=
        ModuleCat.hom_ext (Submodule.factor_comp_mk (hanti m))
      rw [← hfactor, Functor.map_comp]
      exact hstep.comp hrest
  exact go (N - 1) 1 le_rfl rfl

end Categorification
