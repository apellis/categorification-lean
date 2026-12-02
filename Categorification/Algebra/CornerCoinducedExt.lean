/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CornerInducedCoinduced
import Categorification.Algebra.ExtVanishingShift
import Categorification.Algebra.InductionAlongDerived
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Ext into coinduction along a corner embedding

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the window layers
are studied through their corner modules. The coinduction `Hom_D(e C, -)` along a nonunital map
`δ : D → C` with `e = δ(1)` is right adjoint to the exact restriction `M ↦ e M`. When `e C`
has a finite dual basis over `D`, coinduction is also exact. Adjunction then gives vanishing in
all Ext degrees from any module annihilated by `e`. This is the corner calculation before
identifying the individual window layers.
-/

noncomputable section

namespace Categorification.CornerCoindAlong

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian InductionAlong

universe u

variable {C D : Type u} [Ring C] [Ring D] (δ : D →ₙ+* C)

private theorem unit_mul (d : D) : δ 1 * δ d = δ d := by rw [← map_mul, one_mul]

private theorem mul_unit (d : D) : δ d * δ 1 = δ d := by rw [← map_mul, mul_one]

variable {V W : Type u} [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W]

/-- Coinduction acts on the coefficient by postcomposition. -/
def map (g : V →ₗ[D] W) : CornerCoindAlong (δ 1) δ V →ₗ[C] CornerCoindAlong (δ 1) δ W where
  toFun f := ⟨g.toAddMonoidHom.comp f.1, fun y => congrArg g (map_e f y),
    fun d y => by change g (f.1 (δ d * y)) = d • g (f.1 y); rw [map_δ, map_smul]⟩
  map_add' f f' := ext fun y => map_add g (f.1 y) (f'.1 y)
  map_smul' c f := ext fun y => rfl

/-- Coinduction along the nonunital map `δ`, on module categories. -/
def functor : ModuleCat.{u} D ⥤ ModuleCat.{u} C where
  obj V := ModuleCat.of C (CornerCoindAlong (δ 1) δ V)
  map g := ModuleCat.ofHom (map δ g.hom)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => ext fun _ => rfl)

instance : (functor δ).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => ext fun _ => rfl)

variable {M : Type u} [AddCommGroup M] [Module C M]

private def projectFixed (y : C) (m : M) : Res δ M :=
  Res.mk ((δ 1 * y) • m) (by rw [smul_smul, ← mul_assoc, unit_mul])

private def coindFromRes (g : Res δ M →ₗ[D] V) : M →ₗ[C] CornerCoindAlong (δ 1) δ V where
  toFun m :=
    ⟨{ toFun := fun y => g (projectFixed δ y m)
       map_zero' := by
         rw [show projectFixed δ 0 m = 0 from Res.ext (by simp [projectFixed]), map_zero]
       map_add' := fun y z => by
         rw [show projectFixed δ (y + z) m = projectFixed δ y m + projectFixed δ z m from
           Res.ext (by simp [projectFixed, mul_add, add_smul]), map_add] },
      fun y => congrArg g (Res.ext (by simp [projectFixed, ← mul_assoc, unit_mul])),
      fun d y => by
        change g (projectFixed δ (δ d * y) m) = d • g (projectFixed δ y m)
        rw [← map_smul]
        exact congrArg g (Res.ext (by simp [projectFixed, smul_smul, ← mul_assoc, unit_mul,
          mul_unit]))⟩
  map_add' m n := ext fun y => by
    change g (projectFixed δ y (m + n)) = g (projectFixed δ y m) + g (projectFixed δ y n)
    rw [show projectFixed δ y (m + n) = projectFixed δ y m + projectFixed δ y n from
      Res.ext (by simp [projectFixed, smul_add]), map_add]
  map_smul' c m := ext fun y => by
    change g (projectFixed δ y (c • m)) = g (projectFixed δ (y * c) m)
    exact congrArg g (Res.ext (by simp [projectFixed, smul_smul, mul_assoc]))

private def resFromCoind (g : M →ₗ[C] CornerCoindAlong (δ 1) δ V) : Res δ M →ₗ[D] V where
  toFun m := (g m.val).1 1
  map_add' m n := by rw [Res.val_add, map_add]; rfl
  map_smul' d m := by
    rw [Res.val_smul, map_smul, smul_apply, one_mul]
    simpa only [RingHom.id_apply, mul_one] using map_δ (g m.val) d 1

/-- Corner restriction `M ↦ δ(1) M` is left adjoint to corner coinduction. -/
def resCoindAdjunction : resFunctor.{u, u} δ ⊣ functor δ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M V =>
        { toFun := fun g => ModuleCat.ofHom (coindFromRes δ g.hom)
          invFun := fun g => ModuleCat.ofHom (resFromCoind δ g.hom)
          left_inv := fun g => ModuleCat.hom_ext (LinearMap.ext fun m =>
            congrArg g (Res.ext (by simpa [projectFixed] using m.prop)))
          right_inv := fun g => ModuleCat.hom_ext (LinearMap.ext fun m => ext fun y => by
            let g' : M →ₗ[C] CornerCoindAlong (δ 1) δ V := g.hom
            change (g' ((δ 1 * y) • m)).1 1 = (g' m).1 y
            rw [map_smul, smul_apply, one_mul, map_e]) }
      homEquiv_naturality_left_symm := fun f g => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      homEquiv_naturality_right := fun f g =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => ext fun _ => rfl) }

variable {J : Type*} [Fintype J] (γ : J → C) (κ : J → C →+ D)
  (hκ : ∀ j d y, κ j (δ d * y) = d * κ j y)
  (hsum : ∀ y, δ 1 * y = ∑ j, δ (κ j y) * γ j)

include hκ hsum in
/-- A finite dual basis for `δ(1) C` makes coinduction preserve surjections. -/
theorem map_surjective {g : V →ₗ[D] W} (hg : Function.Surjective g) :
    Function.Surjective (map δ g) := by
  intro f
  choose v hv using fun j : J => hg (f.1 (γ j))
  let h : C →+ V :=
    { toFun := fun y => ∑ j, κ j y • v j
      map_zero' := by simp
      map_add' := fun x y => by simp only [map_add, add_smul, Finset.sum_add_distrib] }
  have heq (d : D) (y : C) : h (δ d * y) = d • h y := by
    change ∑ j, κ j (δ d * y) • v j = d • ∑ j, κ j y • v j
    simp only [hκ, mul_smul, Finset.smul_sum]
  refine ⟨⟨h, fun y => by rw [heq, one_smul], heq⟩, ext fun y => ?_⟩
  change g (∑ j, κ j y • v j) = f.1 y
  rw [map_sum, ← map_e f y, hsum y, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hv, map_δ]

include hκ hsum in
/-- The finite dual basis makes coinduction preserve finite colimits. It already
preserves limits as a right adjoint. -/
theorem preservesFiniteColimits : PreservesFiniteColimits (functor δ) := by
  have : PreservesLimits (functor δ) := (resCoindAdjunction δ).rightAdjoint_preservesLimits
  have : (functor δ).PreservesEpimorphisms :=
    ⟨fun g hg => (ModuleCat.epi_iff_surjective _).2
      (map_surjective δ γ κ hκ hsum ((ModuleCat.epi_iff_surjective _).1 hg))⟩
  have := (functor δ).preservesHomology_of_preservesEpis_and_kernels
  exact (functor δ).preservesFiniteColimits_of_preservesHomology

include hκ hsum in
/-- Every Ext group into a coinduced module vanishes when the source is killed by
the corner idempotent. This is the corner input for the trace half of Webster,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19. -/
theorem subsingleton_ext (M : ModuleCat.{u} C) (V : ModuleCat.{u} D)
    (hM : ∀ m : M, δ 1 • m = 0) (n : ℕ) :
    Subsingleton (Ext M ((functor δ).obj V) n) := by
  have : PreservesLimits (functor δ) := (resCoindAdjunction δ).rightAdjoint_preservesLimits
  have := preservesFiniteColimits δ γ κ hκ hsum
  have : Subsingleton ((resFunctor.{u, u} δ).obj M) :=
    ⟨fun x y => Res.ext ((x.prop.symm.trans (hM x.val)).trans
      (y.prop.symm.trans (hM y.val)).symm)⟩
  have := Ext.subsingleton_of_isZero
    (ModuleCat.isZero_of_subsingleton ((resFunctor.{u, u} δ).obj M)) V n
  exact (resCoindAdjunction δ).extEquiv.symm.injective.subsingleton

end Categorification.CornerCoindAlong

namespace Categorification

open CategoryTheory CategoryTheory.Abelian

universe u

variable {k A D : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
  {ι δ : D →ₙₐ[k] A} {J : Type*} [Fintype J]

/-- The trace pairing and finite dual basis of `inducedCornerEquiv` give vanishing of
`Extⁿ_A(L, A ι(1) ⊗_D V)` in every degree when `δ(1) L = 0` (Webster,
arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half). -/
theorem subsingleton_ext_inducedCorner (τ : A →ₗ[k] D)
    (hτι : ∀ x d, τ (x * ι d) = τ x * d) (hτδ : ∀ d x, τ (δ d * x) = d * τ x)
    (γ : J → A) (κ : J → A →ₗ[k] D) (hκ : ∀ j d y, κ j (δ d * y) = d * κ j y)
    (hsum : ∀ y, δ 1 * y = ∑ j, δ (κ j y) * γ j)
    (hex : ∀ G : A →ₗ[k] D, (∀ d y, G (δ d * y) = d * G y) →
      ∃ z, z * ι 1 = z ∧ ∀ y, τ (y * z) = G y)
    (huniq : ∀ z, z * ι 1 = z → (∀ y, τ (y * z) = 0) → z = 0)
    (L : ModuleCat.{u} A) (V : ModuleCat.{u} D) [Module k V] [IsScalarTower k D V]
    (hL : ∀ l : L, δ 1 • l = 0) (n : ℕ) :
    Subsingleton (Ext L (ModuleCat.of A (BalancedTensor k A D (CornerLeftIdeal ι) V)) n) := by
  let d := NonUnitalRingHomClass.toNonUnitalRingHom δ
  let e : ModuleCat.of A (BalancedTensor k A D (CornerLeftIdeal ι) V) ≅
      (CornerCoindAlong.functor d).obj V :=
    (inducedCornerEquiv τ hτι hτδ γ κ hκ hsum hex huniq).toModuleIso
  have := CornerCoindAlong.subsingleton_ext d γ (fun j => (κ j).toAddMonoidHom) hκ hsum L V hL n
  refine subsingleton_of_forall_eq 0 fun x => ?_
  rw [← Ext.comp_mk₀_id x, ← e.hom_inv_id, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Subsingleton.elim (x.comp (Ext.mk₀ e.hom) (add_zero n)) 0,
    Ext.zero_comp]

end Categorification
