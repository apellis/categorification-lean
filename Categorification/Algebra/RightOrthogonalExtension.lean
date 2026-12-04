/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CornerCoinduced
import Mathlib.LinearAlgebra.Projection

/-!
# Right orthogonality is closed under isomorphisms, extensions and finite filtrations

`IsRightOrthogonal C L G` (`Hom_C(L, G) = 0` and every extension of `L` by `G` splits) is the
module form of `Ext^{≤ 1}_C(L, G) = 0`. Like that vanishing it is

* invariant under isomorphisms of `G` (`IsRightOrthogonal.of_linearEquiv`);
* closed under extensions: if `S ⊆ G` and `G / S` are right orthogonal to `L`, so is `G`
  (`IsRightOrthogonal.of_submodule`);
* closed under finite filtrations: if `G = F_0 ⊇ F_1 ⊇ … ⊇ F_n = 0` has all layers
  `F_m / F_{m+1}` right orthogonal to `L`, so is `G` (`IsRightOrthogonal.of_filtration`);
* closed under finite direct sums (`IsRightOrthogonal.of_isCompl`).

These are the closure properties used in the trace half of B. Webster, *Knot invariants and higher
representation theory*, arXiv:1309.3796v3, proof of Lemma 7.19, to pass from the coinduced pieces
of the exchange layers (Claim B with (IC)) to the layers themselves.

## Main results

* `Categorification.IsRightOrthogonal.of_linearEquiv`, `IsRightOrthogonal.of_submodule`,
  `IsRightOrthogonal.of_filtration`, `IsRightOrthogonal.of_isCompl`,
  `IsRightOrthogonal.of_subsingleton`.
-/

universe u

noncomputable section

namespace Categorification

open Submodule

variable {C : Type u} [Ring C] {L G G' : Type u} [AddCommGroup L] [Module C L]
  [AddCommGroup G] [Module C G] [AddCommGroup G'] [Module C G']

namespace IsRightOrthogonal

/-- Right orthogonality is invariant under isomorphisms. -/
theorem of_linearEquiv (h : IsRightOrthogonal C L G) (e : G ≃ₗ[C] G') :
    IsRightOrthogonal C L G' where
  hom_eq_zero g := by
    have h0 := h.hom_eq_zero (e.symm.toLinearMap ∘ₗ g)
    refine LinearMap.ext fun l => ?_
    have h1 := congrArg e (LinearMap.congr_fun h0 l)
    simpa using h1
  exists_lift := fun E _ _ F eF g => h.exists_lift E F (eF.trans e.symm) g

/-- The zero module is right orthogonal to every module. -/
theorem of_subsingleton [Subsingleton G] : IsRightOrthogonal C L G where
  hom_eq_zero g := LinearMap.ext fun _ => Subsingleton.elim _ _
  exists_lift := fun E _ _ F eF g => by
    have hF : F = ⊥ := by
      refine (Submodule.eq_bot_iff F).2 fun x hx => ?_
      have : (⟨x, hx⟩ : F) = 0 := eF.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val this
    refine ⟨(Submodule.quotEquivOfEqBot F hF).toLinearMap ∘ₗ g, LinearMap.ext fun l => ?_⟩
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective F (g l)
    change F.mkQ (Submodule.quotEquivOfEqBot F hF (g l)) = g l
    rw [← hx]
    exact congrArg F.mkQ (Submodule.quotEquivOfEqBot_apply_mk F hF x)

section Extension

variable {E : Type u} [AddCommGroup E] [Module C E] (F : Submodule C E) (eF : F ≃ₗ[C] G)
  (S : Submodule C G)

/-- The embedding `G → E` through `eF⁻¹`. -/
def extEmb : G →ₗ[C] E := F.subtype ∘ₗ eF.symm.toLinearMap

theorem extEmb_injective : Function.Injective (extEmb F eF) :=
  Subtype.val_injective.comp eF.symm.injective

/-- The image of `S` in `E`. -/
def extSub : Submodule C E := S.map (extEmb F eF)

theorem extSub_le : extSub F eF S ≤ F := by
  rintro _ ⟨x, _, rfl⟩
  exact (eF.symm x).2

/-- The map `G → F / F'` inside `E / F'`, where `F'` is the image of `S`. -/
def extQuotMap : G →ₗ[C] F.map (extSub F eF S).mkQ :=
  ((extSub F eF S).mkQ ∘ₗ extEmb F eF).codRestrict _ fun x =>
    Submodule.mem_map_of_mem (eF.symm x).2

theorem extQuotMap_surjective : Function.Surjective (extQuotMap F eF S) := by
  rintro ⟨_, y, hy, rfl⟩
  refine ⟨eF ⟨y, hy⟩, Subtype.ext ?_⟩
  change (extSub F eF S).mkQ ((eF.symm (eF ⟨y, hy⟩) : F) : E) = _
  rw [LinearEquiv.symm_apply_apply]

theorem ker_extQuotMap : LinearMap.ker (extQuotMap F eF S) = S := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    have h1 : (extSub F eF S).mkQ (extEmb F eF x) = 0 := congrArg Subtype.val hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨s, hs, hsx⟩ := h1
    rwa [← extEmb_injective F eF hsx]
  · intro hx
    refine Subtype.ext ?_
    change (extSub F eF S).mkQ (extEmb F eF x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_map_of_mem hx

/-- `F / F' ≅ G / S`. -/
def extQuotEquiv : F.map (extSub F eF S).mkQ ≃ₗ[C] G ⧸ S :=
  ((LinearMap.quotKerEquivOfSurjective _ (extQuotMap_surjective F eF S)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_extQuotMap F eF S)))

/-- `F' ≅ S`. -/
def extSubEquiv : extSub F eF S ≃ₗ[C] S :=
  (Submodule.equivMapOfInjective _ (extEmb_injective F eF) S).symm

end Extension

/-- **Right orthogonality is closed under extensions.** -/
theorem of_submodule {S : Submodule C G} (hS : IsRightOrthogonal C L S)
    (hQ : IsRightOrthogonal C L (G ⧸ S)) : IsRightOrthogonal C L G where
  hom_eq_zero g := by
    have h1 := hQ.hom_eq_zero (S.mkQ ∘ₗ g)
    have hmem : ∀ l, g l ∈ S := fun l =>
      (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun h1 l)
    have h2 := hS.hom_eq_zero (g.codRestrict S hmem)
    exact LinearMap.ext fun l => congrArg Subtype.val (LinearMap.congr_fun h2 l)
  exists_lift := fun E _ _ F eF g => by
    let F' := extSub F eF S
    let ψ := Submodule.quotientQuotientEquivQuotient F' F (extSub_le F eF S)
    obtain ⟨h₁, hh₁⟩ := hQ.exists_lift _ _ (extQuotEquiv F eF S) (ψ.symm.toLinearMap ∘ₗ g)
    obtain ⟨h, hh⟩ := hS.exists_lift _ F' (extSubEquiv F eF S) h₁
    refine ⟨h, LinearMap.ext fun l => ?_⟩
    have e1 := LinearMap.congr_fun hh₁ l
    have e2 := LinearMap.congr_fun hh l
    change F.mkQ (h l) = g l
    change (F.map F'.mkQ).mkQ (h₁ l) = ψ.symm (g l) at e1
    change F'.mkQ (h l) = h₁ l at e2
    rw [← ψ.apply_symm_apply (g l), ← e1, ← e2]
    rfl

/-- **Right orthogonality is closed under finite direct sums.** -/
theorem of_isCompl {A B : Submodule C G} (hAB : IsCompl A B) (hA : IsRightOrthogonal C L A)
    (hB : IsRightOrthogonal C L B) : IsRightOrthogonal C L G :=
  of_submodule hA (hB.of_linearEquiv (Submodule.quotientEquivOfIsCompl A B hAB).symm)

section Filtration

variable (Fl : ℕ → Submodule C G) (hanti : ∀ m, Fl (m + 1) ≤ Fl m)

/-- The layer `F_m / F_{m+1}` as a quotient of `F_m`. -/
def layerEquiv (m : ℕ) :
    (Fl m ⧸ (Fl (m + 1)).comap (Fl m).subtype) ≃ₗ[C] (Fl m).map (Fl (m + 1)).mkQ :=
  (Submodule.quotEquivOfEq _ _ (by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
    (((Fl (m + 1)).mkQ ∘ₗ (Fl m).subtype).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype])))

include hanti in
theorem of_filtration_step (m : ℕ) (hm : IsRightOrthogonal C L (Fl (m + 1)))
    (hlay : IsRightOrthogonal C L ((Fl m).map (Fl (m + 1)).mkQ)) :
    IsRightOrthogonal C L (Fl m) :=
  of_submodule (S := (Fl (m + 1)).comap (Fl m).subtype)
    (hm.of_linearEquiv (Submodule.comapSubtypeEquivOfLe (hanti m)).symm)
    (hlay.of_linearEquiv (layerEquiv Fl m).symm)

include hanti in
/-- **The top of a finite filtration with right orthogonal layers is right orthogonal**: if
`F_n = 0` and every layer `F_m / F_{m+1}`, `m < n`, is right orthogonal to `L`, then so is `F_0`. -/
theorem of_filtration_zero (n : ℕ) (hn : Fl n = ⊥)
    (hlay : ∀ m, m < n → IsRightOrthogonal C L ((Fl m).map (Fl (m + 1)).mkQ)) :
    IsRightOrthogonal C L (Fl 0) := by
  have key : ∀ d, d ≤ n → IsRightOrthogonal C L (Fl (n - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, hn]
      exact of_subsingleton
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hnd : n - d = n - (d + 1) + 1 := by omega
      rw [hnd] at h1
      exact of_filtration_step Fl hanti _ h1 (hlay _ (by omega))
  have h := key n le_rfl
  rwa [Nat.sub_self] at h

include hanti in
/-- **Right orthogonality is closed under finite filtrations**: if `G = F_0 ⊇ F_1 ⊇ … ⊇ F_n = 0`
and every layer `F_m / F_{m+1}`, `m < n`, is right orthogonal to `L`, then so is `G`. -/
theorem of_filtration (n : ℕ) (h0 : Fl 0 = ⊤) (hn : Fl n = ⊥)
    (hlay : ∀ m, m < n → IsRightOrthogonal C L ((Fl m).map (Fl (m + 1)).mkQ)) :
    IsRightOrthogonal C L G := by
  have h := of_filtration_zero Fl hanti n hn hlay
  rw [h0] at h
  exact h.of_linearEquiv Submodule.topEquiv

end Filtration

end IsRightOrthogonal

end Categorification

end
