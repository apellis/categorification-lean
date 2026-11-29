/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.InductionAlongResolution
import Categorification.Algebra.Graded.UpResolutionRestrict
import Categorification.WeightedKLR.Induction.K0

/-!
# Graded induction and restriction of sums and shifts

Graded induction along a degree-preserving map `φ : A → B` commutes with direct sums
(`GFin.indAlongProdIso`) and with grading shifts (`GFin.indAlongShiftIso`), and so does
restriction along a graded algebra isomorphism (`GFin.restrictProdIso`, `GFin.restrictShiftIso`).
Restriction takes the cyclic projective `A e` to `A' σ(e)` (`GFin.restrictOfIdempotentIso`).
These identify the terms of induced and transported resolutions, as in B. Webster, *Knot
invariants and higher representation theory*, arXiv:1309.3796v3, proof of Proposition 7.6.
-/

noncomputable section

namespace Categorification.Graded

open DirectSum InductionAlong

universe u

namespace GFin

/-- The shift of an isomorphism of graded modules. -/
def Iso.shiftIso {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} {M N : GFin 𝒜} (e : M.Iso N) (a : ℤ) :
    (M.shift a).Iso (N.shift a) :=
  GradedEquiv.shift e a

section Induction

variable {k : Type u} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  {φ : A →ₙ+* B} {hk : ∀ (c : k) (t : A), φ (c • t) = c • φ t}
  {hφ : ∀ {d : ℤ} {x : A}, x ∈ 𝒜 d → φ x ∈ ℬ d} [Module.Finite k A] [Module.Finite k B]

local notation "ind" => GFin.indAlong 𝒜 ℬ φ hk hφ

/-- **Induction of a direct sum**: `Ind (M ⊕ N) ≅ Ind M ⊕ Ind N`, graded. -/
def indAlongProdIso (M N : GFin 𝒜) : (ind (M.prod N)).Iso ((ind M).prod (ind N)) :=
  GradedEquiv.ofPreserves (IndK.prodEquiv φ M.carrier k N.carrier) fun d x hx => by
    have := GFin.indAlong_map_mem (hk := hk) (hφ := hφ) (M.prod N) ((ind M).prod (ind N)).grading 0
      { toFun := IndK.prodEquiv φ M.carrier k N.carrier
        map_add' := map_add _
        map_smul' := fun c x =>
          ((IndK.prodEquiv φ M.carrier k N.carrier).map_smul (algebraMap k B c) x).trans
            (algebraMap_smul B c _) }
      (fun i j z n hz hn => by
        rw [add_zero]
        exact ⟨GFin.tmul_mem_indAlong M hz hn.1, GFin.tmul_mem_indAlong N hz hn.2⟩) hx
    rw [add_zero] at this
    exact this

/-- **Induction of a shift**: `Ind (M{a}) ≅ (Ind M){a}`, graded. -/
def indAlongShiftIso (M : GFin 𝒜) (a : ℤ) : (ind (M.shift a)).Iso ((ind M).shift a) :=
  GradedEquiv.ofPreserves (LinearEquiv.refl B (IndK k M.carrier φ)) fun d x hx => by
    have := GFin.indAlong_map_mem (hk := hk) (hφ := hφ) (M.shift a) ((ind M).shift a).grading 0
      (LinearMap.id : IndK k M.carrier φ →ₗ[k] IndK k M.carrier φ)
      (fun i j z n hz hn => by
        have h := GFin.tmul_mem_indAlong (hk := hk) (hφ := hφ) M hz
          (show n ∈ M.grading (j - a) from hn)
        change _ ∈ (ind M).grading (i + j + 0 - a)
        rwa [add_zero, add_sub_assoc]) hx
    rw [add_zero] at this
    exact this

end Induction

section Restriction

variable {k : Type u} [Field k] {A A' : Type u} [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] {𝒜 : ℤ → Submodule k A} {𝒜' : ℤ → Submodule k A'}
  (σ : A ≃ₐ[k] A') (hσ : ∀ ⦃d : ℤ⦄ ⦃a : A'⦄, a ∈ 𝒜' d → σ.symm a ∈ 𝒜 d)

/-- Restriction of a direct sum is the direct sum of the restrictions. -/
def restrictProdIso (M N : GFin 𝒜) :
    (restrict σ hσ (M.prod N)).Iso ((restrict σ hσ M).prod (restrict σ hσ N)) where
  toLinearEquiv :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_mem' _ _ hx := hx
  symm_map_mem' _ _ hy := hy

/-- Restriction of a shift is the shift of the restriction. -/
def restrictShiftIso (M : GFin 𝒜) (a : ℤ) :
    (restrict σ hσ (M.shift a)).Iso ((restrict σ hσ M).shift a) where
  toLinearEquiv :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_mem' _ _ hx := hx
  symm_map_mem' _ _ hy := hy

variable [GradedAlgebra 𝒜] [GradedAlgebra 𝒜'] [Module.Finite k A] [Module.Finite k A']
  (hσ' : ∀ ⦃d : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 d → σ a ∈ 𝒜' d)

include hσ' in
/-- **Restriction of `A e`** along `σ` is `A' σ(e)`, graded. -/
def restrictOfIdempotentIso {e : A} (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0) {e' : A'}
    (h : σ e = e') (he' : IsIdempotentElem e') (he0' : e' ∈ 𝒜' 0) :
    (restrict σ hσ (GProj.ofIdempotent e he he0).toGFin).Iso
      (GProj.ofIdempotent e' he' he0').toGFin :=
  restrictIsoOfSemilinear σ hσ _ _
    ({ toFun := fun (x : leftIdeal e) => ⟨σ (x : A), by
        change σ (x : A) * e' = σ (x : A)
        rw [← h, ← map_mul, mem_leftIdeal.1 x.2]⟩
       invFun := fun (y : leftIdeal e') => ⟨σ.symm (y : A'), by
        change σ.symm (y : A') * e = σ.symm (y : A')
        rw [show e = σ.symm e' by rw [← h, AlgEquiv.symm_apply_apply], ← map_mul,
          mem_leftIdeal.1 y.2]⟩
       map_add' := fun x y => Subtype.ext (map_add σ (x : A) y)
       left_inv := fun x => Subtype.ext (σ.symm_apply_apply (x : A))
       right_inv := fun y => Subtype.ext (σ.apply_symm_apply (y : A')) } :
      leftIdeal e ≃+ leftIdeal e')
    (fun a (x : leftIdeal e) => Subtype.ext (map_mul σ a (x : A)))
    (fun _ _ hx => hσ' hx) (fun _ _ hy => hσ hy)

end Restriction

end GFin

end Categorification.Graded
