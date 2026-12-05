/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.EndCornerPart
import Categorification.Algebra.ExtensionClosed

/-!
# Transporting a corner along a linear isomorphism

Let `ψ` be a non-unital action of `R` on `V` and `Φ : V ≃ W` a `k`-linear isomorphism. The
conjugate action `Φ ψ(-) Φ⁻¹` on `W` (`conjEnd`) has an `R`-linearly isomorphic corner
(`endCornerConjEquiv`), and the corner pieces of a `ψ`-stable submodule `F` and of its image
`Φ F` correspond (`endCornerSubConjEquiv`).

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, this moves the window
corner of a suffix-fixed outer Mackey term from the cut at the end of the window to the cut of
the outer Mackey decomposition.
-/

universe u

noncomputable section

namespace Categorification

variable {k : Type*} [CommRing k] {R : Type u} [Ring R] {V W : Type u} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] (ψ : R →ₙ+* Module.End k V) (Φ : V ≃ₗ[k] W)

theorem endCornerSub_congr {ε : Module.End k V} {hcomm : ∀ g, ε * ψ g = ψ g * ε}
    {hone : ψ 1 * ε = ε} {F F' : Submodule k V} (hF : ∀ g : R, ∀ v ∈ F, ψ g v ∈ F)
    (hF' : ∀ g : R, ∀ v ∈ F', ψ g v ∈ F') (h : F = F') :
    endCornerSub ψ ε hcomm hone F hF = endCornerSub ψ ε hcomm hone F' hF' := by
  subst h
  rfl

/-- **The conjugate of a non-unital action along a linear isomorphism.** -/
def conjEnd : R →ₙ+* Module.End k W where
  toFun g := Φ.toLinearMap ∘ₗ ψ g ∘ₗ Φ.symm.toLinearMap
  map_mul' g g' := LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_mul, Module.End.mul_apply,
      LinearEquiv.symm_apply_apply]
  map_zero' := LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_zero, LinearMap.zero_apply]
  map_add' g g' := LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, LinearMap.add_apply]

theorem conjEnd_apply (g : R) (y : W) : conjEnd ψ Φ g y = Φ (ψ g (Φ.symm y)) := rfl

theorem conjEnd_apply_map (g : R) (v : V) : conjEnd ψ Φ g (Φ v) = Φ (ψ g v) := by
  rw [conjEnd_apply, LinearEquiv.symm_apply_apply]

variable (e : R) (hcomm : ∀ g, ψ e * ψ g = ψ g * ψ e) (hone : ψ 1 * ψ e = ψ e)

include hcomm in
theorem conjEnd_comm (g : R) : conjEnd ψ Φ e * conjEnd ψ Φ g = conjEnd ψ Φ g * conjEnd ψ Φ e := by
  rw [← map_mul, ← map_mul]
  refine LinearMap.ext fun y => ?_
  rw [conjEnd_apply, conjEnd_apply, map_mul, map_mul, hcomm g]

include hone in
theorem conjEnd_one_mul : conjEnd ψ Φ 1 * conjEnd ψ Φ e = conjEnd ψ Φ e := by
  rw [← map_mul]
  refine LinearMap.ext fun y => ?_
  rw [conjEnd_apply, conjEnd_apply, map_mul, hone]

/-- **The corner of the conjugate action is the image of the corner.** -/
def endCornerConjEquiv :
    EndCornerPart ψ (ψ e) hcomm hone ≃ₗ[R]
      EndCornerPart (conjEnd ψ Φ) (conjEnd ψ Φ e) (conjEnd_comm ψ Φ e hcomm)
        (conjEnd_one_mul ψ Φ e hone) where
  toFun x := EndCornerPart.mk (Φ x.val) ((conjEnd_apply_map ψ Φ e x.val).trans
    (congrArg Φ x.prop))
  invFun y := EndCornerPart.mk (Φ.symm y.val) (by
    have h := congrArg Φ.symm y.prop
    rw [conjEnd_apply, LinearEquiv.symm_apply_apply] at h
    exact h)
  map_add' x y := EndCornerPart.ext (map_add Φ x.val y.val)
  map_smul' g x := EndCornerPart.ext (conjEnd_apply_map ψ Φ g x.val).symm
  left_inv x := EndCornerPart.ext (Φ.symm_apply_apply x.val)
  right_inv y := EndCornerPart.ext (Φ.apply_symm_apply y.val)

theorem endCornerConjEquiv_val (x : EndCornerPart ψ (ψ e) hcomm hone) :
    (endCornerConjEquiv ψ Φ e hcomm hone x).val = Φ x.val := rfl

theorem map_mem_conjEnd {F : Submodule k V} (hF : ∀ g : R, ∀ v ∈ F, ψ g v ∈ F) :
    ∀ g : R, ∀ y ∈ F.map Φ.toLinearMap, conjEnd ψ Φ g y ∈ F.map Φ.toLinearMap := by
  rintro g _ ⟨v, hv, rfl⟩
  exact ⟨ψ g v, hF g v hv, (conjEnd_apply_map ψ Φ g v).symm⟩

/-- **The corner piece of a stable submodule is the corner piece of its image.** -/
def endCornerSubConjEquiv (F : Submodule k V) (hF : ∀ g : R, ∀ v ∈ F, ψ g v ∈ F) :
    endCornerSub ψ (ψ e) hcomm hone F hF ≃ₗ[R]
      endCornerSub (conjEnd ψ Φ) (conjEnd ψ Φ e) (conjEnd_comm ψ Φ e hcomm)
        (conjEnd_one_mul ψ Φ e hone) (F.map Φ.toLinearMap) (map_mem_conjEnd ψ Φ hF) :=
  ((endCornerConjEquiv ψ Φ e hcomm hone).submoduleMap _).trans (LinearEquiv.ofEq _ _ (by
    ext y
    rw [mem_endCornerSub]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨v, hv, he⟩
      refine ⟨(endCornerConjEquiv ψ Φ e hcomm hone).symm y, ?_,
        (endCornerConjEquiv ψ Φ e hcomm hone).apply_symm_apply y⟩
      change Φ.symm y.val ∈ F
      rw [← he]
      change Φ.symm (Φ v) ∈ F
      rw [LinearEquiv.symm_apply_apply]
      exact hv))

section KerKilled

open IsRightOrthogonal

variable {Rb : Type u} [Ring Rb] (ρ : R →+* Rb) (hρ : Function.Surjective ρ)
  (hV : ∀ a, ρ a = 0 → ∀ x : EndCornerPart ψ (ψ e) hcomm hone, a • x = 0)

include hV in
/-- The kernel of `ρ` kills the corner of the conjugate action when it kills the corner. -/
theorem conjEnd_ker_smul (a : R) (ha : ρ a = 0)
    (x : EndCornerPart (conjEnd ψ Φ) (conjEnd ψ Φ e) (conjEnd_comm ψ Φ e hcomm)
      (conjEnd_one_mul ψ Φ e hone)) : a • x = 0 := by
  let E := endCornerConjEquiv ψ Φ e hcomm hone
  have h0 : a • E.symm x = 0 := hV a ha (E.symm x)
  rw [← E.apply_symm_apply x, ← E.map_smul, h0, map_zero]

variable {Orth : ∀ (G : Type u) [AddCommGroup G] [Module Rb G], Prop}
  (hOrth : ExtensionClosed Rb Orth)

include hOrth in
/-- **An extension-closed property of a corner piece is that of the corner piece of its
image.** -/
theorem kerKilled_endCornerSub_of_conj {F : Submodule k V} (hF : ∀ g : R, ∀ v ∈ F, ψ g v ∈ F)
    {F' : Submodule k W} (hF' : ∀ g : R, ∀ y ∈ F', conjEnd ψ Φ g y ∈ F')
    (hFF' : F.map Φ.toLinearMap = F')
    (h :
      letI := moduleOfKerKilled ρ hρ (endCornerSub (conjEnd ψ Φ) (conjEnd ψ Φ e)
          (conjEnd_comm ψ Φ e hcomm) (conjEnd_one_mul ψ Φ e hone) F' hF')
        (ker_smul_submodule _ (conjEnd_ker_smul ψ Φ e hcomm hone ρ hV))
      Orth (endCornerSub (conjEnd ψ Φ) (conjEnd ψ Φ e)
        (conjEnd_comm ψ Φ e hcomm) (conjEnd_one_mul ψ Φ e hone) F' hF')) :
    letI := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone F hF)
      (ker_smul_submodule _ hV)
    Orth (endCornerSub ψ (ψ e) hcomm hone F hF) :=
  hOrth.kerKilled_of_linearEquiv _ _
    ((endCornerSubConjEquiv ψ Φ e hcomm hone F hF).trans
      (LinearEquiv.ofEq _ _ (endCornerSub_congr _ _ hF' hFF'))).symm h

end KerKilled

end Categorification
