/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.TensorCoproductWords
import Categorification.WeightedKLR.RedStrands.TensorSplit

/-!
# Splitting the bar-coproduct tensor product into two blocks

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.7: the
ordered tensor product `V^{λ_1} ⊗ ⋯ ⊗ V^{λ_n}` with Webster's coproduct, the bar coproduct
`Δ̄(u) = \overline{Δ(ū)}` (`barComul`), appended one factor at a time
(`barTensorRepresentation`). This is the action in which the ordinary tensor-word vectors
`barOrdinaryWord` of the word characters of standard modules are computed.

Splitting off the first `a` factors (`tensorSplit`) identifies the action of `λ = (λ_1, …,
λ_{a+b})` with the `Δ̄`-action on the tensor product of the two blocks
(`intertwines_barTensorSplit`), by coassociativity of `Δ̄` (`barCoproductAlgHom_coassoc`). On a
split vector `x ⊗ y` with `y` of weight `μ`, `F_i` acts by
`v^{μ(k̃_i)} F_i x ⊗ y + x ⊗ F_i y` (`tensorSplit_barTensorRepresentation_F`), the two-block
form of `barTensorRepresentation_F_append`. This is the input for the word character of a
partial standardization with several red strands in the second block (§5.1), in particular
of `𝕊_+` with the block `(μ, μ*)` in the proof of Proposition 7.20.

## Main definitions

* `barCoproductAlgHom`: `Δ̄` as an algebra map.

## Main results

* `barCoproductAlgHom_coassoc`, `counit_rTensor_barCoproductAlgHom`.
* `intertwines_assoc_of_coassoc`: the associator intertwines the iterated actions of a
  coassociative coproduct.
* `intertwines_barTensorSplitLast`, `intertwines_barTensorSplit`.
* `tensorSplit_barTensorRepresentation_F`.
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop
open scoped TensorProduct

local notation "𝕂" => RatFunc ℚ
local notation "q" => (RatFunc.X : RatFunc ℚ)
private local instance barSplitNeZero : NeZero q := ⟨RatFunc.X_ne_zero⟩

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y}

local notation "𝕌" => LieLean.QuantumGroup R q
local notation "ρ̄" => barTensorRepresentation

/-- Webster's coproduct `Δ̄(u) = \overline{Δ(ū)}` (`barComul`) as an algebra map. -/
def barCoproductAlgHom : 𝕌 →ₐ[𝕂] 𝕌 ⊗[𝕂] 𝕌 :=
  { barComul R with commutes' := barComul_algebraMap R }

local notation "Δ̄" => barCoproductAlgHom (R := R)

@[simp] theorem barCoproductAlgHom_apply (u : 𝕌) : Δ̄ u = barComul R u := rfl

/-- **Coassociativity of the bar coproduct.** -/
theorem barCoproductAlgHom_coassoc :
    (Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 𝕌 𝕌 𝕌).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ̄ (.id 𝕂 _)).comp Δ̄) =
      (Algebra.TensorProduct.map (.id 𝕂 _) Δ̄).comp Δ̄ := by
  ext i <;> simp [barComul_E, barComul_F, barComul_K, TensorProduct.add_tmul,
    TensorProduct.tmul_add, Algebra.TensorProduct.one_def, add_assoc]

/-- The counit on the second factor of the bar coproduct. -/
theorem counit_rTensor_barCoproductAlgHom :
    (Algebra.TensorProduct.map (.id 𝕂 𝕌) (counit R q)).comp Δ̄ =
      (Algebra.TensorProduct.rid 𝕂 𝕂 𝕌).symm.toAlgHom := by
  ext i <;> simp [barComul_E, barComul_F, barComul_K]

section Assoc

variable {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [Module 𝕂 M₁] [AddCommMonoid M₂] [Module 𝕂 M₂]
  [AddCommMonoid M₃] [Module 𝕂 M₃]

/-- The associator `(M₁ ⊗ M₂) ⊗ M₃ ≃ M₁ ⊗ (M₂ ⊗ M₃)` intertwines the two iterated actions of
any coassociative coproduct `δ` (for `δ = Δ` this is `intertwines_assoc`). -/
theorem intertwines_assoc_of_coassoc (δ : 𝕌 →ₐ[𝕂] 𝕌 ⊗[𝕂] 𝕌)
    (hδ : (Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 𝕌 𝕌 𝕌).toAlgHom.comp
        ((Algebra.TensorProduct.map δ (.id 𝕂 _)).comp δ) =
      (Algebra.TensorProduct.map (.id 𝕂 _) δ).comp δ)
    (ρ₁ : 𝕌 →ₐ[𝕂] Module.End 𝕂 M₁) (ρ₂ : 𝕌 →ₐ[𝕂] Module.End 𝕂 M₂)
    (ρ₃ : 𝕌 →ₐ[𝕂] Module.End 𝕂 M₃) :
    Intertwines ((pairRep ((pairRep ρ₁ ρ₂).comp δ) ρ₃).comp δ)
      ((pairRep ρ₁ ((pairRep ρ₂ ρ₃).comp δ)).comp δ)
      (TensorProduct.assoc 𝕂 M₁ M₂ M₃).toLinearMap := by
  intro u z
  have hL : ∀ w : (𝕌 ⊗[𝕂] 𝕌) ⊗[𝕂] 𝕌, ∀ z : (M₁ ⊗[𝕂] M₂) ⊗[𝕂] M₃,
      TensorProduct.assoc 𝕂 M₁ M₂ M₃
          (pairRep (pairRep ρ₁ ρ₂) ρ₃ w z) =
        pairRep ρ₁ (pairRep ρ₂ ρ₃) (Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 𝕌 𝕌 𝕌 w)
          (TensorProduct.assoc 𝕂 M₁ M₂ M₃ z) := by
    intro w z
    induction w using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul st c =>
      induction st using TensorProduct.inductionOn with
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hs, ht]
      | tmul a b =>
        induction z using TensorProduct.inductionOn with
        | add z z' hz hz' => simp only [map_add, hz, hz']
        | tmul xy w =>
          induction xy using TensorProduct.inductionOn with
          | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
          | tmul x y => simp
  have h1 : (pairRep ((pairRep ρ₁ ρ₂).comp δ) ρ₃) (δ u) =
      pairRep (pairRep ρ₁ ρ₂) ρ₃ (Algebra.TensorProduct.map δ (AlgHom.id 𝕂 𝕌) (δ u)) :=
    pairRep_comp_left _ _ _ _
  have h2 : ∀ t : 𝕌 ⊗[𝕂] 𝕌, pairRep ρ₁ ((pairRep ρ₂ ρ₃).comp δ) t =
      pairRep ρ₁ (pairRep ρ₂ ρ₃) (Algebra.TensorProduct.map (AlgHom.id 𝕂 𝕌) δ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp [pairRep]
  have hc : Algebra.TensorProduct.assoc 𝕂 𝕂 𝕂 𝕌 𝕌 𝕌
      (Algebra.TensorProduct.map δ (AlgHom.id 𝕂 𝕌) (δ u)) =
        Algebra.TensorProduct.map (AlgHom.id 𝕂 𝕌) δ (δ u) :=
    congrArg (fun φ : 𝕌 →ₐ[𝕂] 𝕌 ⊗[𝕂] (𝕌 ⊗[𝕂] 𝕌) ↦ φ u) hδ
  simp only [AlgHom.comp_apply, LinearEquiv.coe_coe]
  rw [h1, hL, hc, h2]

end Assoc

/-- On `M ⊗ ⨂_∅`, the `Δ̄`-action is the action on `M`. -/
theorem pairRep_barCoproduct_empty {M : Type*} [AddCommMonoid M] [Module 𝕂 M]
    (ρM : 𝕌 →ₐ[𝕂] Module.End 𝕂 M) (w₀ : Fin 0 → Dom R) (u : 𝕌) (x : M)
    (e : TensorSpace w₀) :
    pairRep ρM (ρ̄ w₀) (Δ̄ u) (x ⊗ₜ[𝕂] e) = ρM u x ⊗ₜ[𝕂] e := by
  have key : ∀ t : 𝕌 ⊗[𝕂] 𝕌, pairRep ρM (ρ̄ w₀) t (x ⊗ₜ[𝕂] e) =
      ρM (Algebra.TensorProduct.rid 𝕂 𝕂 𝕌
        (Algebra.TensorProduct.map (AlgHom.id 𝕂 𝕌) (counit R q) t)) x ⊗ₜ[𝕂] e := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, TensorProduct.add_tmul]
    | tmul a b =>
      rw [pairRep_tmul, show ρ̄ w₀ b e = counit R q b • e from rfl,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul,
        map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hc := congrArg (fun φ : 𝕌 →ₐ[𝕂] 𝕌 ⊗[𝕂] 𝕂 ↦ φ u) (counit_rTensor_barCoproductAlgHom (R := R))
  simp only [AlgHom.comp_apply] at hc
  rw [key, hc]
  simp

/-- The `Δ̄`-action of `n + 1` factors is the `Δ̄`-action on the first `n` and the last. -/
theorem intertwines_barTensorSplitLast {n : ℕ} (wt : Fin (n + 1) → Dom R) :
    Intertwines (ρ̄ wt)
      ((pairRep (ρ̄ fun j : Fin n ↦ wt j.castSucc)
        (Algebra.lsmul 𝕂 𝕂 (IrreducibleModule R q (wt (Fin.last n)).1))).comp Δ̄)
      (tensorSplitLast wt).toLinearMap := fun u z ↦ by
  change tensorSplitLast wt ((tensorSplitLast wt).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- `tensorSplit` with `b + 1` factors in the second block, through the last split, the split
with `b` factors and the associator (the factorization used for `intertwines_tensorSplit`).
The statement identifies `Fin (a + (b + 1))` with `Fin ((a + b) + 1)` definitionally. -/
theorem tensorSplit_succ_eq {a b : ℕ} (wt : Fin (a + (b + 1)) → Dom R) :
    (tensorSplit wt).toLinearMap =
      (TensorProduct.map LinearMap.id
          (tensorSplitLast (fun i : Fin (b + 1) ↦ wt (Fin.natAdd a i))).symm.toLinearMap) ∘ₗ
        (TensorProduct.assoc 𝕂 _ _ _).toLinearMap ∘ₗ
        (TensorProduct.map (tensorSplit (fun j : Fin (a + b) ↦ wt j.castSucc)).toLinearMap
          LinearMap.id) ∘ₗ (tensorSplitLast (ℓ := a + b) wt).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [tensorSplitLast_tprod, TensorProduct.map_tmul]
  simp only [LinearEquiv.coe_coe, LinearMap.id_apply, tensorSplit_tprod]
  rw [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  congr 1
  simp only [LinearEquiv.coe_coe]
  rw [LinearEquiv.eq_symm_apply, tensorSplitLast_tprod]
  rfl

/-- **The bar tensor split**: `tensorSplit` intertwines the `Δ̄`-action on `λ = (λ_1, …,
λ_{a+b})` with the `Δ̄`-action on the tensor product of the two blocks (coassociativity of
`Δ̄`; the ordinary coproduct case is `intertwines_tensorSplit`). -/
theorem intertwines_barTensorSplit {a : ℕ} : ∀ {b : ℕ} (wt : Fin (a + b) → Dom R),
    Intertwines (ρ̄ wt)
      ((pairRep (ρ̄ fun i : Fin a ↦ wt (Fin.castAdd b i))
        (ρ̄ fun i : Fin b ↦ wt (Fin.natAdd a i))).comp Δ̄)
      (tensorSplit wt).toLinearMap
  | 0, wt => fun u z ↦ by
    simp only [LinearEquiv.coe_coe, AlgHom.comp_apply]
    rw [tensorSplit_zero, tensorSplit_zero, pairRep_barCoproduct_empty]
    rfl
  | b + 1, wt => by
    have ih := intertwines_barTensorSplit (b := b) (fun j : Fin (a + b) ↦ wt j.castSucc)
    have hG := tensorSplit_succ_eq (a := a) wt
    rw [hG]
    exact (((intertwines_barTensorSplitLast (n := a + b) wt).comp
      (Intertwines.restrict (Intertwines.tensorMap ih (Intertwines.id _)) Δ̄)).comp
      (intertwines_assoc_of_coassoc Δ̄ barCoproductAlgHom_coassoc _ _ _)).comp
      (Intertwines.restrict (Intertwines.tensorMap (Intertwines.id _)
        (intertwines_barTensorSplitLast (fun i : Fin (b + 1) ↦ wt (Fin.natAdd a i))).symm) Δ̄)

/-- **`F_i` on a split vector** (the two-block form of `barTensorRepresentation_F_append`):
if `y` has weight `μ` for the `Δ̄`-action of the second block, then
`F_i (x ⊗ y) = v^{μ(k̃_i)} F_i x ⊗ y + x ⊗ F_i y`. -/
theorem tensorSplit_barTensorRepresentation_F {a b : ℕ} (wt : Fin (a + b) → Dom R) (i : I)
    (x : TensorSpace (fun j : Fin a ↦ wt (Fin.castAdd b j)))
    (y : TensorSpace (fun j : Fin b ↦ wt (Fin.natAdd a j))) {μ : Y →+ ℤ}
    (hy : ∀ ν : Y, ρ̄ (fun j : Fin b ↦ wt (Fin.natAdd a j)) (K R q ν) y = q ^ μ ν • y) :
    tensorSplit wt (ρ̄ wt (F R q i) ((tensorSplit wt).symm (x ⊗ₜ y))) =
      q ^ μ (ktilde R i) • (ρ̄ _ (F R q i) x ⊗ₜ y) + x ⊗ₜ ρ̄ _ (F R q i) y := by
  have h := intertwines_barTensorSplit wt (F R q i) ((tensorSplit wt).symm (x ⊗ₜ y))
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, AlgHom.comp_apply,
    barCoproductAlgHom_apply, barComul_F, map_add, LinearMap.add_apply, pairRep_tmul,
    map_one, Module.End.one_apply] at h
  rw [h, hy, TensorProduct.tmul_smul]

end Categorification.Stendhal.FirstWeight
