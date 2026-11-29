/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CartanPairing

/-!
# The Cartan map `K₀(A-proj) → G₀(A-mod)`

For a finite-dimensional algebra `A`, the **Cartan map** sends the class of a finitely generated
projective module to its class among finitely generated modules (`cartanMap`). Paired with
`G₀` through `⟨P, M⟩ = dim_k Hom_A(P, M)` (`cartanPairing`), it gives the form
`⟨P, Q⟩ = dim_k Hom_A(P, Q)` on projective classes (`cartanPairing_cartanMap`). An exact functor
that preserves projectives commutes with the Cartan map (`map_cartanMap`).

These are the steps used by Kang–Kashiwara (arXiv:1102.4677v4, §6) and Webster
(arXiv:1309.3796v3, §3.4) to compare the Grothendieck groups of projective and of all finitely
generated modules over cyclotomic KLR algebras.
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits _root_.Module

universe u

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [IsNoetherianRing A]
  [IsArtinianRing A]

/-- `[P] ∈ G₀` for a finitely generated projective `P`. -/
abbrev _root_.Categorification.FGProj.toFG {k : Type u} [Field k] {A : Type u} [Ring A]
    [Algebra k A] (P : FGProj k A) : FGModuleCat A :=
  FGModuleCat.of A P.carrier

/-- **The Cartan map** `ProjK0 k A → G₀(A)`, `[P] ↦ [P]`. -/
def cartanMap : ProjK0 k A →+ AbelianK0 (FGModuleCat A) :=
  ProjK0.lift (fun P => AbelianK0.of P.toFG)
    (fun _ _ e => AbelianK0.of_eq_of_iso e.toFGModuleCatIso)
    (fun P Q => (fgK0Equiv A).injective (by
      rw [map_add, fgK0Equiv_of, fgK0Equiv_of, fgK0Equiv_of]
      simp only [fgFactors, ← map_add]
      congr 1
      exact compositionFactors_eq_of_exact (LinearMap.inl A P.carrier Q.carrier)
        (LinearMap.snd A P.carrier Q.carrier) LinearMap.inl_injective LinearMap.snd_surjective
        Function.Exact.inl_snd (isFiniteLength_fg P.toFG) (isFiniteLength_fg Q.toFG)))

variable {k A}

@[simp] theorem cartanMap_of (P : FGProj k A) :
    cartanMap k A (ProjK0.of P) = AbelianK0.of P.toFG :=
  ProjK0.lift_of _ _ _ P

variable [FiniteDimensional k A]

/-- **The Cartan form**: `⟨[P], c[Q]⟩ = dim_k Hom_A(P, Q)`. -/
theorem cartanPairing_cartanMap (P Q : FGProj k A) :
    cartanPairing k A (ProjK0.of P) (cartanMap k A (ProjK0.of Q)) = homDim P Q.carrier := by
  rw [cartanMap_of, cartanPairing_of]

omit [FiniteDimensional k A] in
/-- **An exact functor preserving projectives commutes with the Cartan map**: if
`F : A-mod → B-mod` is exact and `φ : ProjK0 k A → ProjK0 k B` sends `[P]` to the class of a
projective module isomorphic to `F P`, then `[F] ∘ c = c ∘ φ`. -/
theorem map_cartanMap {B : Type u} [Ring B] [Algebra k B] [IsNoetherianRing B]
    [IsArtinianRing B]
    (F : FGModuleCat A ⥤ FGModuleCat B) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (φ : ProjK0 k A →+ ProjK0 k B) (G : FGProj k A → FGProj k B)
    (hφ : ∀ P, φ (ProjK0.of P) = ProjK0.of (G P))
    (hG : ∀ P, Nonempty (F.obj P.toFG ≅ (G P).toFG))
    (x : ProjK0 k A) :
    AbelianK0.map F (cartanMap k A x) = cartanMap k B (φ x) := by
  induction x using ProjK0.induction_on with
  | of P =>
    rw [cartanMap_of, AbelianK0.map_of, hφ, cartanMap_of]
    exact AbelianK0.of_eq_of_iso (hG P).some
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | neg x hx => rw [map_neg, map_neg, hx, map_neg, map_neg]

end Categorification.TensorProductCategorification
