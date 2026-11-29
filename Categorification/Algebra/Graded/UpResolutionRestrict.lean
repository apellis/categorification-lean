/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.UpResolution

/-!
# Transport of up-resolutions along a graded isomorphism of algebras

For a `k`-algebra isomorphism `σ : A ≃ₐ[k] A'` whose inverse preserves degrees, a
finite-dimensional graded `A`-module is a graded `A'`-module through `σ⁻¹`, with the same
grading (`GFin.restrict`, the analogue of `GProj.restrict`). Restriction carries short exact
sequences, isomorphisms and projective modules to the same, hence up-resolutions to
up-resolutions with the same bound (`GFin.UpResolution.restrict`).

This is used to move a resolution between the algebras `T^λ_{θ}` of two equal weights
`θ = θ'` that are not definitionally equal, as in the inductive step of B. Webster,
*Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.6.

## Main definitions

* `GFin.restrict σ hσ M` : `M` as a graded `A'`-module.
* `GFin.ShortExact.restrict`, `GFin.Iso.restrict` : restriction of a short exact sequence and of
  an isomorphism.
* `GFin.UpResolution.restrict` : restriction of an up-resolution.
-/

universe u

noncomputable section

namespace Categorification.Graded

open DirectSum

variable {k : Type u} [Field k] {A A' : Type u} [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] {𝒜 : ℤ → Submodule k A} {𝒜' : ℤ → Submodule k A'}
  (σ : A ≃ₐ[k] A') (hσ : ∀ ⦃d : ℤ⦄ ⦃a : A'⦄, a ∈ 𝒜' d → σ.symm a ∈ 𝒜 d)

namespace GFin

/-- `M` as a finite-dimensional graded `A'`-module, through `σ⁻¹`, with the same grading. -/
def restrict (M : GFin 𝒜) : GFin 𝒜' :=
  letI : Module A' M.carrier := Module.compHom M.carrier (σ.symm : A' →+* A)
  { carrier := M.carrier
    module := Module.compHom M.carrier (σ.symm : A' →+* A)
    isScalarTower := ⟨fun c a x => by
      show σ.symm (c • a) • x = c • (σ.symm a • x)
      rw [map_smul, smul_assoc]⟩
    grading := M.grading
    decomposition := M.decomposition
    gradedSMul := ⟨fun _ _ _ _ ha hx => M.gradedSMul.smul_mem (hσ ha) hx⟩
    finiteDimensional := M.finiteDimensional }

theorem restrict_carrier (M : GFin 𝒜) : (restrict σ hσ M).carrier = M.carrier := rfl

theorem restrict_grading (M : GFin 𝒜) : (restrict σ hσ M).grading = M.grading := rfl

theorem restrict_smul (M : GFin 𝒜) (a : A') (x : (restrict σ hσ M).carrier) :
    a • x = (σ.symm a • (show M.carrier from x) : M.carrier) := rfl

/-- An `A`-linear map, as an `A'`-linear map between the restrictions. -/
def restrictMap {M N : GFin 𝒜} (f : M.carrier →ₗ[A] N.carrier) :
    (restrict σ hσ M).carrier →ₗ[A'] (restrict σ hσ N).carrier where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := f.map_smul (σ.symm a) x

theorem restrictMap_apply {M N : GFin 𝒜} (f : M.carrier →ₗ[A] N.carrier) (x : M.carrier) :
    restrictMap σ hσ f x = f x := rfl

/-- Restriction of a degree-preserving isomorphism. -/
def Iso.restrict {M N : GFin 𝒜} (e : M.Iso N) : (restrict σ hσ M).Iso (restrict σ hσ N) where
  toLinearEquiv :=
    { e.toLinearEquiv.toAddEquiv with
      map_smul' := fun a x => e.toLinearEquiv.map_smul (σ.symm a) x }
  map_mem' _ _ hx := e.map_mem' hx
  symm_map_mem' _ _ hy := e.symm_map_mem' hy

/-- Restriction of a short exact sequence. -/
def ShortExact.restrict {K M N : GFin 𝒜} (S : ShortExact K M N) :
    ShortExact (restrict σ hσ K) (restrict σ hσ M) (restrict σ hσ N) where
  f := restrictMap σ hσ S.f
  g := restrictMap σ hσ S.g
  preservesGrading_f _ _ hx := S.preservesGrading_f hx
  preservesGrading_g _ _ hx := S.preservesGrading_g hx
  injective := S.injective
  surjective := S.surjective
  exact := S.exact

/-- The restriction of a projective module is projective. -/
theorem projective_restrict (M : GFin 𝒜) [Module.Projective A M.carrier] :
    Module.Projective A' (restrict σ hσ M).carrier := by
  have := RingHomInvPair.of_ringEquiv σ.toRingEquiv
  have := RingHomInvPair.of_ringEquiv_symm σ.toRingEquiv
  let e : M.carrier ≃ₛₗ[(σ.toRingEquiv : A →+* A')] (restrict σ hσ M).carrier :=
    { AddEquiv.refl M.carrier with
      map_smul' := fun a x => by
        show a • x = σ.symm (σ a) • x
        rw [AlgEquiv.symm_apply_apply] }
  exact Module.Projective.of_equiv e

/-- A degree-preserving additive isomorphism `M ≅ N`, semilinear along `σ`, is an isomorphism
`restrict σ M ≅ N`. -/
def restrictIsoOfSemilinear (M : GFin 𝒜) (N : GFin 𝒜') (e : M.carrier ≃+ N.carrier)
    (he : ∀ (a : A) (x : M.carrier), e (a • x) = σ a • e x)
    (hg : ∀ ⦃d : ℤ⦄ ⦃x : M.carrier⦄, x ∈ M.grading d → e x ∈ N.grading d)
    (hg' : ∀ ⦃d : ℤ⦄ ⦃y : N.carrier⦄, y ∈ N.grading d → e.symm y ∈ M.grading d) :
    (restrict σ hσ M).Iso N where
  toLinearEquiv :=
    { e with
      map_smul' := fun a x =>
        (he (σ.symm a) x).trans (congrArg (· • e x) (σ.apply_symm_apply a)) }
  map_mem' _ _ hx := hg hx
  symm_map_mem' _ _ hy := hg' hy

/-- Restricting along `σ` and then along `σ⁻¹` gives back `M`. -/
def restrictSymmRestrictIso (hσ' : ∀ ⦃d : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 d → σ.symm.symm a ∈ 𝒜' d)
    (M : GFin 𝒜) : (restrict σ.symm hσ' (restrict σ hσ M)).Iso M :=
  restrictIsoOfSemilinear σ.symm hσ' (restrict σ hσ M) M (AddEquiv.refl _) (fun _ _ => rfl)
    (fun _ _ hx => hx) (fun _ _ hy => hy)

namespace UpResolution

/-- **Restriction of an up-resolution** along a graded algebra isomorphism, with the same
bound. Its terms are the restricted terms. -/
def restrict {N : GFin 𝒜} {c : ℤ} (R : UpResolution N c) :
    UpResolution (GFin.restrict σ hσ N) c where
  syz n := GFin.restrict σ hσ (R.syz n)
  term n := GFin.restrict σ hσ (R.term n)
  projective n := haveI := R.projective n; projective_restrict σ hσ (R.term n)
  iso := R.iso.restrict σ hσ
  ses n := (R.ses n).restrict σ hσ
  vanish n j hj := R.vanish n j hj

theorem restrict_term {N : GFin 𝒜} {c : ℤ} (R : UpResolution N c) (n : ℕ) :
    (R.restrict σ hσ).term n = GFin.restrict σ hσ (R.term n) := rfl

end UpResolution

end GFin

end Categorification.Graded
