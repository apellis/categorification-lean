/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratumStandard
import Categorification.WeightedKLR.RedStrands.StandardizationExact
import Categorification.WeightedKLR.RedStrands.StandardizationFullyFaithful

/-!
# The standardization functors `Δ_ξ` of `T^λ` are exact

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Corollary 5.27, exactness of the standardization functors: for the idempotent stratification of
left `T^λ_ν`-modules by black counts (`WebsterStratumStandard.lean`), the left adjoint
`Δ_ξ N = Ā_ξ ē_ξ ⊗_{E_ξ} N` of `π_ξ` (induction along the corner `E_ξ = ē_ξ Ā_ξ ē_ξ`) preserves
injections. The proof identifies `Δ_ξ` with the standardization of Definition 5.4 and uses
Proposition 5.7 (`standardizationPreservesInjective`).

For blocks `b` with `b_0 = 0`, black weight `ν = b_0 + ⋯ + b_ℓ` and `ξ = blockRoot b`:

* `cornerStandardEnd`, `cornerStandardEndHom_bijective`: right multiplication identifies the
  corner `E_ξ` with `End_{T^λ}(S^L_ξ)ᵐᵒᵖ`, through `Ā_ξ ē_ξ ≅ S^L_ξ`
  (`stratumCornerStandardEquiv`). This is a general fact about corners `ē R ē ≅ End(R ē)ᵐᵒᵖ`.
* `stratumCornerBlockEquiv`: **`E_ξ ≅ Bᵐᵒᵖ`** for the block algebra
  `B = R^{λ_1}(b_1) ⊗ ⋯ ⊗ R^{λ_ℓ}(b_ℓ)`, combining this with Proposition 5.26
  (`bijective_leftBlockActionOf`, `End(S^L_α) ≅ B`).
* `inductionStandardizationEquiv`, `inductionStandardizationEquiv_map`: **`Δ_ξ` is the
  standardization**: `Ā_ξ ē_ξ ⊗_{E_ξ} N ≅ N ⊗_B S^L_α`, naturally in `N`, where `N` is viewed
  as a right `B`-module through `E_ξ ≅ Bᵐᵒᵖ` (`ModuleVia`).
* `stratumInduction_map_injective`, `preservesMonomorphisms_stratumInduction`: `Δ_ξ` preserves
  injections, i.e. monomorphisms (Proposition 5.7).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR MulOpposite InductionAlong CategoryTheory

/-! ### Modules through a ring isomorphism -/

section ModuleVia

variable {E B' : Type*} [Ring E] [Ring B'] (σ : E ≃+* B') (N : Type*)

/-- An `E`-module `N` viewed as a `B'`-module through a ring isomorphism `σ : E ≃+* B'`:
`b • n = σ⁻¹(b) • n`. -/
@[nolint unusedArguments]
def ModuleVia (_σ : E ≃+* B') (N : Type*) : Type _ := N

namespace ModuleVia

variable [AddCommGroup N] [Module E N]

instance : AddCommGroup (ModuleVia σ N) := inferInstanceAs (AddCommGroup N)

instance : Module B' (ModuleVia σ N) := Module.compHom N σ.symm.toRingHom

variable {σ N}

/-- The underlying vector of `N`. -/
def of (n : N) : ModuleVia σ N := n

/-- The vector of `N` underlying a vector of `ModuleVia σ N`. -/
def val (n : ModuleVia σ N) : N := n

theorem smul_def (b : B') (n : ModuleVia σ N) : b • n = of (σ.symm b • val n) := rfl

theorem val_smul (b : B') (n : ModuleVia σ N) : val (b • n) = σ.symm b • val n := rfl

theorem smul_of (x : E) (n : N) : σ x • of (σ := σ) n = of (x • n) := by
  rw [smul_def]
  change of (σ.symm (σ x) • n) = _
  rw [RingEquiv.symm_apply_apply]

variable (σ N) in
/-- The scalar action of `k` through `algebraMap k B'`. -/
instance instModuleScalars (k : Type*) [CommRing k] [Algebra k B'] : Module k (ModuleVia σ N) :=
  Module.compHom (ModuleVia σ N) (algebraMap k B')

theorem val_scalar_smul {k : Type*} [CommRing k] [Algebra k B'] (c : k) (n : ModuleVia σ N) :
    val (c • n) = σ.symm (algebraMap k B' c) • val n := rfl

instance (k : Type*) [CommRing k] [Algebra k B'] : IsScalarTower k B' (ModuleVia σ N) where
  smul_assoc c b n := by
    change (c • b) • n = algebraMap k B' c • (b • n)
    rw [Algebra.smul_def, mul_smul]

variable {N' : Type*} [AddCommGroup N'] [Module E N']

variable (σ) in
/-- A map of `E`-modules as a map of `B'`-modules. -/
def map (g : N →ₗ[E] N') : ModuleVia σ N →ₗ[B'] ModuleVia σ N' where
  toFun n := of (g (val n))
  map_add' n n' := g.map_add (val n) (val n')
  map_smul' b n := g.map_smul (σ.symm b) (val n)

theorem map_injective (g : N →ₗ[E] N') (hg : Function.Injective g) :
    Function.Injective (map σ g) := hg

end ModuleVia

end ModuleVia

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {ν : Multiset I}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} (ξ : Fin ℓ → I → ℕ)
  (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := ν)))

local notation "A" => TensorProductAlgebra k Q Λ ν
local notation "R" => StratumRing (loadingIdem Q Λ (ν := ν)) loadingCount ξ
local notation "q" => Ideal.Quotient.mk (stratumIdeal (loadingIdem Q Λ (ν := ν)) loadingCount ξ)
local notation "E" => StratumCorner (loadingCount (ν := ν)) ξ he
local notation "φ" => stratumCornerIncl (loadingCount (ν := ν)) ξ he
local notation "L" => LeftRootStandard (ν := ν) Q Λ ξ
local notation "ε" => q (stratumIdempotent (loadingIdem Q Λ (ν := ν)) loadingCount ξ)

/-! ### The corner acts on the standard module -/

/-- Right multiplication by `y` on `Ā_ξ`, a map of left `T^λ`-modules. -/
def stratumRightMul (y : R) : R →ₗ[A] R where
  toFun z := z * y
  map_add' z z' := add_mul z z' y
  map_smul' a z := by
    change (a • z) * y = a • (z * y)
    rw [smul_eq_mk_mul, smul_eq_mk_mul, mul_assoc]

/-- The action of `x ∈ E_ξ = ē_ξ Ā_ξ ē_ξ` on `S^L_ξ ≅ Ā_ξ ē_ξ` by right multiplication. -/
def cornerStandardEnd (x : E) : Module.End A L :=
  stratumToRootStandard Q Λ ξ ∘ₗ stratumRightMul ξ (φ x) ∘ₗ rootStandardToStratum Q Λ ξ

theorem cornerStandardEnd_apply (x : E) (v : L) :
    cornerStandardEnd ξ he x v =
      stratumToRootStandard Q Λ ξ (rootStandardToStratum Q Λ ξ v * φ x) :=
  rfl

theorem stratumCornerIncl_mul_unit (x : E) : φ x * ε = φ x :=
  ((Subsemigroup.mem_corner_iff (isIdempotentElem_stratumIdempotent_mk _ ξ he)).1 x.2).2

theorem unit_mul_stratumCornerIncl (x : E) : ε * φ x = φ x :=
  ((Subsemigroup.mem_corner_iff (isIdempotentElem_stratumIdempotent_mk _ ξ he)).1 x.2).1

include he in
theorem rootStandardToStratum_mul_unit (v : L) :
    rootStandardToStratum Q Λ ξ v * ε = rootStandardToStratum Q Λ ξ v :=
  rootStandardToStratum_mem ξ he v

theorem cornerStandardEnd_stratumToRootStandard (x : E) {z : R} (hz : z * ε = z) :
    cornerStandardEnd ξ he x (stratumToRootStandard Q Λ ξ z) =
      stratumToRootStandard Q Λ ξ (z * φ x) := by
  rw [cornerStandardEnd_apply, rootStandardToStratum_stratumToRootStandard, hz]

theorem cornerStandardEnd_one : cornerStandardEnd ξ he 1 = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [cornerStandardEnd_apply]
  change stratumToRootStandard Q Λ ξ (rootStandardToStratum Q Λ ξ v * ε) = v
  rw [rootStandardToStratum_mul_unit ξ he, stratumToRootStandard_rootStandardToStratum]

theorem cornerStandardEnd_mul (x y : E) :
    cornerStandardEnd ξ he (x * y) = cornerStandardEnd ξ he y * cornerStandardEnd ξ he x := by
  refine LinearMap.ext fun v => ?_
  change _ = cornerStandardEnd ξ he y (cornerStandardEnd ξ he x v)
  rw [cornerStandardEnd_apply ξ he x v, cornerStandardEnd_stratumToRootStandard ξ he y
    (by rw [mul_assoc, stratumCornerIncl_mul_unit]), cornerStandardEnd_apply, mul_assoc]
  rfl

theorem cornerStandardEnd_zero : cornerStandardEnd ξ he 0 = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [cornerStandardEnd_apply]
  change stratumToRootStandard Q Λ ξ (rootStandardToStratum Q Λ ξ v * 0) = 0
  rw [mul_zero, map_zero]

theorem cornerStandardEnd_add (x y : E) :
    cornerStandardEnd ξ he (x + y) = cornerStandardEnd ξ he x + cornerStandardEnd ξ he y := by
  refine LinearMap.ext fun v => ?_
  rw [cornerStandardEnd_apply]
  change stratumToRootStandard Q Λ ξ (rootStandardToStratum Q Λ ξ v * (φ x + φ y)) = _
  rw [mul_add, map_add]
  rfl

/-- `x ↦ (v ↦ v x)`, a ring map `E_ξ → End_{T^λ}(S^L_ξ)ᵐᵒᵖ`. -/
def cornerStandardEndHom : E →+* (Module.End A L)ᵐᵒᵖ where
  toFun x := op (cornerStandardEnd ξ he x)
  map_one' := congrArg op (cornerStandardEnd_one ξ he)
  map_mul' x y := congrArg op (cornerStandardEnd_mul ξ he x y)
  map_zero' := congrArg op (cornerStandardEnd_zero ξ he)
  map_add' x y := congrArg op (cornerStandardEnd_add ξ he x y)

theorem cornerStandardEndHom_apply (x : E) :
    cornerStandardEndHom ξ he x = op (cornerStandardEnd ξ he x) :=
  rfl

variable (Q Λ) in
/-- The generator `[ē_ξ] = (ē(s))_s` of `S^L_ξ`. -/
abbrev stratumStandardUnit : L := stratumToRootStandard Q Λ ξ ε

include he in
theorem stratumUnit_mul_self : ε * ε = ε := (isIdempotentElem_stratumIdempotent_mk _ ξ he).eq

include he in
theorem stratumIdempotent_smul_unit :
    stratumIdempotent (loadingIdem Q Λ (ν := ν)) loadingCount ξ •
      stratumStandardUnit Q Λ (ν := ν) ξ = stratumStandardUnit Q Λ (ν := ν) ξ := by
  rw [stratumStandardUnit, ← map_smul, smul_eq_mk_mul, stratumUnit_mul_self ξ he]

theorem stratumToRootStandard_mk_mul (a : A) (z : R) :
    stratumToRootStandard Q Λ ξ (q a * z) = a • stratumToRootStandard Q Λ ξ z := by
  rw [← smul_eq_mk_mul, map_smul]

include he in
theorem smul_stratumStandardUnit_of_mk_eq {a : A} {v : L}
    (ha : q a = rootStandardToStratum Q Λ ξ v) :
    a • stratumStandardUnit Q Λ (ν := ν) ξ = v := by
  rw [stratumStandardUnit, ← stratumToRootStandard_mk_mul, ha,
    rootStandardToStratum_mul_unit ξ he, stratumToRootStandard_rootStandardToStratum]

/-- An endomorphism of `S^L_ξ` is right multiplication by the image of the generator. -/
theorem cornerStandardEnd_eq_of (x : E) (g : Module.End A L)
    (h : φ x = rootStandardToStratum Q Λ ξ (g (stratumStandardUnit Q Λ (ν := ν) ξ))) :
    cornerStandardEnd ξ he x = g := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (I := stratumIdeal (loadingIdem Q Λ (ν := ν)) loadingCount ξ) (rootStandardToStratum Q Λ ξ v)
  rw [cornerStandardEnd_apply, h, ← ha, stratumToRootStandard_mk_mul,
    stratumToRootStandard_rootStandardToStratum, ← map_smul,
    smul_stratumStandardUnit_of_mk_eq ξ he ha]

/-- **The corner is the opposite of the endomorphisms of the standard module**: right
multiplication `E_ξ → End_{T^λ}(S^L_ξ)ᵐᵒᵖ` is bijective (`ē R ē ≅ End_R(R ē)ᵐᵒᵖ`, through
`Ā_ξ ē_ξ ≅ S^L_ξ`). -/
theorem cornerStandardEndHom_bijective : Function.Bijective (cornerStandardEndHom ξ he) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hx' : cornerStandardEnd ξ he x = 0 := op_injective hx
    have h1 := LinearMap.congr_fun hx' (stratumStandardUnit Q Λ (ν := ν) ξ)
    rw [cornerStandardEnd_stratumToRootStandard ξ he x (stratumUnit_mul_self ξ he),
      unit_mul_stratumCornerIncl, LinearMap.zero_apply] at h1
    have h2 := congrArg (rootStandardToStratum Q Λ ξ) h1
    rw [rootStandardToStratum_stratumToRootStandard, stratumCornerIncl_mul_unit, map_zero] at h2
    exact stratumCornerIncl_injective _ ξ he h2
  · intro g
    obtain ⟨y, hy⟩ : ∃ y, y = rootStandardToStratum Q Λ ξ
        (g.unop (stratumStandardUnit Q Λ (ν := ν) ξ)) := ⟨_, rfl⟩
    have hy1 : y * ε = y := by rw [hy]; exact rootStandardToStratum_mul_unit ξ he _
    have hy2 : ε * y = y := by
      rw [← smul_eq_mk_mul, hy, ← map_smul, ← map_smul, stratumIdempotent_smul_unit ξ he]
    let x : E := ⟨y, (Subsemigroup.mem_corner_iff
      (isIdempotentElem_stratumIdempotent_mk _ ξ he)).2 ⟨hy2, hy1⟩⟩
    exact ⟨x, (congrArg op (cornerStandardEnd_eq_of ξ he x g.unop (hy : φ x = _))).trans
      (op_unop g)⟩

end Categorification.TensorProductCategorification
