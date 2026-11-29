/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.ProjK0
import Categorification.TensorProductCategorification.FGModuleK0
import Categorification.TensorProductCategorification.FiniteDimensionalProjectiveCover

/-!
# The Cartan pairing between `K₀` and `G₀` of a finite-dimensional algebra

For a finite-dimensional algebra `A` over a field `k`, the Cartan pairing
`⟨[P], [M]⟩ = dim_k Hom_A(P, M)` pairs the Grothendieck group `K₀(A)` of finitely generated
projective modules (`ProjK0 k A`) with the Grothendieck group `G₀(A)` of finitely generated
modules (`AbelianK0 (FGModuleCat A)`): it is additive in `P` on direct sums, and additive in `M`
on short exact sequences since `Hom_A(P, -)` is exact for projective `P`. For the projective
cover `P(λ) → L(λ)` of a simple module, `⟨P(λ), L(μ)⟩` vanishes unless `L(μ) ≅ L(λ)`, and
`⟨P(λ), L(λ)⟩ > 0`. Hence the classes of the simple modules are detected by the pairing:
`G₀(A) → Hom(K₀(A), ℤ)` is injective (`cartanPairing_flip_injective`). This is the pairing
through which the Grothendieck groups of a tensor product categorification (Losev–Webster,
arXiv:1303.1336v3, §3.2, TPC2) are compared, the action of exact functors `E ⊣ F` on `G₀`
being transposed to the action of `F` on `K₀` (`homDim_eq_of_linearEquiv`).

## Main definitions and results

* `homDim P M = dim_k Hom_A(P, M)`, for `M` with its `k`-structure through `algebraMap k A`.
* `homDim_shortExact`: additivity in `M` on short exact sequences; `homDim_prod`: additivity
  in `P`.
* `cartanPairing : K₀(A) →+ G₀(A) →+ ℤ`, `cartanPairing_of`.
* `homDim_projectiveCover_pos`, `nonempty_iso_of_homDim_projectiveCover_ne_zero`: the values
  on projective covers and simple modules.
* `cartanPairing_flip_injective`: a class of `G₀(A)` pairing to zero with every projective is
  zero.
* `homDim_eq_of_linearEquiv`: the pairing is invariant under `k`-linear isomorphisms of `Hom`
  spaces, the form of adjunctions used to transpose exact functors.
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits _root_.Module

universe u

variable (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A]

/-! ### `k`-structures on `A`-modules and `Hom` spaces -/

section Hom

variable {k}

/-- An `A`-module as a `k`-module through `algebraMap k A`. -/
abbrev moduleOfAlgebra (M : Type u) [AddCommGroup M] [Module A M] : Module k M :=
  Module.compHom M (algebraMap k A)

/-- The `k`-structure `moduleOfAlgebra` is compatible with the `A`-action. -/
theorem isScalarTower_moduleOfAlgebra (M : Type u) [AddCommGroup M] [Module A M] :
    letI := moduleOfAlgebra (k := k) (A := A) M
    IsScalarTower k A M :=
  let _ := moduleOfAlgebra (k := k) (A := A) M
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

variable {P P' M N : Type u} [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
  [AddCommGroup P'] [Module A P'] [Module k P'] [IsScalarTower k A P']
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
  [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]

variable (k) in
/-- Postcomposition `Hom_A(P, M) → Hom_A(P, N)` with an `A`-linear map, as a `k`-linear map. -/
def postcompK (g : M →ₗ[A] N) : (P →ₗ[A] M) →ₗ[k] (P →ₗ[A] N) where
  toFun φ := g ∘ₗ φ
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' c φ := by
    ext x
    simp [LinearMap.map_smul_of_tower]

variable (k) in
/-- Precomposition `Hom_A(P, M) → Hom_A(P', M)` with an `A`-linear map, as a `k`-linear map. -/
def precompK (f : P' →ₗ[A] P) : (P →ₗ[A] M) →ₗ[k] (P' →ₗ[A] M) where
  toFun φ := φ ∘ₗ f
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := rfl

/-- `Hom_A(P, M)` is finite-dimensional over `k` for finitely generated `P` and `M`. -/
theorem finiteDimensional_hom [FiniteDimensional k A] [Module.Finite A P]
    [Module.Finite A M] : FiniteDimensional k (P →ₗ[A] M) := by
  have : Module.Finite k P := Module.Finite.trans A P
  have : Module.Finite k M := Module.Finite.trans A M
  let r : (P →ₗ[A] M) →ₗ[k] (P →ₗ[k] M) :=
    { toFun := fun φ => φ.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective r fun _ _ h => LinearMap.restrictScalars_injective k h

/-- **`Hom_A(P, -)` is additive on short exact sequences** for finitely generated projective
`P`: `dim Hom(P, M) = dim Hom(P, N₁) + dim Hom(P, N₂)` for `0 → N₁ → M → N₂ → 0`. -/
theorem finrank_hom_of_exact [FiniteDimensional k A] [Module.Finite A P] [Module.Projective A P]
    {N₁ N₂ : Type u} [AddCommGroup N₁] [Module A N₁] [Module k N₁] [IsScalarTower k A N₁]
    [AddCommGroup N₂] [Module A N₂] [Module k N₂] [IsScalarTower k A N₂]
    [Module.Finite A M] (f : N₁ →ₗ[A] M) (g : M →ₗ[A] N₂) (hf : Function.Injective f)
    (hg : Function.Surjective g) (H : Function.Exact f g) :
    finrank k (P →ₗ[A] M) = finrank k (P →ₗ[A] N₁) + finrank k (P →ₗ[A] N₂) := by
  have := IsNoetherianRing.of_finite k A
  have : Module.Finite A N₁ := Module.Finite.of_injective f hf
  have : Module.Finite A N₂ := Module.Finite.of_surjective g hg
  have := finiteDimensional_hom (k := k) (A := A) (P := P) (M := M)
  have := finiteDimensional_hom (k := k) (A := A) (P := P) (M := N₁)
  have hrange : LinearMap.range (postcompK k (P := P) g) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro φ
    obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property g φ hg
    exact ⟨ψ, hψ⟩
  have hker : LinearMap.ker (postcompK k (P := P) g) =
      LinearMap.range (postcompK k (P := P) f) := by
    ext φ
    constructor
    · intro hφ
      have hφ' : ∀ x, g (φ x) = 0 := fun x => LinearMap.congr_fun hφ x
      choose ψ hψ using fun x => (H (φ x)).1 (hφ' x)
      refine ⟨{ toFun := ψ, map_add' := ?_, map_smul' := ?_ }, ?_⟩
      · intro x y; apply hf; simp [hψ]
      · intro a x; apply hf; simp [hψ]
      · ext x; exact hψ x
    · rintro ⟨ψ, rfl⟩
      ext x
      exact H.apply_apply_eq_zero (ψ x)
  have hinj : Function.Injective (postcompK k (P := P) f) := fun φ ψ h => by
    ext x; exact hf (LinearMap.congr_fun h x)
  have := LinearMap.finrank_range_add_finrank_ker (postcompK k (P := P) g)
  rw [hrange, finrank_top, hker, LinearMap.finrank_range_of_inj hinj] at this
  omega

end Hom

/-! ### The pairing -/

section Pairing

attribute [local instance] preservesFiniteLimits_ι preservesFiniteColimits_ι

variable {k}

/-- `dim_k Hom_A(P, M)`, for `M` with the `k`-structure `moduleOfAlgebra`. -/
def homDim (P : FGProj k A) (M : Type u) [AddCommGroup M] [Module A M] : ℕ :=
  letI := moduleOfAlgebra (k := k) (A := A) M
  haveI := isScalarTower_moduleOfAlgebra (k := k) (A := A) M
  finrank k (P →ₗ[A] M)

/-- `homDim` is invariant under `k`-linear isomorphisms of `Hom` spaces. -/
theorem homDim_eq_of_linearEquiv {A' : Type u} [Ring A'] [Algebra k A'] (P : FGProj k A)
    (P' : FGProj k A') (M : Type u) [AddCommGroup M] [Module A M] (M' : Type u)
    [AddCommGroup M'] [Module A' M'] (e : letI := moduleOfAlgebra (k := k) (A := A) M
      letI := moduleOfAlgebra (k := k) (A := A') M'
      haveI := isScalarTower_moduleOfAlgebra (k := k) (A := A) M
      haveI := isScalarTower_moduleOfAlgebra (k := k) (A := A') M'
      (P →ₗ[A] M) ≃ₗ[k] (P' →ₗ[A'] M')) :
    homDim P M = homDim P' M' :=
  let _ := moduleOfAlgebra (k := k) (A := A) M
  let _ := moduleOfAlgebra (k := k) (A := A') M'
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) M
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A') M'
  e.finrank_eq

variable [FiniteDimensional k A] [IsNoetherianRing A]

/-- **Additivity of `homDim` in `M`** on short exact sequences of finitely generated
modules. -/
theorem homDim_shortExact (P : FGProj k A) (S : ShortComplex (FGModuleCat A))
    (hS : S.ShortExact) :
    homDim P S.X₂.obj = homDim P S.X₁.obj + homDim P S.X₃.obj := by
  have hS' := hS.map_of_exact (moduleFinite A).ι
  let _ := moduleOfAlgebra (k := k) (A := A) S.X₁.obj
  let _ := moduleOfAlgebra (k := k) (A := A) S.X₂.obj
  let _ := moduleOfAlgebra (k := k) (A := A) S.X₃.obj
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) S.X₁.obj
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) S.X₂.obj
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) S.X₃.obj
  have : Module.Finite A S.X₂.obj := S.X₂.2
  exact finrank_hom_of_exact (k := k) (P := P.carrier) S.f.hom.hom S.g.hom.hom
    hS'.moduleCat_injective_f hS'.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS'.exact)

omit [IsNoetherianRing A] in
/-- **Additivity of `homDim` in `P`** on direct sums. -/
theorem homDim_prod (P Q : FGProj k A) (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    homDim (P.prod Q) M = homDim P M + homDim Q M := by
  let _ := moduleOfAlgebra (k := k) (A := A) M
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) M
  have := finiteDimensional_hom (k := k) (A := A) (P := P.carrier) (M := M)
  have := finiteDimensional_hom (k := k) (A := A) (P := Q.carrier) (M := M)
  change finrank k (P.carrier × Q.carrier →ₗ[A] M) = _
  rw [← (LinearMap.coprodEquiv (R := A) (S := k) (M := P.carrier) (M₂ := Q.carrier)
    (M₃ := M)).finrank_eq, finrank_prod]
  rfl

omit [FiniteDimensional k A] [IsNoetherianRing A] in
/-- `homDim` is invariant under isomorphisms of projective modules. -/
theorem homDim_iso {P Q : FGProj k A} (e : P.Iso Q) (M : Type u) [AddCommGroup M]
    [Module A M] : homDim P M = homDim Q M := by
  let _ := moduleOfAlgebra (k := k) (A := A) M
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) M
  exact (LinearEquiv.ofLinearMap (precompK k (M := M) e.symm.toLinearMap)
    (precompK k (M := M) e.toLinearMap)
    (by ext φ x; simp [precompK]) (by ext φ x; simp [precompK])).finrank_eq

/-- `⟨P, -⟩ : G₀(A) →+ ℤ`. -/
def cartanPairingAt (P : FGProj k A) : AbelianK0 (FGModuleCat A) →+ ℤ :=
  AbelianK0.lift (fun M => (homDim P M.obj : ℤ)) fun S hS => by
    rw [homDim_shortExact P S hS]; push_cast; rfl

variable (k A) in
/-- **The Cartan pairing** `K₀(A) × G₀(A) → ℤ`, `⟨[P], [M]⟩ = dim_k Hom_A(P, M)`. -/
def cartanPairing : ProjK0 k A →+ AbelianK0 (FGModuleCat A) →+ ℤ :=
  ProjK0.lift cartanPairingAt
    (fun P Q e => AbelianK0.hom_ext fun M => by
      simp [cartanPairingAt, homDim_iso e])
    (fun P Q => AbelianK0.hom_ext fun M => by
      have : Module.Finite A M.obj := M.2
      simp [cartanPairingAt, homDim_prod])

/-- `⟨[P], [M]⟩ = dim_k Hom_A(P, M)`. -/
@[simp]
theorem cartanPairing_of (P : FGProj k A) (M : FGModuleCat A) :
    cartanPairing k A (ProjK0.of P) (AbelianK0.of M) = homDim P M.obj := by
  simp [cartanPairing, cartanPairingAt]

end Pairing

/-! ### Projective covers of simple modules -/

section Cover

variable {k} [FiniteDimensional k A]

/-- A projective cover of a module, as a finitely generated projective module with its
`k`-structure. -/
def FGProj.ofProjectiveCover {P L : ModuleCat.{u} A} {p : P ⟶ L} (h : IsProjectiveCover p)
    (hL : Module.Finite A L) : FGProj k A :=
  letI := moduleOfAlgebra (k := k) (A := A) P
  haveI := isScalarTower_moduleOfAlgebra (k := k) (A := A) P
  haveI := moduleFinite_of_isProjectiveCover A h hL
  haveI := h.projective
  FGProj.of P

/-- **A projective cover maps nontrivially only onto its own simple top**: a nonzero map
`P → L'` from the projective cover `P → L` of a simple module to a simple module `L'` has the
same kernel as the cover, so `L' ≅ L`. -/
theorem nonempty_linearEquiv_of_projectiveCover {P L : ModuleCat.{u} A} {p : P ⟶ L}
    (h : IsProjectiveCover p) [IsSimpleModule A L] (L' : Type u) [AddCommGroup L']
    [Module A L'] [IsSimpleModule A L'] (φ : P →ₗ[A] L') (hφ : φ ≠ 0) :
    Nonempty (L' ≃ₗ[A] L) := by
  have hp : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).1 h.epi
  have hφs : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun h0 => hφ ?_
    exact LinearMap.range_eq_bot.1 h0
  have hcφ : IsCoatom (LinearMap.ker φ) := by
    rw [← isSimpleModule_iff_isCoatom]
    exact IsSimpleModule.congr (φ.quotKerEquivOfSurjective hφs)
  have hcp : IsCoatom (LinearMap.ker p.hom) := by
    rw [← isSimpleModule_iff_isCoatom]
    exact IsSimpleModule.congr (p.hom.quotKerEquivOfSurjective hp)
  have hk : LinearMap.ker φ = LinearMap.ker p.hom := by
    by_contra hne
    have hsup : LinearMap.ker φ ⊔ LinearMap.ker p.hom = ⊤ := hcφ.sup_eq_top_of_ne hcp hne
    let ι : ModuleCat.of A (LinearMap.ker φ) ⟶ P := ModuleCat.ofHom (LinearMap.ker φ).subtype
    have hepi : Epi (ι ≫ p) := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      obtain ⟨x, rfl⟩ := hp y
      have hx : x ∈ LinearMap.ker φ ⊔ LinearMap.ker p.hom := hsup ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨⟨a, ha⟩, ?_⟩
      change p.hom a = p.hom (a + b)
      rw [map_add, LinearMap.mem_ker.1 hb, add_zero]
    have hι := (ModuleCat.epi_iff_surjective ι).1 (h.essential ι hepi)
    apply hφ
    ext x
    obtain ⟨⟨y, hy⟩, rfl⟩ := hι x
    exact hy
  exact ⟨(φ.quotKerEquivOfSurjective hφs).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (p.hom.quotKerEquivOfSurjective hp))⟩

/-- `⟨P(λ), L(λ)⟩ > 0` for the projective cover `P(λ) → L(λ)` of a simple module. -/
theorem homDim_projectiveCover_pos {P L : ModuleCat.{u} A} {p : P ⟶ L}
    (h : IsProjectiveCover p) [IsSimpleModule A L] (hL : Module.Finite A L) :
    0 < homDim (FGProj.ofProjectiveCover (k := k) h hL) L := by
  let _ := moduleOfAlgebra (k := k) (A := A) L
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) L
  have := finiteDimensional_hom (k := k) (A := A)
    (P := (FGProj.ofProjectiveCover (k := k) h hL).carrier) (M := L)
  have : Nontrivial L := IsSimpleModule.nontrivial A L
  have hp : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).1 h.epi
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨p.hom, fun h0 => ?_⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : L)
  obtain ⟨x, rfl⟩ := hp y
  exact hy (LinearMap.congr_fun h0 x)

omit [FiniteDimensional k A] in
/-- `⟨P(λ), L'⟩ = 0` for a simple module `L'` not isomorphic to `L(λ)`. -/
theorem homDim_projectiveCover_eq_zero {P L : ModuleCat.{u} A} {p : P ⟶ L}
    (h : IsProjectiveCover p) [IsSimpleModule A L] (hL : Module.Finite A L) (L' : Type u)
    [AddCommGroup L'] [Module A L'] [IsSimpleModule A L'] (hne : IsEmpty (L' ≃ₗ[A] L)) :
    homDim (FGProj.ofProjectiveCover (k := k) h hL) L' = 0 := by
  let _ := moduleOfAlgebra (k := k) (A := A) L'
  have := isScalarTower_moduleOfAlgebra (k := k) (A := A) L'
  refine Module.finrank_eq_zero_of_rank_eq_zero (rank_zero_iff_forall_zero.2 fun φ => ?_)
  by_contra hφ
  exact hne.false (nonempty_linearEquiv_of_projectiveCover h L' φ hφ).some

end Cover

/-! ### Simple classes are detected by the pairing -/

section Detect

variable {k} [FiniteDimensional k A]

include k in
/-- A projective cover of a simple module exists (`exists_isProjectiveCover`). -/
theorem exists_isProjectiveCover_simpleFG (c : SimpleClass.{u, u} A) :
    ∃ (P : ModuleCat.{u} A) (p : P ⟶ (simpleFG c).obj), IsProjectiveCover p :=
  exists_isProjectiveCover k (simpleFG c).obj ((simple_iff_isSimpleModule' _).2 inferInstance)

variable (k) in
/-- The source `P(c)` of the chosen projective cover of `L(c)`. -/
def coverObj (c : SimpleClass.{u, u} A) : ModuleCat.{u} A :=
  (exists_isProjectiveCover_simpleFG (k := k) c).choose

variable (k) in
/-- The chosen projective cover `P(c) → L(c)`. -/
def coverMap (c : SimpleClass.{u, u} A) : coverObj k c ⟶ (simpleFG c).obj :=
  (exists_isProjectiveCover_simpleFG (k := k) c).choose_spec.choose

variable (k) in
/-- `coverMap` is a projective cover. -/
theorem isProjectiveCover_coverMap (c : SimpleClass.{u, u} A) :
    IsProjectiveCover (coverMap k c) :=
  (exists_isProjectiveCover_simpleFG (k := k) c).choose_spec.choose_spec

/-- The projective cover of the chosen simple module of a class. -/
def simpleCover (c : SimpleClass.{u, u} A) : FGProj k A :=
  FGProj.ofProjectiveCover (k := k) (isProjectiveCover_coverMap k c) (simpleFG c).2

/-- **The pairing of projective covers with simple modules is diagonal with positive diagonal**:
`⟨P(c), L(c')⟩ = 0` for `c ≠ c'`. -/
theorem homDim_simpleCover_eq_zero {c c' : SimpleClass.{u, u} A} (hne : c' ≠ c) :
    homDim (simpleCover (k := k) c) (simpleFG c').obj = 0 :=
  homDim_projectiveCover_eq_zero (isProjectiveCover_coverMap k c) (simpleFG c).2 _ ⟨fun e => hne (by
    rw [← mk_simpleFG c', ← mk_simpleFG c]
    exact SimpleClass.mk_eq_mk e)⟩

/-- `⟨P(c), L(c)⟩ > 0`. -/
theorem homDim_simpleCover_pos (c : SimpleClass.{u, u} A) :
    0 < homDim (simpleCover (k := k) c) (simpleFG c).obj :=
  homDim_projectiveCover_pos (isProjectiveCover_coverMap k c) (simpleFG c).2

/-- **A class of `G₀(A)` that pairs to zero with every projective is zero**: the Cartan pairing
identifies `G₀(A)` with a subgroup of `Hom(K₀(A), ℤ)`. -/
theorem cartanPairing_flip_injective [IsNoetherianRing A] [IsArtinianRing A]
    (x : AbelianK0 (FGModuleCat A))
    (hx : ∀ P : FGProj k A, cartanPairing k A (ProjK0.of P) x = 0) : x = 0 := by
  have := finite_simpleClass A
  have := Fintype.ofFinite (SimpleClass.{u, u} A)
  refine (fgK0Basis A).ext_elem fun c => ?_
  have h := hx (simpleCover c)
  rw [← (fgK0Basis A).sum_repr x, map_sum] at h
  simp only [map_zsmul, fgK0Basis_apply, cartanPairing_of, smul_eq_mul] at h
  rw [Finset.sum_eq_single c (fun c' _ hc' => by
      rw [homDim_simpleCover_eq_zero hc', Nat.cast_zero, mul_zero])
    (fun hc => by simp at hc)] at h
  simpa [(homDim_simpleCover_pos (k := k) c).ne'] using h

end Detect

end Categorification.TensorProductCategorification
