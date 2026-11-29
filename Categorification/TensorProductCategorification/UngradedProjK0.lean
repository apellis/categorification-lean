/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.UngradedProjectiveCover
import Categorification.Algebra.ProjK0

/-!
# Graded projective `K₀` at `q = 1` is ungraded projective `K₀`

Let `A` be a finite-dimensional `ℤ`-graded algebra over a field `k`. The indecomposable graded
projectives `P_b = rep b` (one for each class `b` up to grading shift) are ungraded projective
covers of their tops (`IndecClass.isProjectiveCover_topMap`). Consequently:

* every finitely generated projective `A`-module is, up to isomorphism, a direct sum of the
  `P_b` (Krull–Schmidt existence), and every indecomposable one is isomorphic to some `P_b`
  (`IndecClass.nonempty_linearEquiv_rep_of_indecomposable`);
* `ProjK0 k A` is free over `ℤ` with basis the classes `[P_b]` (`projK0Basis`);
* forgetting the grading, `K₀(A) → ProjK0 k A`, specializes `q` to `1`
  (`forgetGrading_smul`) and sends the `ℤ[q, q⁻¹]`-basis `[P_b]` to the `ℤ`-basis `[P_b]`, so in
  coordinates it is evaluation at `q = 1` (`projK0Basis_repr_forgetGrading`). This is the
  identification `ℤ ⊗_{q = 1} K₀(A) ≅ K₀(A-proj)` of graded and ungraded Grothendieck groups.

This is the comparison of Khovanov–Lauda I (arXiv:0803.4121v2, §2.5) between graded and ungraded
projective modules, applied to the cyclotomic algebras of Kang–Kashiwara (arXiv:1102.4677v4)
and Webster (arXiv:1309.3796v3, §3.4) to pass from the graded statement of Kang–Kashiwara,
Theorem 6.2, to `q = 1`.
-/

universe u v

noncomputable section

namespace Categorification.TensorProductCategorification

open Categorification.Graded Categorification.Graded.GProj Module

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

/-! ### Splitting off a surjection onto a projective module -/

section Split

variable {P R : Type*} [AddCommGroup P] [Module A P] [AddCommGroup R] [Module A R]
  (g : P →ₗ[A] R) (s : R →ₗ[A] P) (hs : g ∘ₗ s = LinearMap.id)

include hs in
theorem apply_section (y : R) : g (s y) = y := LinearMap.congr_fun hs y

/-- A split surjection `g : P → R` with section `s` gives `P ≅ R × ker g`. -/
def splitEquiv : P ≃ₗ[A] R × LinearMap.ker g :=
  LinearEquiv.ofLinearMap
    (g.prod (LinearMap.codRestrict (LinearMap.ker g) (LinearMap.id - s ∘ₗ g) fun x => by
      simp [LinearMap.mem_ker, apply_section g s hs]))
    (s.coprod (LinearMap.ker g).subtype)
    (by
      ext y
      · simp [apply_section g s hs]
      · simp [apply_section g s hs]
      · simp
      · simp [LinearMap.mem_ker.1 (Subtype.prop _)])
    (by
      ext x
      simp)

theorem splitEquiv_symm_apply (y : R) (z : LinearMap.ker g) :
    (splitEquiv g s hs).symm (y, z) = s y + z := rfl

theorem splitEquiv_apply_snd (x : P) :
    ((splitEquiv g s hs x).2 : P) = x - s (g x) := rfl

include hs in
/-- The kernel of a split surjection from a projective module is projective. -/
theorem projective_ker [Module.Projective A P] : Module.Projective A (LinearMap.ker g) :=
  Module.Projective.of_split ((splitEquiv g s hs).symm.toLinearMap ∘ₗ LinearMap.inr A R _)
    (LinearMap.snd A R _ ∘ₗ (splitEquiv g s hs).toLinearMap) (by
      ext z
      simp)

end Split

/-- `Hom_A(P, T)` is finite-dimensional for `P` finitely generated over a finite-dimensional
algebra and `T` finite-dimensional. -/
theorem finiteDimensional_linearMap [Module.Finite k A] (P T : Type*) [AddCommGroup P]
    [Module A P] [Module k P] [IsScalarTower k A P] [Module.Finite A P] [AddCommGroup T]
    [Module A T] [Module k T] [IsScalarTower k A T] [FiniteDimensional k T] :
    FiniteDimensional k (P →ₗ[A] T) := by
  have : FiniteDimensional k P := Module.Finite.trans A P
  let ι : (P →ₗ[A] T) →ₗ[k] (P →ₗ[k] T) :=
    { toFun := fun f => f.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective ι fun f g h => LinearMap.ext fun x => LinearMap.congr_fun h x

variable [GradedAlgebra 𝒜] [HasGdim 𝒜] [Module.Finite k A]

namespace IndecClass

/-- **A nonzero finitely generated projective module maps onto some `P_b`**: lift a simple
quotient `P → S_b` along the projective cover `P_b → S_b`; the lift is surjective since `ker π`
is superfluous. -/
theorem exists_surjective_rep {P : Type*} [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] [Nontrivial P] :
    ∃ (b : GProj.IndecClass 𝒜) (g : P →ₗ[A] b.rep.carrier), Function.Surjective g := by
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have : IsNoetherian A P := isNoetherian_of_isNoetherianRing_of_finite A P
  obtain ⟨L, hL, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A P)).resolve_left bot_ne_top
  have := isSimpleModule_iff_isCoatom.2 hL
  obtain ⟨b, ⟨e⟩⟩ := Stendhal.exists_indecClass_of_simple 𝒜 (P ⧸ L)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property b.topMap (e.toLinearMap ∘ₗ L.mkQ)
    (surjective_topMap b)
  refine ⟨b, g, ?_⟩
  have hN : LinearMap.range g ⊔ LinearMap.ker b.topMap = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := (e.surjective.comp L.mkQ_surjective) (b.topMap x)
    refine Submodule.mem_sup.2 ⟨g y, LinearMap.mem_range_self _ y, x - g y, ?_,
      add_sub_cancel _ _⟩
    have h := LinearMap.congr_fun hg y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, h]
    exact hy.symm
  exact LinearMap.range_eq_top.1 (eq_top_of_sup_ker_topMap b hN)

/-- **Every indecomposable finitely generated projective module is isomorphic to some `P_b`.** -/
theorem nonempty_linearEquiv_rep_of_indecomposable {P : Type*} [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] [Nontrivial P]
    (hP : ∀ e : Module.End A P, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ b : GProj.IndecClass 𝒜, Nonempty (P ≃ₗ[A] b.rep.carrier) := by
  obtain ⟨b, g, hg⟩ := exists_surjective_rep (𝒜 := 𝒜) (P := P)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hgs := apply_section g s hs
  refine ⟨b, ⟨LinearEquiv.ofBijective g ⟨fun x y hxy => ?_, hg⟩⟩⟩
  have hid : IsIdempotentElem (s ∘ₗ g) := by
    ext x
    simp [hgs]
  rcases hP _ hid with h | h
  · have := (GProj.IndecClass.isIndec_rep b).nontrivial
    obtain ⟨y, hy⟩ := exists_ne (0 : b.rep.carrier)
    exfalso
    apply hy
    have h0 : s y = 0 := by
      have := LinearMap.congr_fun h (s y)
      simpa [hgs] using this
    rw [← hgs y, h0, map_zero]
  · have hx := LinearMap.congr_fun h x
    have hy := LinearMap.congr_fun h y
    simp only [LinearMap.comp_apply, Module.End.one_apply] at hx hy
    rw [← hx, ← hy, hxy]

end IndecClass

/-! ### The basis of `ProjK0 k A` -/

/-- An object of `A-pmod` as an ungraded finitely generated projective module. -/
def toFGProj (P : GProj 𝒜) : FGProj k A := FGProj.of P.carrier

omit [Module.Finite k A] in
/-- A subsingleton projective module has class `0`. -/
theorem ProjK0.of_eq_zero_of_subsingleton (P : FGProj k A) [Subsingleton P.carrier] :
    ProjK0.of P = 0 := by
  have : Subsingleton (P.prod P).carrier := inferInstanceAs (Subsingleton (P.carrier × P.carrier))
  have h : ProjK0.of P = ProjK0.of P + ProjK0.of P := by
    rw [← ProjK0.of_prod]
    exact ProjK0.of_eq_of_iso (LinearEquiv.ofSubsingleton _ _)
  simpa using h

/-- **Krull–Schmidt existence**: the class of every finitely generated projective module is an
integral combination of the classes `[P_b]`. -/
theorem ProjK0.of_mem_span_rep (P : FGProj k A) :
    ProjK0.of P ∈ Submodule.span ℤ
      (Set.range fun b : GProj.IndecClass 𝒜 => ProjK0.of (toFGProj b.rep)) := by
  induction h : finrank k P.carrier using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  rcases subsingleton_or_nontrivial P.carrier with hP | hP
  · rw [ProjK0.of_eq_zero_of_subsingleton]
    exact zero_mem _
  obtain ⟨b, g, hg⟩ := IndecClass.exists_surjective_rep (𝒜 := 𝒜) (P := P.carrier)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have : Module.Finite A (LinearMap.ker g) := Module.IsNoetherian.finite A _
  have := projective_ker g s hs
  let K : FGProj k A := FGProj.of (LinearMap.ker g)
  have e : P.Iso ((toFGProj b.rep).prod K) := splitEquiv g s hs
  rw [ProjK0.of_eq_of_iso e, ProjK0.of_prod]
  refine add_mem (Submodule.subset_span ⟨b, rfl⟩) (ih _ ?_ K rfl)
  have := IndecClass.finiteDimensional_carrier (k := k) b.rep
  have : FiniteDimensional k (LinearMap.ker g) := Module.Finite.trans A _
  have hr := (e.restrictScalars k).finrank_eq
  change finrank k P.carrier = finrank k (b.rep.carrier × LinearMap.ker g) at hr
  rw [finrank_prod] at hr
  have := (GProj.IndecClass.isIndec_rep b).nontrivial
  have hpos : 0 < finrank k b.rep.carrier := Module.finrank_pos
  change finrank k (LinearMap.ker g) < n
  omega

/-- The rank functional `[P] ↦ dim_k Hom_A(P, T)` on `ProjK0 k A`, for a finite-dimensional
module `T`. -/
def ProjK0.homRank (T : Type*) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]
    [FiniteDimensional k T] : ProjK0 k A →+ ℤ :=
  ProjK0.lift (fun P => (finrank k (P.carrier →ₗ[A] T) : ℤ))
    (fun P Q e => by rw [(LinearEquiv.congrLeft T k e).finrank_eq])
    (fun P Q => by
      have := finiteDimensional_linearMap (k := k) (A := A) P.carrier T
      have := finiteDimensional_linearMap (k := k) (A := A) Q.carrier T
      change ((finrank k (P.carrier × Q.carrier →ₗ[A] T) : ℕ) : ℤ) = _
      rw [← (LinearMap.coprodEquiv (R := A) (S := k) (M := P.carrier) (M₂ := Q.carrier)
        (M₃ := T)).finrank_eq, finrank_prod]
      push_cast
      rfl)

@[simp] theorem ProjK0.homRank_of (T : Type*) [AddCommGroup T] [Module A T] [Module k T]
    [IsScalarTower k A T] [FiniteDimensional k T] (P : FGProj k A) :
    ProjK0.homRank T (ProjK0.of P) = (finrank k (P.carrier →ₗ[A] T) : ℤ) :=
  ProjK0.lift_of _ _ _ P

attribute [local instance] IndecClass.finiteDimensional_top

/-- `Hom_A(P_b, S_{b'}) = 0` for `b ≠ b'`, with no condition on degrees. -/
theorem IndecClass.eq_zero_of_ne {b b' : GProj.IndecClass 𝒜} (hne : b ≠ b')
    (φ : b.rep.carrier →ₗ[A] b'.top) : φ = 0 := by
  by_contra hφ
  have := (GProj.IndecClass.isGradedSimple_top b').isSimpleModule
  have hle := IndecClass.ker_topMap_le_ker b φ
  have hs := IndecClass.surjective_topMap b
  set ψ : b.top →ₗ[A] b'.top := ((LinearMap.ker b.topMap).liftQ φ hle).comp
    (b.topMap.quotKerEquivOfSurjective hs).symm.toLinearMap
  have hψ : ∀ x, ψ (b.topMap x) = φ x := fun x => by
    have : (b.topMap.quotKerEquivOfSurjective hs).symm (b.topMap x) =
        Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [ψ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, this,
      Submodule.liftQ_apply]
  have hψ0 : ψ ≠ 0 := fun h => hφ (LinearMap.ext fun x => by
    rw [← hψ, h, LinearMap.zero_apply, LinearMap.zero_apply])
  obtain ⟨n, ⟨e⟩⟩ := IsGradedSimple.exists_gradedEquiv_shift_of_ne_zero
    (GProj.IndecClass.isGradedSimple_top b) (GProj.IndecClass.isGradedSimple_top b') hψ0
  exact hne (GProj.IndecClass.eq_of_gradedEquiv_top_shift (a := 0) (a' := n)
    (by simpa only [shift_zero] using e)).1

/-- `⟨[P_b], S_{b'}⟩ = dim_k Hom_A(P_b, S_{b'})` vanishes for `b ≠ b'`. -/
theorem ProjK0.homRank_rep_top_eq_zero {b b' : GProj.IndecClass 𝒜} (hne : b ≠ b') :
    ProjK0.homRank b'.top.carrier (ProjK0.of (toFGProj (k := k) b.rep)) = 0 := by
  have : Subsingleton (b.rep.carrier →ₗ[A] b'.top) :=
    ⟨fun φ ψ => (IndecClass.eq_zero_of_ne hne φ).trans (IndecClass.eq_zero_of_ne hne ψ).symm⟩
  rw [ProjK0.homRank_of]
  change ((finrank k (b.rep.carrier →ₗ[A] b'.top) : ℕ) : ℤ) = 0
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

omit [HasGdim 𝒜] in
/-- `⟨[P_b], S_b⟩ ≠ 0`. -/
theorem ProjK0.homRank_rep_top_ne_zero (b : GProj.IndecClass 𝒜) :
    ProjK0.homRank b.top.carrier (ProjK0.of (toFGProj (k := k) b.rep)) ≠ 0 := by
  have := finiteDimensional_linearMap (k := k) (A := A) b.rep.carrier b.top
  rw [ProjK0.homRank_of]
  change ((finrank k (b.rep.carrier →ₗ[A] b.top) : ℕ) : ℤ) ≠ 0
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨b.topMap, GProj.IndecClass.topMap_ne_zero b⟩

/-- The classes `[P_b]` are linearly independent in `ProjK0 k A`. -/
theorem ProjK0.linearIndependent_rep :
    LinearIndependent ℤ fun b : GProj.IndecClass 𝒜 => ProjK0.of (toFGProj (k := k) b.rep) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc b hb
  have h := congrArg (ProjK0.homRank b.top.carrier) hc
  rw [map_sum, map_zero, Finset.sum_eq_single b] at h
  · rw [map_zsmul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_right (ProjK0.homRank_rep_top_ne_zero b)
  · intro b' _ hne
    rw [map_zsmul, ProjK0.homRank_rep_top_eq_zero hne, smul_zero]
  · intro hb'
    exact absurd hb hb'

variable (k 𝒜) in
/-- **`ProjK0 k A` is free over `ℤ` on the classes `[P_b]`** of the indecomposable graded
projectives, one for each class up to grading shift. -/
def projK0Basis : Basis (GProj.IndecClass 𝒜) ℤ (ProjK0 k A) :=
  Basis.mk ProjK0.linearIndependent_rep fun x _ => by
    induction x using ProjK0.induction_on with
    | of P => exact ProjK0.of_mem_span_rep P
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
    | neg x hx => exact neg_mem (hx Submodule.mem_top)

@[simp] theorem projK0Basis_apply (b : GProj.IndecClass 𝒜) :
    projK0Basis k 𝒜 b = ProjK0.of (toFGProj b.rep) :=
  Basis.mk_apply _ _ _

/-! ### Forgetting the grading specializes `q` to `1` -/

omit [GradedAlgebra 𝒜] [HasGdim 𝒜] [Module.Finite k A] in
variable (k) in
/-- **Forgetting the grading**, `K₀(A) → ProjK0 k A`, `[P] ↦ [P]`. -/
def forgetGrading : K0 𝒜 →+ ProjK0 k A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun c =>
    Quotient.lift (s := GProj.isoSetoid 𝒜) (fun P => ProjK0.of (toFGProj P))
      (fun _ _ ⟨e⟩ => ProjK0.of_eq_of_iso e.toLinearEquiv) c) (by
    rw [K0.relSubgroup, AddSubgroup.closure_le]
    rintro _ ⟨P, Q, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    show ProjK0.of (toFGProj (P.prod Q)) - ProjK0.of (toFGProj P) - ProjK0.of (toFGProj Q) = 0
    rw [show ProjK0.of (toFGProj (P.prod Q)) = ProjK0.of ((toFGProj P).prod (toFGProj Q)) from
      rfl, ProjK0.of_prod]
    abel)

omit [GradedAlgebra 𝒜] [HasGdim 𝒜] [Module.Finite k A] in
@[simp] theorem forgetGrading_of (P : GProj 𝒜) :
    forgetGrading k (K0.of P) = ProjK0.of (toFGProj P) := by
  show FreeAbelianGroup.lift _ (FreeAbelianGroup.of _) = _
  rw [FreeAbelianGroup.lift_apply_of]
  rfl

omit [GradedAlgebra 𝒜] [HasGdim 𝒜] [Module.Finite k A] in
/-- Forgetting the grading identifies `[P{a}]` with `[P]`. -/
theorem forgetGrading_T_smul (a : ℤ) (x : K0 𝒜) :
    forgetGrading k ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) = forgetGrading k x := by
  induction x using K0.induction_on with
  | of P =>
    rw [K0.T_smul_of, forgetGrading_of, forgetGrading_of]
    exact ProjK0.of_eq_of_iso (LinearEquiv.refl A P.carrier)
  | zero => rw [smul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]
  | neg x hx => rw [smul_neg, map_neg, map_neg, hx]

/-- Evaluation of Laurent polynomials at `q = 1`. -/
def evalOne : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

omit [GradedAlgebra 𝒜] [HasGdim 𝒜] [Module.Finite k A] in
/-- **Forgetting the grading is semilinear along `q ↦ 1`.** -/
theorem forgetGrading_smul (p : LaurentPolynomial ℤ) (x : K0 𝒜) :
    forgetGrading k (p • x) = evalOne p • forgetGrading k x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    rw [K0.map_C_mul_T_smul, forgetGrading_T_smul]
    simp [evalOne]

/-- Forgetting the grading sends the `ℤ[q, q⁻¹]`-basis `[P_b]` of `K₀(A)` to the `ℤ`-basis
`[P_b]` of `ProjK0 k A`. -/
theorem forgetGrading_indecBasis (b : GProj.IndecClass 𝒜) :
    forgetGrading k (K0.indecBasis 𝒜 b) = projK0Basis k 𝒜 b := by
  rw [K0.indecBasis_apply, forgetGrading_of, projK0Basis_apply]

/-- **Graded projective `K₀` at `q = 1` is ungraded projective `K₀`**: in the bases `[P_b]`,
forgetting the grading is coefficientwise evaluation at `q = 1`. Together with
`forgetGrading_smul` this identifies `ℤ ⊗_{q = 1} K₀(A)` with `ProjK0 k A`. -/
theorem projK0Basis_repr_forgetGrading (x : K0 𝒜) :
    (projK0Basis k 𝒜).repr (forgetGrading k x) =
      ((K0.indecBasis 𝒜).repr x).mapRange evalOne (map_zero _) := by
  classical
  have := Stendhal.finite_indec 𝒜
  have := Fintype.ofFinite (GProj.IndecClass 𝒜)
  ext b'
  conv_lhs => rw [← (K0.indecBasis 𝒜).sum_repr x]
  simp only [map_sum, forgetGrading_smul, forgetGrading_indecBasis, map_zsmul,
    Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, Finsupp.mapRange_apply]
  simp

end Categorification.TensorProductCategorification
