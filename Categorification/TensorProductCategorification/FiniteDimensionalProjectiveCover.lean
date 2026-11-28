/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.ProjectiveCover
import Categorification.Algebra.IdempotentEquiv
import Categorification.TensorProductCategorification.IdempotentStandardStratification

/-!
# Projective covers of simple modules over finite-dimensional algebras

The standing assumptions of I. Losev, B. Webster, arXiv:1303.1336v3, §2.1 (the blocks of the
category are module categories of finite-dimensional algebras) provide the projective covers
`P(λ) ⟶ L(λ)` of Definition 2.1. For a `k`-algebra `A` that is finite-dimensional over a field
`k`:

* `exists_isPrimitiveIdem_smul_ne_zero`: for `m ≠ 0` in an `A`-module there is a primitive
  idempotent `f` (no idempotents `0 ≠ g ≠ f` with `f g = g = g f`) with `f m ≠ 0`; by induction
  on `dim_k A f`.
* `primitiveCover`, `isProjectiveCover_primitiveCover`: for a simple module `L` and a primitive
  idempotent `f` with `f L ≠ 0`, the map `A f → L`, `y ↦ y (f m)`, is a projective cover. The
  essentiality uses Fitting's lemma in the finite-dimensional algebra `End_A(A f)`, whose only
  idempotents are `0` and `1`.
* `exists_isProjectiveCover`: every simple `A`-module has a projective cover.
* `finite_simpleLabel`: there are finitely many simple `A`-modules up to isomorphism (every simple
  subquotient of a finite-dimensional module `V` is a subquotient of a maximal submodule of `V`
  or isomorphic to its simple top).
-/

namespace Categorification.TensorProductCategorification

open CategoryTheory

universe u

noncomputable section

variable (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- A **primitive idempotent**: an idempotent `f` such that every idempotent `g` with
`f g = g = g f` is `0` or `f`. -/
def IsPrimitiveIdem (f : A) : Prop :=
  IsIdempotentElem f ∧
    ∀ g : A, IsIdempotentElem g → f * g = g → g * f = g → g = 0 ∨ g = f

omit [Algebra k A] [FiniteDimensional k A] in
/-- The left ideal `A g` is strictly smaller than `A f` for an idempotent `g ≠ f` below `f`. -/
theorem range_mulRight_lt {k : Type*} [Field k] [Algebra k A] {f g : A}
    (hf : IsIdempotentElem f) (hg : IsIdempotentElem g) (hfg : f * g = g) (hgf : g * f = g)
    (hne : g ≠ f) :
    LinearMap.range (LinearMap.mulRight k g) < LinearMap.range (LinearMap.mulRight k f) := by
  refine lt_of_le_of_ne ?_ fun h => hne ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨a * g, by simp only [LinearMap.mulRight_apply, mul_assoc, hgf]⟩
  · have hmem : f ∈ LinearMap.range (LinearMap.mulRight k f) := ⟨f, hf.eq⟩
    rw [← h] at hmem
    obtain ⟨b, hb⟩ := hmem
    simp only [LinearMap.mulRight_apply] at hb
    rw [← hfg, ← hb, mul_assoc, hg.eq]

include k in
/-- **Primitive idempotents not killing a vector.** If `f m ≠ 0` for an idempotent `f`, then
`f' m ≠ 0` for a primitive idempotent `f'` (with `A f' ⊆ A f`). -/
theorem exists_isPrimitiveIdem_smul_ne_zero {M : Type*} [AddCommGroup M] [Module A M] (m : M)
    {f : A} (hf : IsIdempotentElem f) (hfm : f • m ≠ 0) :
    ∃ f' : A, IsPrimitiveIdem f' ∧ f' • m ≠ 0 := by
  induction hn : Module.finrank k (LinearMap.range (LinearMap.mulRight k f))
    using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hp : IsPrimitiveIdem f
    · exact ⟨f, hp, hfm⟩
    · have hnp : ¬ ∀ g : A, IsIdempotentElem g → f * g = g → g * f = g → g = 0 ∨ g = f :=
        fun h => hp ⟨hf, h⟩
      push Not at hnp
      obtain ⟨g, hg, hfg, hgf, hne⟩ := hnp
      have hh : IsIdempotentElem (f - g) := by
        unfold IsIdempotentElem
        rw [sub_mul, mul_sub, mul_sub, hf.eq, hfg, hgf, hg.eq, sub_self, sub_zero]
      have hfh : f * (f - g) = f - g := by rw [mul_sub, hf.eq, hfg]
      have hhf : (f - g) * f = f - g := by rw [sub_mul, hf.eq, hgf]
      have hhne : f - g ≠ f := fun h => hne.1 (by
        have := congrArg (f - ·) h
        simpa using this)
      have hsum : f • m = g • m + (f - g) • m := by rw [sub_smul, add_sub_cancel]
      by_cases hgm : g • m = 0
      · rw [hgm, zero_add] at hsum
        exact ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt
          (range_mulRight_lt hf hh hfh hhf hhne)) hh (hsum ▸ hfm) rfl
      · exact ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt
          (range_mulRight_lt hf hg hfg hgf hne.2)) hg hgm rfl
/-! ### The projective cover `A f → L` -/

section Cover

variable {f : A}

/-- The generator `f` of the left ideal `A f`. -/
def lIdealUnit (hf : IsIdempotentElem f) : lIdeal f := ⟨f, hf.eq⟩

omit [Algebra k A] [FiniteDimensional k A] in
/-- Every `y ∈ A f` is `y • f`. -/
theorem eq_smul_lIdealUnit (hf : IsIdempotentElem f) (y : lIdeal f) :
    y = (y : A) • lIdealUnit hf :=
  Subtype.ext y.2.symm

/-- The map `A f → M`, `y ↦ y v`. -/
def lIdealEvalMap (f : A) {M : Type*} [AddCommGroup M] [Module A M] (v : M) :
    lIdeal f →ₗ[A] M where
  toFun y := (y : A) • v
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

/-- Right multiplication by `x ∈ A f` as an endomorphism of `A f`. -/
def lIdealMulRight (f x : A) (hx : x * f = x) : Module.End A (lIdeal f) where
  toFun a := ⟨(a : A) * x, by rw [mem_lIdeal, mul_assoc, hx]⟩
  map_add' _ _ := Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (mul_assoc _ _ _)

omit [Algebra k A] [FiniteDimensional k A] in
/-- Powers of right multiplication by `x`. -/
theorem lIdealMulRight_pow_apply (f x : A) (hx : x * f = x) (n : ℕ) (a : lIdeal f) :
    ((lIdealMulRight f x hx ^ n) a : A) = (a : A) * x ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ']
    change (a : A) * x * x ^ n = _
    rw [mul_assoc]

omit [Algebra k A] [FiniteDimensional k A] in
/-- For a primitive idempotent `f`, the only idempotent endomorphisms of `A f` are `0` and `1`. -/
theorem isIdempotentElem_end_lIdeal (hf : IsPrimitiveIdem f) (ψ : Module.End A (lIdeal f))
    (hψ : IsIdempotentElem ψ) : ψ = 0 ∨ ψ = 1 := by
  have hψa : ∀ a : lIdeal f, ψ a = (a : A) • ψ (lIdealUnit hf.1) := fun a => by
    conv_lhs => rw [eq_smul_lIdealUnit hf.1 a]
    exact map_smul ψ _ _
  set g : A := (ψ (lIdealUnit hf.1) : A) with hg
  have hgf : g * f = g := (ψ (lIdealUnit hf.1)).2
  have hfg : f * g = g := (congrArg Subtype.val (hψa (lIdealUnit hf.1))).symm
  have hgg : g * g = g := by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hψ.eq (lIdealUnit hf.1))
    rw [Module.End.mul_apply, hψa (ψ _)] at h1
    exact h1
  rcases hf.2 g hgg hfg hgf with h0 | h1
  · left
    refine LinearMap.ext fun a => ?_
    rw [hψa a, show ψ (lIdealUnit hf.1) = 0 from Subtype.ext h0, smul_zero]
    rfl
  · right
    refine LinearMap.ext fun a => ?_
    rw [hψa a, show ψ (lIdealUnit hf.1) = lIdealUnit hf.1 from Subtype.ext h1,
      ← eq_smul_lIdealUnit]
    rfl

omit [Algebra k A] [FiniteDimensional k A] in
/-- A vector fixed by `x` is fixed by its powers. -/
theorem pow_smul_eq_of_smul_eq {M : Type*} [AddCommGroup M] [Module A M] {x : A} {v : M}
    (h : x • v = v) (n : ℕ) : x ^ n • v = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, h, ih]

include k in
/-- **Essentiality.** For a primitive idempotent `f` and `v = f v ≠ 0`, a submodule `N` of `A f`
with `N v = A v` is all of `A f`: some `y ∈ N` has `y v = v`, so right multiplication by `f y`
is not nilpotent on `A f`, hence invertible (Fitting's lemma), and `f ∈ A (f y) ⊆ N`. -/
theorem eq_top_of_mem_map_lIdealEvalMap (hf : IsPrimitiveIdem f) {M : Type*} [AddCommGroup M]
    [Module A M] {v : M} (hv : f • v = v) (hv0 : v ≠ 0) (N : Submodule A (lIdeal f))
    (hN : v ∈ N.map (lIdealEvalMap f v)) : N = ⊤ := by
  have : FiniteDimensional k (Module.End A (lIdeal f)) :=
    Module.Finite.of_injective (LinearMap.restrictScalarsₗ k A (lIdeal f) (lIdeal f) k)
      (fun _ _ h => LinearMap.ext fun x => LinearMap.congr_fun h x)
  obtain ⟨y, hyN, hy⟩ := hN
  change (y : A) • v = v at hy
  set x := f * (y : A) with hxdef
  have hx : x * f = x := by rw [hxdef, mul_assoc, y.2]
  have hxv : x • v = v := by rw [hxdef, mul_smul, hy, hv]
  rcases Graded.isNilpotent_or_isUnit_of_idempotent k
      (isIdempotentElem_end_lIdeal hf) (lIdealMulRight f x hx) with ⟨n, hn⟩ | hu
  · have h0 : f * x ^ n = 0 := by
      have := congrArg Subtype.val (LinearMap.congr_fun hn (lIdealUnit hf.1))
      rw [lIdealMulRight_pow_apply] at this
      exact this
    have h1 : (f * x ^ n) • v = v := by rw [mul_smul, pow_smul_eq_of_smul_eq hxv, hv]
    rw [h0, zero_smul] at h1
    exact absurd h1.symm hv0
  · obtain ⟨U, hU⟩ := hu
    have h1 := congrArg Subtype.val (LinearMap.congr_fun U.mul_inv (lIdealUnit hf.1))
    rw [hU, Module.End.mul_apply] at h1
    set z : A := ((↑U⁻¹ : Module.End A (lIdeal f)) (lIdealUnit hf.1) : A)
    have hzx : z * x = f := h1
    have hu : lIdealUnit hf.1 ∈ N := by
      have : lIdealUnit hf.1 = (z * f) • y := Subtype.ext (by
        change f = z * f * (y : A)
        rw [mul_assoc, ← hxdef, hzx])
      rw [this]
      exact N.smul_mem _ hyN
    refine eq_top_iff.2 fun a _ => ?_
    rw [eq_smul_lIdealUnit hf.1 a]
    exact N.smul_mem _ hu

omit [Algebra k A] [FiniteDimensional k A] in
/-- `A f` is a projective `A`-module. -/
theorem projective_lIdeal (hf : IsIdempotentElem f) : Module.Projective A (lIdeal f) :=
  Module.Projective.of_split (lIdeal f).subtype
    { toFun := fun b => ⟨b * f, by rw [mem_lIdeal, mul_assoc, hf.eq]⟩
      map_add' := fun a b => Subtype.ext (add_mul a b _)
      map_smul' := fun a b => Subtype.ext (mul_assoc a b _) }
    (by ext y; exact y.2)

/-- **The projective cover** `A f → L`, `y ↦ y (f m)`, for a primitive idempotent `f` with
`f m ≠ 0`. -/
def primitiveCover (f : A) (L : ModuleCat.{u} A) (m : L) : ModuleCat.of A (lIdeal f) ⟶ L :=
  ModuleCat.ofHom (lIdealEvalMap f (f • m))

include k in
/-- **`A f → L` is a projective cover** of the simple module `L`, for a primitive idempotent `f`
with `f m ≠ 0`. -/
theorem isProjectiveCover_primitiveCover (hf : IsPrimitiveIdem f) (L : ModuleCat.{u} A)
    [IsSimpleModule A L] {m : L} (hm : f • m ≠ 0) :
    IsProjectiveCover (primitiveCover f L m) := by
  have hv : f • (f • m) = f • m := by rw [← mul_smul, hf.1.eq]
  have := projective_lIdeal hf.1
  have hsurj : Function.Surjective (lIdealEvalMap f (f • m)) := by
    refine LinearMap.surjective_of_ne_zero fun h => hm ?_
    have := LinearMap.congr_fun h (lIdealUnit hf.1)
    rwa [← hv]
  refine ⟨inferInstance, (ModuleCat.epi_iff_surjective _).2 hsurj, fun {Y} g hg => ?_⟩
  rw [ModuleCat.epi_iff_surjective] at hg ⊢
  have htop := eq_top_of_mem_map_lIdealEvalMap k hf hv hm (LinearMap.range g.hom) (by
    rw [← LinearMap.range_comp]
    obtain ⟨y, hy⟩ := hg (f • m)
    exact ⟨y, hy⟩)
  exact LinearMap.range_eq_top.1 htop

include k in
/-- **Every simple module over a finite-dimensional algebra has a projective cover.** -/
theorem exists_isProjectiveCover (L : ModuleCat.{u} A) (hL : Simple L) :
    ∃ (P : ModuleCat.{u} A) (p : P ⟶ L), IsProjectiveCover p := by
  have : IsSimpleModule A L := (simple_iff_isSimpleModule' L).1 hL
  have : Nontrivial L := IsSimpleModule.nontrivial A L
  obtain ⟨m, hm⟩ := exists_ne (0 : L)
  obtain ⟨f, hf, hfm⟩ := exists_isPrimitiveIdem_smul_ne_zero k m (f := (1 : A))
    IsIdempotentElem.one (by rwa [one_smul])
  exact ⟨_, _, isProjectiveCover_primitiveCover k hf L hfm⟩

end Cover
/-! ### Finiteness of the set of simple modules -/

section Finite

/-- The labels of the simple quotients of submodules of `V`. -/
def subquotientLabels (V : Type*) [AddCommGroup V] [Module A V] : Set (SimpleLabel A) :=
  {l | ∃ (N : Submodule A V) (q : N →ₗ[A] l.simple), Function.Surjective q}

omit [Algebra k A] [FiniteDimensional k A] in
/-- A simple subquotient of `V` whose submodule meets a maximal submodule `V'` nontrivially is a
subquotient of `V'`. -/
theorem mem_subquotientLabels_of_map {V : Type*} [AddCommGroup V] [Module A V]
    (V' : Submodule A V) {l : SimpleLabel A} {N : Submodule A V} (q : N →ₗ[A] l.simple)
    (h : ((V'.comap N.subtype).map q) = ⊤) : l ∈ subquotientLabels V' := by
  let φ : (N.comap V'.subtype) →ₗ[A] N :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨N.comap V'.subtype, q ∘ₗ φ, fun w => ?_⟩
  obtain ⟨n, hn, rfl⟩ := (h ▸ Submodule.mem_top : w ∈ (V'.comap N.subtype).map q)
  exact ⟨⟨⟨n.1, hn⟩, n.2⟩, rfl⟩

omit [Algebra k A] [FiniteDimensional k A] in
/-- A simple subquotient `N ↠ L` of `V` whose submodule `N ∩ V'` is killed is isomorphic to the
top `V ⧸ V'`, for a maximal submodule `V'`. -/
theorem nonempty_linearEquiv_of_map_eq_bot {V : Type*} [AddCommGroup V] [Module A V]
    {V' : Submodule A V} (hV' : IsCoatom V') {L : Type*} [AddCommGroup L] [Module A L]
    [IsSimpleModule A L] {N : Submodule A V} (q : N →ₗ[A] L) (hq : Function.Surjective q)
    (h : ((V'.comap N.subtype).map q) = ⊥) : Nonempty (L ≃ₗ[A] V ⧸ V') := by
  have : IsSimpleModule A (V ⧸ V') := isSimpleModule_iff_isCoatom.2 hV'
  have : Nontrivial L := IsSimpleModule.nontrivial A L
  let π : N →ₗ[A] V ⧸ V' := V'.mkQ ∘ₗ N.subtype
  have hker : LinearMap.ker π = V'.comap N.subtype := by
    ext x
    simp [π, Submodule.Quotient.mk_eq_zero]
  have hπ0 : π ≠ 0 := by
    intro h0
    have htop : V'.comap N.subtype = ⊤ := by rw [← hker, h0, LinearMap.ker_zero]
    rw [htop, Submodule.map_top, LinearMap.range_eq_top.2 hq] at h
    exact top_ne_bot h
  have hπ : Function.Surjective π := LinearMap.surjective_of_ne_zero hπ0
  have hle : LinearMap.ker π ≤ LinearMap.ker q := by
    rw [hker]
    intro x hx
    have : q x ∈ (V'.comap N.subtype).map q := Submodule.mem_map_of_mem hx
    rw [h] at this
    exact (Submodule.mem_bot A).1 this
  have hqtop : LinearMap.ker q ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy⟩ := exists_ne (0 : L)
    obtain ⟨n, rfl⟩ := hq y
    exact hy (LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top))
  have heq : LinearMap.ker π = LinearMap.ker q :=
    ((LinearMap.isCoatom_ker_of_surjective hπ).le_iff.1 hle).resolve_left hqtop |>.symm
  exact ⟨(q.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ heq.symm).trans (π.quotKerEquivOfSurjective hπ))⟩

omit [FiniteDimensional k A] in
include k in
/-- **Finitely many simple subquotients**: a module that is finite-dimensional over `k` has
finitely many simple subquotients up to isomorphism (induction on the dimension, through a
maximal submodule). -/
theorem finite_subquotientLabels (n : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module A V]
    [Module k V] [IsScalarTower k A V] [FiniteDimensional k V], Module.finrank k V = n →
      (subquotientLabels (A := A) V).Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ _ hn
    by_cases hV : Subsingleton V
    · refine Set.Finite.subset Set.finite_empty fun l ⟨N, q, hq⟩ => ?_
      have : Nontrivial l.simple := IsSimpleModule.nontrivial A l.simple
      obtain ⟨y, hy⟩ := exists_ne (0 : l.simple)
      obtain ⟨x, rfl⟩ := hq y
      exact hy (by rw [Subsingleton.elim x 0, map_zero])
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.1 hV
      have : Module.Finite A V := Module.Finite.of_restrictScalars_finite k A V
      obtain ⟨V', hV', -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A V)).resolve_left
        bot_ne_top
      have : FiniteDimensional k V' :=
        Module.Finite.of_injective (V'.subtype.restrictScalars k) Subtype.val_injective
      have hlt : Module.finrank k V' < n := by
        rw [← hn]
        exact Submodule.finrank_lt (s := V'.restrictScalars k)
          fun h => hV'.1 ((Submodule.restrictScalars_eq_top_iff k A V).1 h)
      have hfin := ih _ hlt V' rfl
      have : IsSimpleModule A (V ⧸ V') := isSimpleModule_iff_isCoatom.2 hV'
      obtain ⟨l₀, ⟨i₀⟩⟩ := SimpleLabel.exists_iso (ModuleCat.of A (V ⧸ V')) inferInstance
      refine (hfin.insert l₀).subset fun l ⟨N, q, hq⟩ => ?_
      rcases eq_bot_or_eq_top ((V'.comap N.subtype).map q) with h | h
      · obtain ⟨e⟩ := nonempty_linearEquiv_of_map_eq_bot hV' q hq h
        exact Or.inl (SimpleLabel.eq_of_iso _ _ ⟨e.toModuleIso ≪≫ i₀⟩)
      · exact Or.inr (mem_subquotientLabels_of_map V' q h)

include k in
/-- **There are finitely many simple modules** over a finite-dimensional algebra, up to
isomorphism. -/
theorem finite_simpleLabel : Finite (SimpleLabel A) := by
  refine Set.finite_univ_iff.1 ((finite_subquotientLabels k _ A rfl).subset fun l _ => ?_)
  have : Nontrivial l.simple := IsSimpleModule.nontrivial A l.simple
  obtain ⟨y, hy⟩ := exists_ne (0 : l.simple)
  exact ⟨⊤, LinearMap.toSpanSingleton A l.simple y ∘ₗ (⊤ : Submodule A A).subtype,
    fun z => by
      obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective A hy z
      exact ⟨⟨a, trivial⟩, rfl⟩⟩

end Finite

end

end Categorification.TensorProductCategorification
