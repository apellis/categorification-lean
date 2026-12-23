/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Webster
-/
import Categorification.KLR.Crystal.CyclotomicInflation
import Categorification.KLR.Crystal.Lemma314
import Categorification.KLR.Crystal.CrystalOps
import Categorification.KLR.Cor319
import Categorification.Sl2Categorification.TopDividedPowerSimple
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Heads of cyclotomic divided powers and Khovanov–Lauda's crystal operators

Let `R^Λ(β)` be the undeformed cyclotomic quotient (`a_j = X^{m_j}`) of a KLR algebra over a
field whose parameters `Q` satisfy the hypotheses of Khovanov–Lauda I, §3.2 (as recorded in
`lemma_3_14`: `Q_{ab} = P_{ba}(u, v) P_{ab}(v, u)` with `P_{ab} ≠ 0`), with unit leading
coefficients (so `R^Λ(β)` is finite-dimensional) and `Q_{ij}(0, v)` a unit multiple of a power of
`v` (so the dots are nilpotent, Brundan–Kleshchev, Lemma 2.1). For a simple `R^Λ(β)`-module `D`,
placed in its block of the category of all weight-graded modules (`single`):

* the cyclotomic crystal operator `f̃_i D = hd (F_i^Λ D)` is zero or simple, and its inflation
  is Khovanov–Lauda's `f̃_i (inf^Λ D) = hd Ind(D ⊠ L(i))` (`crystalF_single`; KL I,
  arXiv:0803.4121v2, Lemma 3.15, through Lauda–Vazirani, arXiv:0909.1810v2, §2.6);
* the head of the divided power `F_i^{(r)} D` is `f̃_i^r D`, and is zero or simple
  (`head_totalDivE_single`, `head_totalDivE_single_simple`; Brundan–Davidson,
  arXiv:1603.08938v2, Theorem 4.31 (2), and (3) for `F`).

The proof compares the hom spaces: `Hom(F_i^{(r)} D, S)^{⊕ r!} ≅ Hom(D, (E_i^Λ)^r S)`
(Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13, and the adjunction), and the block of
`(E_i^Λ)^r S` at `β` is KL I's `Δ_{i^r} S` (`restrictPow_equiv`), whose socle is
`(ẽ_i^r S)^{⊕ r!}` (KL I, Lemma 3.14). Cancelling the factorials, `Hom(F_i^{(r)} D, S)` is
one-dimensional when `D ≅ ẽ_i^r S` and zero otherwise; the simple quotients of `F_i^{(r)} D`
are then all isomorphic, by induction on `r` through `F_i^{(r+1)} D ↠ F_i^{(1)} F_i^{(r)} D`'s
simple quotients and KL I, Lemma 3.15.

Brundan–Davidson's Theorem 4.31 is stated for categorical actions over an algebraically closed
field, with no condition on `Q`; the statements here are for the cyclotomic action, over any
field, and their hypotheses on `Q` are those of the route through KL I §3.2.

## Main results

* `KLR.CyclotomicAction.crystalF_single`.
* `KLR.CyclotomicAction.head_totalDivE_single`, `head_totalDivE_single_simple`.
-/

namespace Categorification.KLR.CyclotomicAction

open CategoryTheory CategoryTheory.Limits KLRAlgebra Sl2

universe u v u₁ t

noncomputable section

/-! ### Simple quotients and heads of modules over an Artinian ring -/

section Algebra

variable {R : Type t} [Ring R]

/-- A nonzero module over an Artinian ring has a simple quotient. -/
theorem exists_simple_quotient [IsArtinianRing R] (M : ModuleCat.{t} R) (h : ¬ IsZero M) :
    ∃ S : ModuleCat.{t} R, IsSimpleModule R S ∧ Nontrivial (M ⟶ S) := by
  have aux (X : Type t) [AddCommGroup X] [Module R X] :
      Nontrivial X → ∃ S : ModuleCat.{t} R, IsSimpleModule R S ∧
        ∃ f : X →ₗ[R] S, Function.Surjective f := by
    refine IsSemiprimaryRing.induction R R X (P := fun Y => Nontrivial Y →
      ∃ S : ModuleCat.{t} R, IsSimpleModule R S ∧ ∃ f : Y →ₗ[R] S, Function.Surjective f)
      (fun Y _ _ _ _ _ _ hy => ?_) (fun Y _ _ _ _ hs hq hy => ?_)
    · obtain ⟨U, hu⟩ := IsCoatomic.exists_coatom (α := Submodule R Y)
      exact ⟨ModuleCat.of R (Y ⧸ U), isSimpleModule_iff_isCoatom.mpr hu, U.mkQ, U.mkQ_surjective⟩
    · let N : Submodule R Y := Ring.jacobson R • ⊤
      by_cases e : N = ⊤
      · let u := (LinearEquiv.ofEq N ⊤ e).trans Submodule.topEquiv
        obtain ⟨S, hS, f, hf⟩ := hs (u.toEquiv.nontrivial_congr.mpr hy)
        exact ⟨S, hS, f.comp u.symm.toLinearMap, hf.comp u.symm.surjective⟩
      · obtain ⟨S, hS, f, hf⟩ := hq (Submodule.Quotient.nontrivial_iff.mpr e)
        exact ⟨S, hS, f.comp N.mkQ, hf.comp N.mkQ_surjective⟩
  obtain ⟨S, hS, f, hf⟩ := aux M (not_subsingleton_iff_nontrivial.mp
    (fun e => h (ModuleCat.isZero_iff_subsingleton.mpr e)))
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨m, rfl⟩ := hf s
  exact ⟨S, hS, ⟨ModuleCat.ofHom f, 0, fun e => hs (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom e) m)⟩⟩

/-- If all simple quotients of `M` are isomorphic to `S` and the maps `M ⟶ S` are proportional,
the head of `M` is `S`. -/
theorem nonempty_moduleHead_iso {M S : ModuleCat.{t} R} [IsSimpleModule R S]
    (f : M ⟶ S) (hf : f ≠ 0)
    (unique : ∀ T : ModuleCat.{t} R, IsSimpleModule R T → Nontrivial (M ⟶ T) → Nonempty (T ≅ S))
    (ker : ∀ g : M ⟶ S, LinearMap.ker f.hom ≤ LinearMap.ker g.hom) :
    Nonempty (moduleHead M ≅ S) := by
  have he : Module.jacobson R M = LinearMap.ker f.hom := by
    refine le_antisymm (IsSemisimpleModule.jacobson_le_ker R R M S f.hom) (le_sInf ?_)
    intro U hu
    let T := ModuleCat.of R (M ⧸ U)
    have ht : IsSimpleModule R T := isSimpleModule_iff_isCoatom.mpr hu
    have := IsSimpleModule.nontrivial R T
    have hn : ModuleCat.ofHom U.mkQ ≠ 0 := by
      intro h
      obtain ⟨t, hne⟩ := exists_ne (0 : T)
      obtain ⟨m, rfl⟩ := U.mkQ_surjective t
      exact hne (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) m)
    obtain ⟨e⟩ := unique T ht ⟨_, _, hn⟩
    intro m hm
    have hz := ker (ModuleCat.ofHom U.mkQ ≫ e.hom) hm
    exact (Submodule.Quotient.mk_eq_zero U).mp (e.toLinearEquiv.map_eq_zero_iff.mp hz)
  have hn : f.hom ≠ 0 := fun e => hf (ModuleCat.hom_ext e)
  exact ⟨(Submodule.quotEquivOfEq _ _ he).toModuleIso ≪≫
    (f.hom.quotKerEquivOfSurjective (LinearMap.surjective_of_ne_zero hn)).toModuleIso⟩

end Algebra

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {m : I → ℕ}
  {C : QuantumGroup.CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => CycKLR k Q (fun j : I => (Polynomial.X : Polynomial k) ^ m j)
local notation "TC" => TotalCat.{u, v, 0} Q (fun j : I => (Polynomial.X : Polynomial k) ^ m j) RD Λ
local notation "P₀" => single.{u, v, 0} RD Λ
set_option hygiene true
set_option quotPrecheck true

/-! ### Hom spaces of divided powers -/

section Adjunction

private def adjLinear {A : Type*} [Category* A] [Preadditive A] [Linear k A]
    {F E : A ⥤ A} [F.Additive] [F.Linear k] (a₀ : F ⊣ E) (M N : A) :
    (F.obj M ⟶ N) ≃ₗ[k] (M ⟶ E.obj N) :=
  LinearEquiv.symm { (a₀.homEquiv M N).symm with
    map_add' := fun _ _ => by simp [Adjunction.homEquiv_counit]
    map_smul' := fun _ _ => by simp [Adjunction.homEquiv_counit] }

private def ordinary (i : I) (M N : TC) (r : ℕ) :
    ((Epow (totalE Q _ RD Λ i) r).obj M ⟶ N) ≃ₗ[k] (M ⟶ (totalF Q _ RD Λ i).obj^[r] N) := by
  induction r generalizing N with
  | zero => exact LinearEquiv.refl k _
  | succ r ih =>
    exact (adjLinear (totalAdj Q _ RD Λ i) _ N).trans (ih _)

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- `Hom(F_i^{(r)} M, N)^{⊕ r!} ≅ Hom(M, (E_i^Λ)^r N)`: the adjunction `F_i^Λ ⊣ E_i^Λ` and the
decomposition `(F_i^Λ)^r ≅ (F_i^{(r)})^{⊕ r!}` (Chuang–Rouquier, arXiv:math/0407205v2,
Lemma 5.13). -/
theorem exists_factorial_homEquiv (i : I) (r : ℕ) (M N : TC) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J = r.factorial ∧
      Nonempty ((J → ((totalDivE Q _ RD Λ i r).obj M ⟶ N)) ≃ₗ[k]
        (M ⟶ (totalF Q _ RD Λ i).obj^[r] N)) := by
  obtain ⟨J, fj, dj, hc, ⟨e⟩⟩ := (totalNilHecke Q _ RD Λ i).exists_iso_biproduct_divObj k r M
  exact ⟨J, fj, hc, ⟨(biproductHomLinearEquiv (J := J) k _ N).symm.trans
    ((Linear.homCongr k e (Iso.refl N)).trans (ordinary RD Λ i M N r))⟩⟩

end Adjunction

/-! ### Hom spaces into Khovanov–Lauda's restrictions -/

variable {P : I → I → MvPolynomial (Fin 2) k}
  (hPQ : ∀ a b, a ≠ b → Q a b = P b a * MvPolynomial.rename ![1, 0] (P a b))
  (hP : ∀ a b, a ≠ b → P a b ≠ 0)
  (hQ : ∀ i j : I, i ≠ j → IsUnit (polyInY (Q i j)).leadingCoeff)
  (hQ0 : ∀ i j : I, i ≠ j → ∃ (c : k) (d : ℕ), IsUnit c ∧
    MvPolynomial.aeval (![0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) k) (Q i j) =
      MvPolynomial.C c * MvPolynomial.X 1 ^ d)

variable {β ν : Multiset I}

include hQ in
private theorem fin (D : ModuleCat.{max u v} (𝐑 β)) [IsSimpleModule (𝐑 β) D] :
    Module.Finite k (Inflated D) :=
  inflated_finite D hQ (fun _ => Polynomial.monic_X_pow _)

include hQ in
private theorem artinian (β : Multiset I) : IsArtinianRing (𝐑 β) := by
  have : Module.Finite k (𝐑 β) := CycKLR.module_finite hQ (fun _ => Polynomial.monic_X_pow _)
  exact IsArtinianRing.of_finite k _

/-- Maps into KL I's restriction `Δ_ν S` (arXiv:0803.4121v2, §3.2). -/
abbrev TailHom (D : ModuleCat.{max u v} (𝐑 β)) (S : ModuleCat.{max u v} (𝐑 (β + ν))) :=
  Inflated D →ₗ[KLRAlgebra k Q β] ResLeft Q β ν (Inflated S)

variable {i : I} (hi : ∀ j ∈ ν, j = i)
  (S : ModuleCat.{max u v} (𝐑 (β + ν))) [IsSimpleModule (𝐑 (β + ν)) S]
  (D : ModuleCat.{max u v} (𝐑 β)) [IsSimpleModule (𝐑 β) D]

include hi hQ in
/-- There is no nonzero map into `Δ_ν S` above `ε_i(S)` (KL I, arXiv:0803.4121v2, §3.2). -/
private theorem tailHom_eq_zero (h : epsI Q (β + ν) i (Inflated S) < ν.card) (f : TailHom D S) :
    f = 0 := by
  have := fin hQ S
  have := IsSimpleModule.nontrivial (𝐑 (β + ν)) S
  by_contra hf
  apply h.not_ge
  exact (exists_isAtom_resLeft_iff hi).1 ⟨LinearMap.range f,
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr
      (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm)⟩

variable (hone : ν.card = 1)

include hi hone hPQ hP hQ hQ0 in
/-- One-step branching (KL I, arXiv:0803.4121v2, Corollary 3.12 and Lemma 3.15): a nonzero
map `D → Δ_i S` exists iff `ẽ_i S ≅ D` iff `f̃_i D ≅ S`, and such maps are proportional. -/
private theorem branching :
    ((∃ f : TailHom D S, f ≠ 0) ↔
        Nonempty (CrystalE Q β ν (Inflated S) ≃ₗ[KLRAlgebra k Q β] Inflated D)) ∧
    ((∃ f : TailHom D S, f ≠ 0) ↔
        Nonempty (CrystalF Q β hi (Inflated D) ≃ₗ[KLRAlgebra k Q (β + ν)] Inflated S)) ∧
    ∀ f : TailHom D S, f ≠ 0 → ∀ g : TailHom D S, ∃ c : k, g = c • f := by
  have := fin hQ D
  have := fin hQ S
  have := IsSimpleModule.nontrivial (𝐑 β) D
  have range_eq (f : TailHom D S) (hf : f ≠ 0) :
      crystalESub Q β ν (Inflated S) = LinearMap.range f :=
    crystalESub_eq_of_isAtom hi hone hPQ hP (inflated_nil m hQ0 S)
      (isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr
        (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm))
  have h : (∃ f : TailHom D S, f ≠ 0) ↔
      Nonempty (CrystalE Q β ν (Inflated S) ≃ₗ[KLRAlgebra k Q β] Inflated D) := by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨(LinearEquiv.ofEq _ _ (range_eq f hf)).trans
        (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm⟩
    · rintro ⟨e⟩
      refine ⟨(crystalESub Q β ν (Inflated S)).subtype.comp e.symm.toLinearMap, ?_⟩
      intro he
      obtain ⟨d, hd⟩ := exists_ne (0 : Inflated D)
      exact hd (e.symm.map_eq_zero_iff.mp (Subtype.ext (LinearMap.congr_fun he d)))
  refine ⟨h, h.trans (lemma_3_15 hi hone hPQ hP (inflated_nil m hQ0 D)
    (inflated_nil m hQ0 S)).symm, ?_⟩
  intro f hf g
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, zero_smul]⟩
  let e := LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)
  let t := g.codRestrict (LinearMap.range f) fun d => by
    rw [← range_eq f hf, range_eq g hg]
    exact ⟨d, rfl⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isSimpleModule hPQ hP (inflated_nil m hQ0 D)
    (e.symm.toLinearMap.comp t)
  refine ⟨c, LinearMap.ext fun d => ?_⟩
  have he := congrArg f (hc d)
  change f (e.symm (t d)) = f (c • d) at he
  rw [show f (e.symm (t d)) = g d from congrArg Subtype.val (e.apply_symm_apply (t d)),
    ← LinearMap.coe_restrictScalars k f, map_smul] at he
  exact he

omit [IsSimpleModule (𝐑 (β + ν)) S] [IsSimpleModule (𝐑 β) D] in
private theorem copies_nontrivial {J V : Type*} [Nonempty J] :
    Nontrivial (J → V) ↔ Nontrivial V := by
  constructor
  · intro h
    by_contra! hs
    exact not_subsingleton (J → V) inferInstance
  · intro h
    infer_instance

private def post {R X' Y' Z' : Type*} [Ring R] [Algebra k R]
    [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y'] [Module k Y']
    [IsScalarTower k R Y'] [AddCommGroup Z'] [Module R Z'] [Module k Z'] [IsScalarTower k R Z']
    (e : Y' ≃ₗ[R] Z') : (X' →ₗ[R] Y') ≃ₗ[k] (X' →ₗ[R] Z') where
  toFun f := e.toLinearMap.comp f
  invFun f := e.symm.toLinearMap.comp f
  left_inv f := LinearMap.ext fun x => e.symm_apply_apply (f x)
  right_inv f := LinearMap.ext fun x => e.apply_symm_apply (f x)
  map_add' f g := LinearMap.ext fun x => map_add e (f x) (g x)
  map_smul' c f := LinearMap.ext fun x => map_smul (e.restrictScalars k) c (f x)

/-- KL I's `ẽ_i^n S` (arXiv:0803.4121v2, Lemma 3.13) with `ν = i^n` given as a multiset. -/
abbrev crystalIter (hi : ∀ j ∈ ν, j = i) (S : ModuleCat.{max u v} (𝐑 (β + ν))) :=
  KLRMod.eIter i β ν.card
    ((KLRMod.of (Q := Q) (ν := β + ν) (Inflated S)).cast (add_replicate_eq hi))

omit [IsSimpleModule (𝐑 (β + ν)) S] [IsSimpleModule (𝐑 β) D] in
private def toSocle :
    TailHom D S ≃ₗ[k] (Inflated D →ₗ[KLRAlgebra k Q β]
      resLeftSocle Q β ν (Inflated S)) := by
  let U := resLeftSocle Q β ν (Inflated S)
  refine LinearEquiv.symm (LinearEquiv.ofBijective
    (show (Inflated D →ₗ[KLRAlgebra k Q β] U) →ₗ[k] _ from
      { toFun := fun f => U.subtype.comp f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) ⟨?_, ?_⟩)
  · intro f g h
    exact LinearMap.ext fun d => Subtype.ext (LinearMap.congr_fun h d)
  · intro f
    by_cases hf : f = 0
    · exact ⟨0, hf.symm⟩
    have := IsSimpleModule.nontrivial (𝐑 β) D
    have he := LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)
    have le : LinearMap.range f ≤ U := le_resLeftSocle _ (IsSimpleModule.congr he.symm)
    exact ⟨f.codRestrict U fun d => le ⟨d, rfl⟩, rfl⟩

include hPQ hP hQ hQ0 in
/-- KL I, Lemma 3.14: maps `D → Δ_{i^n} S` are `n!` copies of maps `D → ẽ_i^n S`. -/
private theorem iterSpec (hle : ν.card ≤ epsI Q (β + ν) i (Inflated S)) :
    (crystalIter hi S).Good ∧
    Nonempty (TailHom D S ≃ₗ[k] (Fin ν.card.factorial →
      (Inflated D →ₗ[KLRAlgebra k Q β] (crystalIter hi S).carrier))) := by
  have := fin hQ S
  have := IsSimpleModule.nontrivial (KLRAlgebra k Q (β + ν)) (Inflated S)
  have := (nontrivial_resSub_iff hi).2 hle
  have : IsArtinian (TensorKLR Q β ν) (ResSub Q β ν (Inflated S)) :=
    isArtinian_of_tower k inferInstance
  obtain ⟨T, hT, -⟩ := (eq_bot_or_exists_atom_le
    (⊤ : Submodule (TensorKLR Q β ν) (ResSub Q β ν (Inflated S)))).resolve_left top_ne_bot
  have := isSimpleModule_iff_isAtom.mpr hT
  obtain ⟨he, ⟨e⟩⟩ := lemma_3_14 hi hPQ hP (inflated_nil m hQ0 S) hle T
  rw [← he] at e
  refine ⟨?_, ⟨((toSocle S D).trans (post e)).trans (LinearEquiv.linearMapPi k).symm⟩⟩
  have hg : (KLRMod.of (Q := Q) (ν := β + ν) (Inflated S)).Good :=
    ⟨inferInstance, inferInstance, inflated_nil m hQ0 S⟩
  exact (KLRMod.eIter_spec (i := i) hPQ hP _ _ _ (hg.cast (add_replicate_eq hi))
    (by rw [KLRMod.epsI_cast]; exact hle)).1

omit [IsSimpleModule (𝐑 (β + ν)) S] [IsSimpleModule (𝐑 β) D] in
private theorem cancelCopies {J L X' Y' : Type*} [Fintype J] [Fintype L]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (e : (J → X') ≃ₗ[k] (L → Y')) (h : Fintype.card J = Fintype.card L)
    (hp : 0 < Fintype.card J) (u : Y' ≃ₗ[k] k) : Module.finrank k X' = 1 := by
  have := Fintype.card_pos_iff.mp hp
  have := LinearEquiv.finiteDimensional u.symm
  have := LinearEquiv.finiteDimensional e.symm
  have : Module.Finite k X' := Module.Finite.of_surjective
    (LinearMap.proj (R := k) (φ := fun _ : J => X') (Classical.arbitrary J))
    fun x => ⟨fun _ => x, rfl⟩
  have he := e.finrank_eq
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, smul_eq_mul, smul_eq_mul, ← h, u.finrank_eq,
    Module.finrank_self] at he
  exact Nat.eq_of_mul_eq_mul_left hp he

omit [IsSimpleModule (𝐑 (β + ν)) S] in
include hPQ hP hQ hQ0 in
/-- KL I, Corollary 3.19: `End(inf^Λ D) = k`. -/
private theorem schur :
    Nonempty ((Inflated D →ₗ[KLRAlgebra k Q β] Inflated D) ≃ₗ[k] k) := by
  have := fin hQ D
  have := IsSimpleModule.nontrivial (KLRAlgebra k Q β) (Inflated D)
  let f : k →ₗ[k] (Inflated D →ₗ[KLRAlgebra k Q β] Inflated D) :=
    LinearMap.toSpanSingleton k _ LinearMap.id
  refine ⟨(LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro c d h
    obtain ⟨x, hx⟩ := exists_ne (0 : Inflated D)
    exact (smul_left_injective k hx) (LinearMap.congr_fun h x)
  · intro g
    obtain ⟨c, hc⟩ := exists_eq_smul_of_isSimpleModule hPQ hP (inflated_nil m hQ0 D) g
    exact ⟨c, LinearMap.ext fun d => (hc d).symm⟩

/-! ### Divided powers of a single block -/

/-- The divided power `F_i^{(r)} D` of the block module `D` placed in its block. -/
abbrev power (i : I) (r : ℕ) {β : Multiset I} (D : ModuleCat.{max u v} (𝐑 β)) : TC :=
  (totalDivE Q _ RD Λ i r).obj (P₀ D)

omit [IsSimpleModule (𝐑 (β + ν)) S] [IsSimpleModule (𝐑 β) D] in
private theorem tailEquiv (r : ℕ) (hr : ν = Multiset.replicate r i) :
    Nonempty ((P₀ D ⟶ restrictPow RD Λ i S r) ≃ₗ[k] TailHom D S) := by
  subst ν
  obtain ⟨e⟩ := restrictPow_equiv RD Λ i r S
  exact ⟨(evalHom (.inl (single_supported RD Λ D))).trans
    ((Linear.homCongr k (eqToIso (atBlock_single RD Λ D)) (Iso.refl _)).trans
      ((inflateHom D _).trans (post e)))⟩

omit [IsSimpleModule (𝐑 β) D] in
private theorem adjNonzero {γ : Multiset I} (T : ModuleCat.{max u v} (𝐑 γ)) (i : I) (r : ℕ) :
    Nontrivial (power RD Λ i r D ⟶ P₀ T) ↔ Nontrivial (P₀ D ⟶ restrictPow RD Λ i T r) := by
  obtain ⟨J, fj, hc, ⟨e⟩⟩ := exists_factorial_homEquiv RD Λ i r (P₀ D) (P₀ T)
  have : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ r.factorial_pos)
  exact copies_nontrivial.symm.trans e.toEquiv.nontrivial_congr

include hPQ hP hQ hQ0 in
/-- Divided branching (KL I, arXiv:0803.4121v2, Lemmas 3.13–3.14 and Corollary 3.19):
`Hom(F_i^{(r)} D, S)` is nonzero iff `ẽ_i^r S ≅ D`, and then it is one-dimensional. -/
private theorem dividedHom (r : ℕ) (hr : ν = Multiset.replicate r i) :
    (Nontrivial (power RD Λ i r D ⟶ P₀ S) ↔
      Nonempty ((crystalIter hi S).carrier ≃ₗ[KLRAlgebra k Q β] Inflated D)) ∧
    (Nontrivial (power RD Λ i r D ⟶ P₀ S) →
      Module.finrank k (power RD Λ i r D ⟶ P₀ S) = 1) := by
  obtain ⟨t⟩ := tailEquiv RD Λ S D r hr
  have nz := (adjNonzero RD Λ D S i r).trans t.toEquiv.nontrivial_congr
  have le (h : Nontrivial (TailHom D S)) : ν.card ≤ epsI Q (β + ν) i (Inflated S) := by
    obtain ⟨f, hf⟩ := exists_ne (0 : TailHom D S)
    exact le_of_not_gt fun lt => hf (tailHom_eq_zero hQ hi S D lt f)
  have := fin hQ S
  have g : (KLRMod.of (Q := Q) (ν := β + ν) (Inflated S)).Good :=
    ⟨inferInstance, inferInstance, inflated_nil m hQ0 S⟩
  have pos : Nonempty (Fin ν.card.factorial) := ⟨⟨0, Nat.factorial_pos _⟩⟩
  have iff : Nontrivial (TailHom D S) ↔
      Nonempty ((crystalIter hi S).carrier ≃ₗ[KLRAlgebra k Q β] Inflated D) := by
    constructor
    · intro h
      obtain ⟨hg, ⟨u⟩⟩ := iterSpec hPQ hP hQ hQ0 hi S D (le h)
      have := hg.simple
      have := copies_nontrivial.mp (u.toEquiv.nontrivial_congr.mp h)
      obtain ⟨f, hf⟩ := exists_ne
        (0 : Inflated D →ₗ[KLRAlgebra k Q β] (crystalIter hi S).carrier)
      exact ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).symm⟩
    · rintro ⟨e⟩
      have hn := IsSimpleModule.nontrivial (KLRAlgebra k Q β) (Inflated D)
      have hle := (KLRMod.nontrivial_eIter_iff (i := i) hPQ hP
        (g.cast (add_replicate_eq hi))).mp (e.toEquiv.nontrivial_congr.mpr hn)
      rw [KLRMod.epsI_cast] at hle
      obtain ⟨-, ⟨u⟩⟩ := iterSpec hPQ hP hQ hQ0 hi S D hle
      obtain ⟨d, hd⟩ := exists_ne (0 : Inflated D)
      exact u.toEquiv.nontrivial_congr.mpr (copies_nontrivial.mpr
        ⟨e.symm.toLinearMap, 0, fun he => hd (e.symm.map_eq_zero_iff.mp
          (LinearMap.congr_fun he d))⟩)
  refine ⟨nz.trans iff, fun h => ?_⟩
  obtain ⟨e⟩ := iff.mp (nz.mp h)
  obtain ⟨-, ⟨u⟩⟩ := iterSpec hPQ hP hQ hQ0 hi S D (le (nz.mp h))
  obtain ⟨J, fj, hc, ⟨w⟩⟩ := exists_factorial_homEquiv RD Λ i r (P₀ D) (P₀ S)
  obtain ⟨s⟩ := schur hPQ hP hQ hQ0 D
  exact cancelCopies ((w.trans t).trans u) (by simp [hc, hr])
    (by rw [hc]; exact Nat.factorial_pos _) ((post e).trans s)

/-! ### Chains of simple quotients -/

section Chains

variable {γ : Multiset I}

omit [IsSimpleModule (𝐑 β) D] in
private def fromPlaced (N : TC) : (P₀ D ⟶ N) ≃ₗ[k] (D ⟶ atBlock N β) :=
  (evalHom (.inl (single_supported RD Λ D))).trans
    (Linear.homCongr k (eqToIso (atBlock_single RD Λ D)) (Iso.refl _))

omit [IsSimpleModule (𝐑 β) D] in
private def toPlaced (N : TC) : (N ⟶ P₀ D) ≃ₗ[k] (atBlock N β ⟶ D) :=
  (evalHom (.inr (single_supported RD Λ D))).trans
    (Linear.homCongr k (Iso.refl _) (eqToIso (atBlock_single RD Λ D)))

include hQ in
private theorem simpleSub (M : ModuleCat.{max u v} (𝐑 β)) [Nontrivial M] :
    ∃ U : ModuleCat.{max u v} (𝐑 β), IsSimpleModule (𝐑 β) U ∧ Nontrivial (U ⟶ M) := by
  have := artinian (m := m) hQ β
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let N := Submodule.span (𝐑 β) {x}
  have := isArtinian_span_of_finite (𝐑 β) (M := M) (Set.finite_singleton x)
  have : Nontrivial N := ⟨⟨⟨x, Submodule.subset_span (Set.mem_singleton x)⟩, 0,
    fun e => hx (congrArg Subtype.val e)⟩⟩
  obtain ⟨U, hu, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule (𝐑 β) N)).resolve_left top_ne_bot
  have hs := isSimpleModule_iff_isAtom.mpr hu
  have := IsSimpleModule.nontrivial (𝐑 β) U
  obtain ⟨y, h⟩ := exists_ne (0 : U)
  exact ⟨ModuleCat.of _ U, hs, ⟨ModuleCat.ofHom (N.subtype.comp U.subtype), 0,
    fun e => h (Subtype.ext (Subtype.ext (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) y)))⟩⟩

include hQ in
private theorem predecessor (T : ModuleCat.{max u v} (𝐑 γ)) [IsSimpleModule (𝐑 γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i) (hle : r ≤ epsI Q γ i (Inflated T)) :
    ∃ U : ModuleCat.{max u v} (𝐑 β), IsSimpleModule (𝐑 β) U ∧
      Nontrivial (power RD Λ i r U ⟶ P₀ T) := by
  subst γ
  have := IsSimpleModule.nontrivial (𝐑 (β + Multiset.replicate r i)) T
  obtain ⟨e⟩ := restrictPow_equiv RD Λ i r T
  have ht : ∀ j ∈ Multiset.replicate r i, j = i := fun _ h => Multiset.eq_of_mem_replicate h
  have hn : Nontrivial (atBlock (restrictPow RD Λ i T r) β) :=
    e.toEquiv.nontrivial_congr.mpr ((nontrivial_resSub_iff ht).mpr (by
      rw [Multiset.card_replicate]; exact hle))
  obtain ⟨U, hu, hf⟩ := simpleSub hQ (atBlock (restrictPow RD Λ i T r) β)
  exact ⟨U, hu, (adjNonzero RD Λ U T i r).mpr ((fromPlaced RD Λ U _).toEquiv.nontrivial_congr.mpr hf)⟩

private theorem monoPlaced {N : TC} (f : P₀ D ⟶ N) (hf : f ≠ 0) : Mono f := by
  constructor
  intro Z g h e
  apply (evalHom (M := Z) (N := P₀ D) (.inr (single_supported RD Λ D))).injective
  change g _ (blockAt RD Λ β) = h _ (blockAt RD Λ β)
  have ne : (f _ (blockAt RD Λ β)).hom ≠ 0 := fun hz =>
    hf ((evalHom (N := N) (.inl (single_supported RD Λ D))).injective (ModuleCat.hom_ext hz))
  have : IsSimpleModule (𝐑 β) (atBlock (P₀ D) β) :=
    IsSimpleModule.congr (eqToIso (atBlock_single RD Λ D)).toLinearEquiv
  have : Mono (f _ (blockAt RD Λ β)) :=
    (ModuleCat.mono_iff_injective _).mpr (LinearMap.injective_of_ne_zero ne)
  exact (cancel_mono (f _ (blockAt RD Λ β))).mp (congrFun (congrFun e _) (blockAt RD Λ β))

omit [IsSimpleModule (𝐑 β) D] in
private theorem joinSteps (T : ModuleCat.{max u v} (𝐑 γ)) {r : ℕ} [IsSimpleModule (𝐑 γ) T]
    {δ : Multiset I} (V : ModuleCat.{max u v} (𝐑 δ))
    (h : Nontrivial (power RD Λ i r D ⟶ P₀ T))
    (ht : Nontrivial (power RD Λ i 1 T ⟶ P₀ V)) :
    Nontrivial (power RD Λ i (r + 1) D ⟶ P₀ V) := by
  have := (adjNonzero RD Λ T V i 1).mp ht
  obtain ⟨g, hg⟩ := exists_ne (0 : P₀ T ⟶ restrictPow RD Λ i V 1)
  have := monoPlaced RD Λ T g hg
  obtain ⟨f, hf⟩ := exists_ne (0 : power RD Λ i r D ⟶ P₀ T)
  have hn : Nontrivial (power RD Λ i r D ⟶ restrictPow RD Λ i V 1) :=
    ⟨f ≫ g, 0, fun e => hf ((cancel_mono g).mp (e.trans zero_comp.symm))⟩
  obtain ⟨J, fj, hc, ⟨u⟩⟩ := exists_factorial_homEquiv RD Λ i r (P₀ D) (restrictPow RD Λ i V 1)
  have : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ r.factorial_pos)
  exact (adjNonzero RD Λ D V i (r + 1)).mpr
    (u.toEquiv.nontrivial_congr.mp (copies_nontrivial.mpr hn))

include hPQ hP hQ hQ0 in
private theorem sameSource (T : ModuleCat.{max u v} (𝐑 γ)) [IsSimpleModule (𝐑 γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i)
    {U : ModuleCat.{max u v} (𝐑 β)} [IsSimpleModule (𝐑 β) U]
    (h : Nontrivial (power RD Λ i r D ⟶ P₀ T))
    (hu : Nontrivial (power RD Λ i r U ⟶ P₀ T)) : Nonempty (D ≅ U) := by
  subst γ
  have ht : ∀ j ∈ Multiset.replicate r i, j = i := fun _ h => Multiset.eq_of_mem_replicate h
  obtain ⟨e⟩ := (dividedHom RD Λ hPQ hP hQ hQ0 ht T D r rfl).1.mp h
  obtain ⟨f⟩ := (dividedHom RD Λ hPQ hP hQ hQ0 ht T U r rfl).1.mp hu
  exact nonempty_iso_of_inflated (e.symm.trans f)

include hPQ hP hQ hQ0 in
private theorem oneStep (V : ModuleCat.{max u v} (𝐑 (β + {i}))) [IsSimpleModule (𝐑 (β + {i})) V]
    (h : Nontrivial (power RD Λ i 1 D ⟶ P₀ V)) :
    Nonempty (CrystalF Q β (KLRMod.mem_singleton_eq i) (Inflated D) ≃ₗ[KLRAlgebra k Q (β + {i})]
      Inflated V) ∧ epsI Q β i (Inflated D) + 1 = epsI Q (β + {i}) i (Inflated V) := by
  obtain ⟨e⟩ := tailEquiv (i := i) RD Λ V D 1 (by simp)
  have hn := (nontrivial_iff_exists_ne (0 : TailHom D V)).mp
    (e.toEquiv.nontrivial_congr.mp ((adjNonzero RD Λ D V i 1).mp h))
  have b := branching hPQ hP hQ hQ0 (KLRMod.mem_singleton_eq i) V D (Multiset.card_singleton i)
  obtain ⟨u⟩ := b.2.1.mp hn
  have := fin hQ D
  refine ⟨⟨u⟩, ?_⟩
  rw [← epsI_congr u, epsI_crystalF (KLRMod.mem_singleton_eq i) hPQ hP (inflated_nil m hQ0 D),
    Multiset.card_singleton]

include hQ in
private theorem epsBound (T : ModuleCat.{max u v} (𝐑 γ)) [IsSimpleModule (𝐑 γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i) (h : Nontrivial (power RD Λ i r D ⟶ P₀ T)) :
    r ≤ epsI Q γ i (Inflated T) := by
  subst γ
  obtain ⟨e⟩ := tailEquiv (i := i) RD Λ T D r rfl
  have := e.toEquiv.nontrivial_congr.mp ((adjNonzero RD Λ D T i r).mp h)
  obtain ⟨f, hf⟩ := exists_ne (0 : TailHom D T)
  exact le_of_not_gt fun lt => hf (tailHom_eq_zero hQ
    (fun _ h => Multiset.eq_of_mem_replicate h) T D (by rw [Multiset.card_replicate]; exact lt) f)

include hPQ hP hQ hQ0 in
/-- Both predecessors of a simple quotient of `F_i^{(r+1)} D` are chosen inside cyclotomic
restrictions; uniqueness of the source identifies the second one with `D`. -/
private theorem splitStep (T : ModuleCat.{max u v} (𝐑 γ)) [IsSimpleModule (𝐑 γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate (r + 1) i)
    (h : Nontrivial (power RD Λ i (r + 1) D ⟶ P₀ T)) :
    ∃ U : ModuleCat.{max u v} (𝐑 (β + Multiset.replicate r i)),
      IsSimpleModule (𝐑 (β + Multiset.replicate r i)) U ∧
      Nontrivial (power RD Λ i r D ⟶ P₀ U) ∧ Nontrivial (power RD Λ i 1 U ⟶ P₀ T) := by
  have hl := epsBound RD Λ hQ D T (r + 1) eq h
  have hs := eq.trans (KLRMod.succ_eq i β r).symm
  clear eq
  subst γ
  obtain ⟨U, hu, hn⟩ := predecessor RD Λ hQ T 1
    (β := β + Multiset.replicate r i) (i := i) (by simp) (by omega)
  have hε := (oneStep RD Λ hPQ hP hQ hQ0 U T hn).2
  obtain ⟨W, hw, hw'⟩ := predecessor RD Λ hQ U r (i := i) rfl (by omega)
  obtain ⟨e⟩ := sameSource RD Λ hPQ hP hQ hQ0 D T (r + 1) (KLRMod.succ_eq i β r) h
    (joinSteps RD Λ W U T hw' hn)
  exact ⟨U, hu, (Linear.homCongr k ((totalDivE Q _ RD Λ i r).mapIso
    (singleIso RD Λ e)) (Iso.refl (P₀ U))).toEquiv.nontrivial_congr.mpr hw', hn⟩

private theorem zeroStep (U : ModuleCat.{max u v} (𝐑 β)) [IsSimpleModule (𝐑 β) U]
    (h : Nontrivial (power RD Λ i 0 D ⟶ P₀ U)) : Nonempty (D ≅ U) := by
  have := ((fromPlaced RD Λ D (P₀ U)).trans (Linear.homCongr k (Iso.refl D)
    (eqToIso (atBlock_single RD Λ U)))).toEquiv.nontrivial_congr.mp
      ((adjNonzero RD Λ D U i 0).mp h)
  obtain ⟨f, hf⟩ := exists_ne (0 : D ⟶ U)
  exact ⟨(LinearEquiv.ofBijective f.hom
    (LinearMap.bijective_of_ne_zero (fun e => hf (ModuleCat.hom_ext e)))).toModuleIso⟩

include hPQ hP hQ hQ0 in
private theorem uniqueTarget (T : ModuleCat.{max u v} (𝐑 γ)) (r : ℕ)
    (eq : γ = β + Multiset.replicate r i)
    [IsSimpleModule (𝐑 γ) T] (V : ModuleCat.{max u v} (𝐑 γ)) [IsSimpleModule (𝐑 γ) V]
    (ht : Nontrivial (power RD Λ i r D ⟶ P₀ T)) (hv : Nontrivial (power RD Λ i r D ⟶ P₀ V)) :
    Nonempty (T ≅ V) := by
  induction r generalizing γ with
  | zero =>
    simp at eq
    subst γ
    exact ⟨(zeroStep RD Λ D T ht).some.symm ≪≫ (zeroStep RD Λ D V hv).some⟩
  | succ r ih =>
    have hs := eq.trans (KLRMod.succ_eq i β r).symm
    clear eq
    subst γ
    obtain ⟨U, hu, h₁, h₂⟩ := splitStep RD Λ hPQ hP hQ hQ0 D T r (KLRMod.succ_eq i β r) ht
    obtain ⟨W, hw, h₃, h₄⟩ := splitStep RD Λ hPQ hP hQ hQ0 D V r (KLRMod.succ_eq i β r) hv
    obtain ⟨e⟩ := ih U rfl W h₁ h₃
    have h₅ : Nontrivial (power RD Λ i 1 U ⟶ P₀ V) :=
      (Linear.homCongr k ((totalDivE Q _ RD Λ i 1).mapIso
        (singleIso RD Λ e)) (Iso.refl (P₀ V))).toEquiv.nontrivial_congr.mpr h₄
    obtain ⟨a₁⟩ := (oneStep RD Λ hPQ hP hQ hQ0 U T h₂).1
    obtain ⟨a₂⟩ := (oneStep RD Λ hPQ hP hQ hQ0 U V h₅).1
    exact nonempty_iso_of_inflated (a₁.symm.trans a₂)

end Chains

/-! ### The heads -/

omit [IsSimpleModule (𝐑 β) D] in
private theorem powerSupport (i : I) (r : ℕ) :
    Supported (power RD Λ i r D) (β + Multiset.replicate r i) := by
  rw [add_comm]
  exact totalDivE_supported i r (single_supported RD Λ D)

omit [IsSimpleModule (𝐑 β) D] in
include hQ in
private theorem quotientOfPower (i : I) (r : ℕ) (h : ¬ IsZero (power RD Λ i r D)) :
    ∃ T : ModuleCat.{max u v} (𝐑 (β + Multiset.replicate r i)),
      IsSimpleModule (𝐑 (β + Multiset.replicate r i)) T ∧
        Nontrivial (power RD Λ i r D ⟶ P₀ T) := by
  have := artinian (m := m) hQ (β + Multiset.replicate r i)
  have hn : ¬ IsZero (atBlock (power RD Λ i r D) (β + Multiset.replicate r i)) :=
    fun hz => h (isZero_of_supported (powerSupport RD Λ D i r) hz)
  obtain ⟨T, ht, hf⟩ := exists_simple_quotient _ hn
  exact ⟨T, ht, (toPlaced RD Λ T _).toEquiv.nontrivial_congr.mpr hf⟩

omit [IsSimpleModule (𝐑 β) D] in
include hQ in
private theorem quotientAt (i : I) (r : ℕ) {γ : Multiset I} (eq : γ = β + Multiset.replicate r i)
    (h : ¬ IsZero (power RD Λ i r D)) :
    ∃ V : ModuleCat.{max u v} (𝐑 γ), IsSimpleModule (𝐑 γ) V ∧
      Nontrivial (power RD Λ i r D ⟶ P₀ V) := by
  subst γ
  exact quotientOfPower RD Λ hQ D i r h

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- `F_i^{(1)} ≅ F_i^Λ` (Chuang–Rouquier, Lemma 5.13 with `1! = 1`), so the head of
`F_i^{(1)} M` is `f̃_i M`. -/
private theorem headOne (i : I) (M : TC) :
    Nonempty (head ((totalDivE Q _ RD Λ i 1).obj M) ≅ crystalF RD Λ i M) := by
  obtain ⟨J, fj, dj, hc, ⟨e⟩⟩ :=
    (totalNilHecke Q _ RD Λ i).exists_iso_biproduct_divObj k 1 M
  obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hc
  let F := fun _ : J => (totalDivE Q _ RD Λ i 1).obj M
  let iso : F u ≅ ⨁ F :=
    { hom := biproduct.ι F u
      inv := biproduct.π F u
      hom_inv_id := by simp
      inv_hom_id := by
        apply biproduct.hom_ext
        intro b
        rw [hu b]
        simp }
  exact ⟨headIso (iso ≪≫ e)⟩

variable {γ : Multiset I}

include hPQ hP hQ hQ0 in
/-- A simple quotient of `F_i^{(r)} D` is the whole head. -/
private theorem headAt (T : ModuleCat.{max u v} (𝐑 γ)) [IsSimpleModule (𝐑 γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i) (h : Nontrivial (power RD Λ i r D ⟶ P₀ T)) :
    Nonempty (head (power RD Λ i r D) ≅ P₀ T) := by
  have dim : Module.finrank k (power RD Λ i r D ⟶ P₀ T) = 1 := by
    subst γ
    exact (dividedHom RD Λ hPQ hP hQ hQ0 (fun _ h => Multiset.eq_of_mem_replicate h)
      T D r rfl).2 h
  let e := toPlaced RD Λ T (power RD Λ i r D)
  have := e.toEquiv.nontrivial_congr.mp h
  obtain ⟨f, hf⟩ := exists_ne (0 : atBlock (power RD Λ i r D) γ ⟶ T)
  have ht : Nonempty (moduleHead (atBlock (power RD Λ i r D) γ) ≅ T) := by
    refine nonempty_moduleHead_iso f hf (fun U hu hn => uniqueTarget RD Λ hPQ hP hQ hQ0 D U r eq
      T ((toPlaced RD Λ U _).toEquiv.nontrivial_congr.mpr hn) h) ?_
    intro g
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (e.finrank_eq.symm.trans dim) hf g
    intro x hx
    change f.hom x = 0 at hx
    change (algebraMap k (𝐑 γ) c) • f.hom x = 0
    rw [hx, smul_zero]
  refine ⟨Pi.isoMk fun x => Pi.isoMk fun b => ?_⟩
  by_cases hb : b.val = γ
  · subst hb
    obtain ⟨b, rfl⟩ := b
    exact ht.some ≪≫ eqToIso (atBlock_single RD Λ T).symm
  · exact (moduleHead_isZero (powerSupport RD Λ D i r x b (by rwa [← eq]))).iso
      (single_supported RD Λ T x b hb)

include hPQ hP hQ hQ0 in
private theorem nextHead (i : I) (r : ℕ) :
    Nonempty (head (power RD Λ i (r + 1) D) ≅ crystalF RD Λ i (head (power RD Λ i r D))) := by
  by_cases h : IsZero (power RD Λ i (r + 1) D)
  · refine ⟨(head_isZero h).iso ?_⟩
    by_cases hz : IsZero (power RD Λ i r D)
    · exact head_isZero ((totalE Q _ RD Λ i).map_isZero (head_isZero hz))
    obtain ⟨T, ht, hn⟩ := quotientOfPower RD Λ hQ D i r hz
    obtain ⟨e⟩ := headAt RD Λ hPQ hP hQ hQ0 D T r rfl hn
    obtain ⟨u⟩ := headOne RD Λ i (P₀ T)
    have h₁ : IsZero (power RD Λ i 1 T) := by
      by_contra he
      obtain ⟨V, hv, hm⟩ := quotientOfPower RD Λ hQ T i 1 he
      have := joinSteps RD Λ D T V hn hm
      obtain ⟨f, hf⟩ := exists_ne (0 : power RD Λ i (r + 1) D ⟶ P₀ V)
      exact hf (h.eq_of_src _ _)
    exact (head_isZero h₁).of_iso (crystalFIso i e ≪≫ u.symm)
  · obtain ⟨V, hv, hm⟩ := quotientOfPower RD Λ hQ D i (r + 1) h
    obtain ⟨T, ht, hn, hk⟩ := splitStep RD Λ hPQ hP hQ hQ0 D V r rfl hm
    obtain ⟨e⟩ := headAt RD Λ hPQ hP hQ hQ0 D T r rfl hn
    obtain ⟨w⟩ := headAt RD Λ hPQ hP hQ hQ0 D V (r + 1) rfl hm
    obtain ⟨v⟩ := headAt RD Λ hPQ hP hQ hQ0 T V 1 (by
      rw [Multiset.replicate_one]; exact (KLRMod.succ_eq i β r).symm) hk
    obtain ⟨u⟩ := headOne RD Λ i (P₀ T)
    exact ⟨w ≪≫ v.symm ≪≫ u ≪≫ (crystalFIso i e).symm⟩

include hPQ hP hQ hQ0 in
/-- **Brundan–Davidson, arXiv:1603.08938v2, Theorem 4.31 (2), and (3) for `F`**, for the cyclotomic
action on all weight-graded modules of the undeformed cyclotomic quotients `R^Λ(β)`
(`a_j = X^{m_j}`): for a simple `R^Λ(β)`-module `D` and every `r`, the head of the divided power
`F_i^{(r)} D` is `f̃_i^r D`, where `f̃_i M = hd (F_i^Λ M)` (`crystalF`).

Brundan–Davidson state this for categorical actions over an algebraically closed field, with no
condition on `Q`. Here the field is arbitrary, and the hypotheses on `Q` are those of
the proof through Khovanov–Lauda I, §3.2 (arXiv:0803.4121v2): the factorization `hPQ`, `hP` of
Lemmas 3.13–3.14, unit leading coefficients `hQ` (finite-dimensionality of `R^Λ(β)`), and
`hQ0` (`Q_{ij}(0, v)` a unit multiple of a power of `v`, nilpotent dots). -/
theorem head_totalDivE_single (i : I) (r : ℕ) :
    Nonempty (head ((totalDivE Q (fun j : I => (Polynomial.X : Polynomial k) ^ m j) RD Λ i r).obj
      (P₀ D)) ≅ (crystalF RD Λ i)^[r] (P₀ D)) := by
  induction r with
  | zero =>
    apply headAt RD Λ hPQ hP hQ hQ0 D D 0 (i := i) (by simp)
    apply (adjNonzero RD Λ D D i 0).mpr
    have := IsSimpleModule.nontrivial (𝐑 β) D
    obtain ⟨d, hd⟩ := exists_ne (0 : D)
    apply ((fromPlaced RD Λ D (P₀ D)).trans (Linear.homCongr k (Iso.refl D)
      (eqToIso (atBlock_single RD Λ D)))).toEquiv.nontrivial_congr.mpr
    exact ⟨𝟙 D, 0, fun e => hd (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) d)⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(nextHead RD Λ hPQ hP hQ hQ0 D i r).some ≪≫ crystalFIso i ih.some⟩

include hPQ hP hQ hQ0 in
/-- **Brundan–Davidson, arXiv:1603.08938v2, Theorem 4.31 (2), and (3) for `F`**, simplicity: under
the hypotheses of `head_totalDivE_single`, a nonzero head of `F_i^{(r)} D` is a simple
`R^Λ(β + i^r)`-module placed in its block. -/
theorem head_totalDivE_single_simple (i : I) (r : ℕ)
    (h : ¬ IsZero (head ((totalDivE Q (fun j : I => (Polynomial.X : Polynomial k) ^ m j) RD Λ i
      r).obj (P₀ D)))) :
    ∃ V : ModuleCat.{max u v} (𝐑 (β + Multiset.replicate r i)),
      IsSimpleModule (𝐑 (β + Multiset.replicate r i)) V ∧
      Nonempty (head ((totalDivE Q (fun j : I => (Polynomial.X : Polynomial k) ^ m j) RD Λ i
        r).obj (P₀ D)) ≅ P₀ V) := by
  obtain ⟨T, ht, hn⟩ := quotientOfPower RD Λ hQ D i r (fun hz => h (head_isZero hz))
  exact ⟨T, ht, headAt RD Λ hPQ hP hQ hQ0 D T r rfl hn⟩

include hPQ hP hQ hQ0 in
/-- **Khovanov–Lauda I, arXiv:0803.4121v2, Lemma 3.15**, through Lauda–Vazirani,
arXiv:0909.1810v2, §2.6: for a simple module `D` of the undeformed cyclotomic quotient
`R^Λ(β)`, the cyclotomic `f̃_i D = hd (F_i^Λ D)` (`crystalF`), when nonzero, is a simple
`R^Λ(β + i)`-module `V` placed in its block, and the inflation of `V` is Khovanov–Lauda's
`f̃_i (inf^Λ D) = hd Ind(inf^Λ D ⊠ L(i))` (`KLRAlgebra.CrystalF`). The hypotheses on `Q` are
those of `head_totalDivE_single`. -/
theorem crystalF_single (i : I) (h : ¬ IsZero (crystalF RD Λ i (P₀ D))) :
    ∃ V : ModuleCat.{max u v} (𝐑 (β + {i})), IsSimpleModule (𝐑 (β + {i})) V ∧
      Nonempty (crystalF RD Λ i (P₀ D) ≅ P₀ V) ∧
      Nonempty (CrystalF Q β (KLRMod.mem_singleton_eq i) (Inflated D) ≃ₗ[KLRAlgebra k Q (β + {i})]
        Inflated V) := by
  obtain ⟨e⟩ := headOne RD Λ i (P₀ D)
  have hn : ¬ IsZero (power RD Λ i 1 D) := fun z => h ((head_isZero z).of_iso e.symm)
  obtain ⟨V, hv, hm⟩ := quotientAt RD Λ hQ D i 1 (γ := β + {i})
    (by rw [Multiset.replicate_one]) hn
  obtain ⟨u⟩ := headAt RD Λ hPQ hP hQ hQ0 D V 1 (by rw [Multiset.replicate_one]) hm
  exact ⟨V, hv, ⟨e.symm ≪≫ u⟩, (oneStep RD Λ hPQ hP hQ hQ0 D V hm).1⟩

end

end Categorification.KLR.CyclotomicAction
