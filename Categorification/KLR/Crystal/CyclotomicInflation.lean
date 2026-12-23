/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Webster
-/
import Categorification.KLR.CyclotomicAction.TotalHead
import Categorification.KLR.Crystal.Cor312
import Categorification.KLR.Crystal.Socle
import Categorification.KLR.ConcatLastStrand
import Categorification.KLR.CyclotomicNilpotent
import Categorification.KLR.CyclotomicFinite

/-!
# Inflation, and iterated cyclotomic restriction as KL I's `Δ_{i^n}`

An `R^Λ(β)`-module `D` is an `R(β)`-module through the quotient map `R(β) → R^Λ(β)`
(`Inflated D`, Lauda–Vazirani's `inf^Λ D`, arXiv:0909.1810v2, §2.6). For the undeformed
quotient (`a_j = X^{m_j}`) and `Q_{ij}(0, v)` a unit multiple of a power of `v`, the dots act
nilpotently on `Inflated D` (Brundan–Kleshchev, arXiv:0808.2032v3, Lemma 2.1,
`CycKLR.exists_pow_x_eq_zero`), which puts `Inflated D` in the setting of the crystal operators
of Khovanov–Lauda I (arXiv:0803.4121v2, §3.2).

On weight-graded modules, the `n`-th power of cyclotomic restriction `E_i^Λ = totalF i`, applied
to `D` placed in its block, is at the block `μ` (with `μ + i^n` the block of `D`) the
restriction `Δ_{i^n} D = ResLeft Q μ (i^n) D` of KL I §3.2, as `R(μ)`-modules
(`restrictPow_equiv`; Lauda–Vazirani, §2.6: `e_i^Λ` inflates to `e_i`). The same comparison,
for restriction along iterated last-strand inclusions, is `KLR.resLeftEquivResPow`.

## Main definitions

* `KLR.CyclotomicAction.Inflated`: `inf^Λ D`.
* `KLR.CyclotomicAction.restrictPow`: `(E_i^Λ)ⁿ` applied to `D` in its block.

## Main results

* `KLR.CyclotomicAction.inflated_finite`, `inflated_nil`.
* `KLR.CyclotomicAction.restrictPow_equiv`: Lauda–Vazirani, §2.6.
-/

namespace Categorification.KLR.CyclotomicAction

open CategoryTheory CategoryTheory.Limits KLRAlgebra InductionAlong QuantumGroup
open scoped TensorProduct ZeroObject
open AbsentColour.MixedCrossing (castKLR_castKLR)

universe u v u₁ t

noncomputable section

section Inflation

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k} {β : Multiset I}

/-- **Inflation** `inf^Λ D` (Lauda–Vazirani, arXiv:0909.1810v2, §2.6): an `R^Λ(β)`-module as an
`R(β)`-module through the quotient map `R(β) → R^Λ(β)`. -/
def Inflated (D : ModuleCat.{t} (CycKLR k Q a β)) : Type t := D

variable (D : ModuleCat.{t} (CycKLR k Q a β))

instance : AddCommGroup (Inflated D) := inferInstanceAs (AddCommGroup D)

instance : Module k (Inflated D) := Module.restrictScalars k (CycKLR k Q a β) D

instance : Module (KLRAlgebra k Q β) (Inflated D) :=
  Module.compHom D (CycKLR.mk k Q a β).toRingHom

theorem inflated_smul (r : KLRAlgebra k Q β) (d : Inflated D) :
    r • d = (show D from CycKLR.mk k Q a β r • (show D from d)) := rfl

instance : IsScalarTower k (KLRAlgebra k Q β) (Inflated D) where
  smul_assoc c r d := by
    let := Module.restrictScalars k (CycKLR k Q a β) D
    let := IsScalarTower.restrictScalars k (CycKLR k Q a β) D
    change CycKLR.mk k Q a β (c • r) • (show D from d) =
      c • (CycKLR.mk k Q a β r • (show D from d))
    rw [map_smul, smul_assoc]

instance [Nontrivial D] : Nontrivial (Inflated D) := inferInstanceAs (Nontrivial D)

instance [IsSimpleModule (CycKLR k Q a β) D] : IsSimpleModule (KLRAlgebra k Q β) (Inflated D) := by
  have := IsSimpleModule.nontrivial (CycKLR k Q a β) D
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
  intro m hm y
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective (CycKLR k Q a β)
    (show (show D from m) ≠ 0 from hm) (show D from y)
  obtain ⟨r, rfl⟩ := CycKLR.mk_surjective b
  exact ⟨r, hb⟩

/-- `R(β)`-linear maps between inflations are `R^Λ(β)`-linear maps. -/
def inflateHom (M N : ModuleCat.{t} (CycKLR k Q a β)) :
    (M ⟶ N) ≃ₗ[k] (Inflated M →ₗ[KLRAlgebra k Q β] Inflated N) where
  toFun f := { toFun := f.hom
               map_add' := map_add f.hom
               map_smul' := fun r => map_smul f.hom (CycKLR.mk k Q a β r) }
  invFun f := ModuleCat.ofHom {
    toFun := f
    map_add' := map_add f
    map_smul' := fun b m => by
      obtain ⟨r, rfl⟩ := CycKLR.mk_surjective b
      exact map_smul f r (show Inflated M from m) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inflation reflects isomorphism. -/
theorem nonempty_iso_of_inflated {M N : ModuleCat.{t} (CycKLR k Q a β)}
    (e : Inflated M ≃ₗ[KLRAlgebra k Q β] Inflated N) : Nonempty (M ≅ N) :=
  ⟨(LinearEquiv.ofBijective ((inflateHom M N).symm e.toLinearMap).hom e.bijective).toModuleIso⟩

/-- A simple module of a cyclotomic quotient with unit leading coefficients is
finite-dimensional, as `R^Λ(β)` is (`CycKLR.module_finite`). -/
theorem inflated_finite (hQ : ∀ i j : I, i ≠ j → IsUnit (polyInY (Q i j)).leadingCoeff)
    (ha : ∀ i, (a i).Monic) [IsSimpleModule (CycKLR k Q a β) D] :
    Module.Finite k (Inflated D) := by
  have := IsSimpleModule.nontrivial (CycKLR k Q a β) D
  let := Module.restrictScalars k (CycKLR k Q a β) D
  let := IsScalarTower.restrictScalars k (CycKLR k Q a β) D
  have : Module.Finite k (CycKLR k Q a β) := CycKLR.module_finite hQ ha
  obtain ⟨v, hv⟩ := exists_ne (0 : D)
  change Module.Finite k D
  exact Module.Finite.of_surjective ((LinearMap.toSpanSingleton (CycKLR k Q a β) D v).restrictScalars k)
    (IsSimpleModule.toSpanSingleton_surjective (CycKLR k Q a β) hv)

end Inflation

/-- **The dots act nilpotently on an inflated module** of the undeformed cyclotomic quotient
(Brundan–Kleshchev, arXiv:0808.2032v3, Lemma 2.1, `CycKLR.exists_pow_x_eq_zero`). -/
theorem inflated_nil {I : Type u} [DecidableEq I] {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} (m : I → ℕ)
    (hQ0 : ∀ i j : I, i ≠ j → ∃ (c : k) (d : ℕ), IsUnit c ∧
      MvPolynomial.aeval (![0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) k) (Q i j) =
        MvPolynomial.C c * MvPolynomial.X 1 ^ d)
    {β : Multiset I} (D : ModuleCat.{t} (CycKLR k Q (fun j => Polynomial.X ^ m j) β))
    (b : Fin β.card) : SmulNilpotent (x b : KLRAlgebra k Q β) (Inflated D) := by
  obtain ⟨N, hN⟩ := CycKLR.exists_pow_x_eq_zero (ν := β) hQ0 m
  exact ⟨N, fun d => by rw [inflated_smul, map_pow, hN, zero_smul]; rfl⟩

section Restriction

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X)

/-- **Iterated cyclotomic restriction** `(E_i^Λ)ⁿ` of the module `D` placed in its block. -/
def restrictPow (i : I) {β : Multiset I} (D : ModuleCat.{max u v} (CycKLR k Q a β)) (n : ℕ) :
    TotalCat.{u, v, 0} Q a RD Λ :=
  (totalF Q a RD Λ i).obj^[n] (single.{u, v, 0} RD Λ D)

theorem restrictPow_succ (i : I) {β : Multiset I} (D : ModuleCat.{max u v} (CycKLR k Q a β))
    (n : ℕ) : restrictPow RD Λ i D (n + 1) = (totalF Q a RD Λ i).obj (restrictPow RD Λ i D n) :=
  Function.iterate_succ_apply' _ _ _

variable {RD Λ} {β μ : Multiset I} (D : ModuleCat.{max u v} (CycKLR k Q a β)) (i : I)

private def incl {ν : Multiset I} (h : μ + ν = β) (r : KLRAlgebra k Q μ) : KLRAlgebra k Q β :=
  castKLR Q h (concat Q μ ν (r ⊗ₜ 1))

private lemma incl_step {n : ℕ} (h : μ + Multiset.replicate (n + 1) i = β)
    (g : ({i} + μ) + Multiset.replicate n i = β) (r : KLRAlgebra k Q μ) :
    incl g (lastIncl Q i rfl r) = incl h r := by
  have hs : ∀ j ∈ ({i} : Multiset I), j = i := fun _ hj => Multiset.mem_singleton.mp hj
  have ht : ∀ j ∈ Multiset.replicate n i, j = i := fun _ hj => Multiset.eq_of_mem_replicate hj
  unfold incl
  rw [lastIncl_apply, castKLR_rfl, cL, KLRAlgebra.concat_castKLR_tmul,
    ← castKLR_concat_tmul_one hs ht, castKLR_castKLR, castKLR_castKLR]
  rfl

/-- `N` sits inside `D` as the image of the idempotent `1_{μ, ν}` of `R(β) = R(μ + ν)`,
compatibly with the actions of `R(μ)`. -/
private def Realizes {ν : Multiset I} (h : μ + ν = β)
    (N : ModuleCat.{max u v} (CycKLR k Q a μ)) : Prop :=
  ∃ f : N →+ D, Function.Injective f ∧
    (∀ r : KLRAlgebra k Q μ, ∀ z : N, f (CycKLR.mk k Q a μ r • z) =
      CycKLR.mk k Q a β (incl h r) • f z) ∧
    ∀ d : D, ∃ z, f z = CycKLR.mk k Q a β (incl (Q := Q) h 1) • d

private lemma realizes_step {n : ℕ} (h : μ + Multiset.replicate (n + 1) i = β)
    (g : ({i} + μ) + Multiset.replicate n i = β)
    (N : ModuleCat.{max u v} (CycKLR k Q a ({i} + μ))) (H : Realizes D g N) :
    Realizes D h ((res.{u, v, 0} Q a i rfl).obj N) := by
  obtain ⟨f, hf, ha, hs⟩ := H
  let φ := lastEmb Q a i (β := μ) rfl
  let p : Res φ N →+ N := ⟨⟨Res.val, rfl⟩, fun _ _ => rfl⟩
  have act (r : KLRAlgebra k Q μ) (z : N) :
      f (φ (CycKLR.mk k Q a μ r) • z) = CycKLR.mk k Q a β (incl h r) • f z := by
    unfold φ
    rw [lastEmb_mk, ha, incl_step i h]
  refine ⟨f.comp p, hf.comp (fun _ _ he => Res.ext he), fun r z => act r (p z), ?_⟩
  intro d
  obtain ⟨z, hz⟩ := hs d
  refine ⟨Res.mk (φ 1 • z) (by rw [← mul_smul, unit_mul_unit]), ?_⟩
  change f (φ 1 • z) = _
  rw [← map_one (CycKLR.mk k Q a μ), act, hz, ← mul_smul, ← map_mul]
  congr 2
  rw [← incl_step i h g, incl, incl, ← map_mul, ← concat_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]

/-- The block `μ` of `restrictPow i D n` realizes `Δ_{i^n} D` when `μ + i^n = β`, and is zero
otherwise. -/
private def Good (n : ℕ) (μ : Multiset I) (N : ModuleCat.{max u v} (CycKLR k Q a μ)) : Prop :=
  (∀ h : μ + Multiset.replicate n i = β, Realizes D h N) ∧
  (μ + Multiset.replicate n i ≠ β → IsZero N)

private lemma good (n : ℕ) (x : X) (b : WeightBlocks RD Λ x) :
    Good D i n b.val (restrictPow RD Λ i D n x b) := by
  induction n generalizing x with
  | zero =>
    change Good D i 0 b.val (if e : β = b.val then e ▸ D else 0)
    by_cases e : β = b.val
    · subst β
      rw [dite_eq_left rfl]
      refine ⟨fun h => ?_, fun hn => (hn (add_zero _)).elim⟩
      refine ⟨AddMonoidHom.id D, Function.injective_id, ?_, ?_⟩
      · intro r z
        exact congrArg (fun t => CycKLR.mk k Q a b.val t • (show D from z))
          (concat_one_right r).symm
      · intro d
        exact ⟨_, rfl⟩
    · rw [dite_eq_right e]
      exact ⟨fun h => (e (by simpa using h.symm)).elim, fun _ => isZero_zero _⟩
  | succ n ih =>
    rw [restrictPow_succ]
    have H := ih (x + RD.iX i) (blockSucc RD Λ i rfl b)
    have eq : ({i} + b.val) + Multiset.replicate n i = b.val + Multiset.replicate (n + 1) i := by
      rw [add_comm ({i} : Multiset I), add_assoc, Multiset.singleton_add, Multiset.replicate_succ]
    exact ⟨fun h => realizes_step D i h (eq.trans h) _ (H.1 _),
      fun hn => (res.{u, v, 0} Q a i rfl).map_isZero (H.2 fun h => hn (eq.symm.trans h))⟩

private lemma equiv_of_realizes {ν : Multiset I}
    (M : ModuleCat.{max u v} (CycKLR k Q a (μ + ν))) (N : ModuleCat.{max u v} (CycKLR k Q a μ))
    (H : Realizes M (ν := ν) rfl N) :
    Nonempty (Inflated N ≃ₗ[KLRAlgebra k Q μ] ResLeft Q μ ν (Inflated M)) := by
  obtain ⟨f, hf, ha, hs⟩ := H
  have e : incl (Q := Q) (μ := μ) (ν := ν) rfl 1 = oneConcat Q μ ν := by
    rw [incl, castKLR_rfl, concat_one_tmul_one]
  have fixed (z : N) : CycKLR.mk k Q a _ (oneConcat Q μ ν) • f z = f z := by
    rw [← e, ← ha, map_one, one_smul]
  let F : Inflated N →ₗ[KLRAlgebra k Q μ] ResLeft Q μ ν (Inflated M) :=
    { toFun := fun z => ResLeft.ofRes ⟨f z, fixed z⟩
      map_add' := fun z w => Subtype.ext (map_add f z w)
      map_smul' := fun r z => Subtype.ext (ha r z) }
  refine ⟨LinearEquiv.ofBijective F ⟨fun _ _ h => hf (congrArg
    (fun z => (ResLeft.toRes z).val) h), ?_⟩⟩
  intro z
  obtain ⟨w, hw⟩ := hs (ResLeft.toRes z).val
  rw [e] at hw
  exact ⟨w, Subtype.ext (hw.trans (ResLeft.toRes z).property)⟩

variable (RD Λ) in
/-- **Lauda–Vazirani, arXiv:0909.1810v2, §2.6**: for an `R^Λ(μ + i^n)`-module `D`, the block `μ`
of `(E_i^Λ)ⁿ D` inflates to KL I's `Δ_{i^n} D = ResLeft Q μ (i^n) D` (arXiv:0803.4121v2, §3.2),
as `R(μ)`-modules. -/
theorem restrictPow_equiv (n : ℕ)
    (D : ModuleCat.{max u v} (CycKLR k Q a (μ + Multiset.replicate n i))) :
    Nonempty (Inflated (atBlock (restrictPow RD Λ i D n) μ) ≃ₗ[KLRAlgebra k Q μ]
      ResLeft Q μ (Multiset.replicate n i) (Inflated D)) :=
  equiv_of_realizes D _ ((good D i n _ (blockAt RD Λ μ)).1 rfl)

variable (RD Λ) in
/-- The block `μ` of `(E_i^Λ)ⁿ D` vanishes unless `μ + i^n` is the block of `D`. -/
theorem restrictPow_isZero (n : ℕ) {x : X} (b : WeightBlocks RD Λ x)
    (h : b.val + Multiset.replicate n i ≠ β) : IsZero (restrictPow RD Λ i D n x b) :=
  (good D i n x b).2 h

end Restriction

end

end Categorification.KLR.CyclotomicAction
