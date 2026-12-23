/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Webster
-/
import Categorification.KLR.CyclotomicAction.GlobalDividedPowers
import Categorification.KLR.CyclotomicAction.GlobalLoc
import Mathlib.RingTheory.Jacobson.Radical

/-!
# Single blocks, heads, and the cyclotomic `f̃_i` on weight-graded modules

On the category `TotalCat` of all weight-graded cyclotomic modules (the product of the module
categories of the blocks `R^Λ(β)`), a module `D` over one block `R^Λ(β)` is the object
`single RD Λ D`: `D` in the block `β` of weight `blockWeight RD Λ β`, zero elsewhere. Heads are
taken blockwise (`head`), and the cyclotomic crystal operator is the head of cyclotomic induction,
`crystalF i M = hd (F_i^Λ M)` (the `f̃_i` of Brundan–Davidson, arXiv:1603.08938v2, Theorem 4.31 (2),
on simple modules). Here `F_i^Λ` is `totalE i`.

This file sets up the bookkeeping: hom spaces out of and into an object supported on one block
are hom spaces of that block (`evalHom`), and the vanishing of divided powers off their block
(`totalDivE_supported`), read off Chuang–Rouquier's decomposition
`(F_i^{(n)})^{⊕ n!} ≅ (F_i^Λ)ⁿ` (`exists_totalDivE_iso`).

## Main definitions

* `KLR.CyclotomicAction.single`: a block module as a weight-graded module.
* `KLR.CyclotomicAction.moduleHead`, `KLR.CyclotomicAction.head`: `M / rad M`, blockwise.
* `KLR.CyclotomicAction.crystalF`: `f̃_i M = hd (F_i^Λ M)`.
* `KLR.CyclotomicAction.Supported`, `KLR.CyclotomicAction.evalHom`.
-/

namespace Categorification.KLR.CyclotomicAction

open CategoryTheory CategoryTheory.Limits QuantumGroup
open scoped ZeroObject

universe u v w u₁ t

noncomputable section

/-! ### Heads of modules -/

section ModuleHead

variable {R : Type*} [Ring R]

/-- **The head** `M / rad M` of a module, the quotient by the intersection of its maximal
submodules. -/
def moduleHead (M : ModuleCat.{t} R) : ModuleCat.{t} R :=
  ModuleCat.of R (M ⧸ Module.jacobson R M)

/-- Isomorphic modules have isomorphic heads. -/
def moduleHeadIso {M N : ModuleCat.{t} R} (e : M ≅ N) : moduleHead M ≅ moduleHead N :=
  (Submodule.Quotient.equiv (Module.jacobson R M) (Module.jacobson R N) e.toLinearEquiv
    (Module.map_jacobson_of_ker_le (f := e.toLinearEquiv.toLinearMap)
      e.toLinearEquiv.surjective (by
        rw [LinearMap.ker_eq_bot.mpr e.toLinearEquiv.injective]; exact bot_le))).toModuleIso

theorem moduleHead_isZero {M : ModuleCat.{t} R} (h : IsZero M) : IsZero (moduleHead M) := by
  have := ModuleCat.isZero_iff_subsingleton.mp h
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (M ⧸ Module.jacobson R M)
  infer_instance

end ModuleHead

section Total

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X)

/-! ### A block module as a weight-graded module -/

/-- **A module `D` over the block `R^Λ(β)` as a weight-graded module**: `D` in the block `β`
(of weight `blockWeight RD Λ β`), zero in every other block. -/
def single {β : Multiset I} (D : ModuleCat.{max (max u v) w} (CycKLR k Q a β)) :
    TotalCat.{u, v, w} Q a RD Λ :=
  fun _ δ => if h : β = δ.val then h ▸ D else 0

/-- The block `β` in the weight space of its weight. -/
abbrev blockAt (β : Multiset I) : WeightBlocks RD Λ (blockWeight RD Λ β) := ⟨β, rfl⟩

variable {RD Λ} in
/-- The component of a weight-graded module at the block `β`. -/
abbrev atBlock (M : TotalCat.{u, v, w} Q a RD Λ) (β : Multiset I) :
    ModuleCat.{max (max u v) w} (CycKLR k Q a β) :=
  M (blockWeight RD Λ β) (blockAt RD Λ β)

theorem single_self {x : X} (δ : WeightBlocks RD Λ x)
    (D : ModuleCat.{max (max u v) w} (CycKLR k Q a δ.val)) :
    single.{u, v, w} RD Λ D x δ = D := by
  change (if e : δ.val = δ.val then e ▸ D else (0 : ModuleCat (CycKLR k Q a δ.val))) = D
  rw [dite_eq_left rfl]

theorem atBlock_single {β : Multiset I} (D : ModuleCat.{max (max u v) w} (CycKLR k Q a β)) :
    atBlock (single.{u, v, w} RD Λ D) β = D :=
  single_self RD Λ (blockAt RD Λ β) D

variable {RD Λ} in
/-- `M` vanishes on every block other than `β`. -/
def Supported (M : TotalCat.{u, v, w} Q a RD Λ) (β : Multiset I) : Prop :=
  ∀ x (δ : WeightBlocks RD Λ x), δ.val ≠ β → IsZero (M x δ)

theorem single_supported {β : Multiset I} (D : ModuleCat.{max (max u v) w} (CycKLR k Q a β)) :
    Supported (single.{u, v, w} RD Λ D) β := by
  intro x δ h
  change IsZero (if e : β = δ.val then e ▸ D else (0 : ModuleCat (CycKLR k Q a δ.val)))
  rw [dite_eq_right (Ne.symm h)]
  exact isZero_zero _

/-- Isomorphic block modules give isomorphic weight-graded modules. -/
def singleIso {β : Multiset I} {D U : ModuleCat.{max (max u v) w} (CycKLR k Q a β)}
    (e : D ≅ U) : single.{u, v, w} RD Λ D ≅ single RD Λ U := by
  refine Pi.isoMk fun x => Pi.isoMk fun δ => ?_
  change (if h : β = δ.val then h ▸ D else (0 : ModuleCat (CycKLR k Q a δ.val))) ≅
    (if h : β = δ.val then h ▸ U else (0 : ModuleCat (CycKLR k Q a δ.val)))
  split
  · subst β
    exact e
  · exact Iso.refl _

variable {RD Λ}

theorem Supported.of_iso {M N : TotalCat.{u, v, w} Q a RD Λ} {β : Multiset I} (e : M ≅ N)
    (h : Supported M β) : Supported N β :=
  fun x δ hδ => (h x δ hδ).of_iso (Pi.isoApp (Pi.isoApp e x) δ).symm

theorem isZero_of_supported {M : TotalCat.{u, v, w} Q a RD Λ} {β : Multiset I}
    (h : Supported M β) (hz : IsZero (atBlock M β)) : IsZero M := by
  apply (IsZero.iff_id_eq_zero _).mpr
  funext x δ
  by_cases e : δ.val = β
  · subst β
    obtain ⟨δ, rfl⟩ := δ
    exact (IsZero.iff_id_eq_zero _).mp hz
  · exact (IsZero.iff_id_eq_zero _).mp (h x δ e)

/-- **Hom spaces at one block**: if `M` or `N` is supported on the block `β`, a morphism
`M ⟶ N` is its component at `β`. -/
def evalHom {M N : TotalCat.{u, v, w} Q a RD Λ} {β : Multiset I}
    (h : Supported M β ∨ Supported N β) : (M ⟶ N) ≃ₗ[k] (atBlock M β ⟶ atBlock N β) := by
  classical
  let L : (M ⟶ N) →ₗ[k] (atBlock M β ⟶ atBlock N β) :=
    { toFun := fun f => f _ (blockAt RD Λ β)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro f g e
    funext x δ
    by_cases t : δ.val = β
    · subst β
      obtain ⟨δ, rfl⟩ := δ
      exact e
    · rcases h with h | h
      · exact (h x δ t).eq_of_src _ _
      · exact (h x δ t).eq_of_tgt _ _
  · intro f
    let g : M ⟶ N := fun x δ => if e : δ.val = β then
        (by subst β; obtain ⟨δ, rfl⟩ := δ; exact f)
      else 0
    refine ⟨g, ?_⟩
    change g _ (blockAt RD Λ β) = f
    simp [g, blockAt]

/-! ### Heads and the cyclotomic `f̃_i` -/

/-- **The head of a weight-graded module**, taken in each block. -/
def head (M : TotalCat.{u, v, w} Q a RD Λ) : TotalCat.{u, v, w} Q a RD Λ :=
  fun x δ => moduleHead (M x δ)

/-- Isomorphic weight-graded modules have isomorphic heads. -/
def headIso {M N : TotalCat.{u, v, w} Q a RD Λ} (e : M ≅ N) : head M ≅ head N :=
  Pi.isoMk fun x => Pi.isoMk fun δ => moduleHeadIso (Pi.isoApp (Pi.isoApp e x) δ)

theorem head_isZero {M : TotalCat.{u, v, w} Q a RD Λ} (h : IsZero M) : IsZero (head M) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  funext x δ
  exact (IsZero.iff_id_eq_zero _).mp (moduleHead_isZero ((IsZero.iff_id_eq_zero _).mpr
    (congrFun (congrFun ((IsZero.iff_id_eq_zero _).mp h) x) δ)))

theorem head_supported {M : TotalCat.{u, v, w} Q a RD Λ} {β : Multiset I}
    (h : Supported M β) : Supported (head M) β :=
  fun x δ hδ => moduleHead_isZero (h x δ hδ)

variable (RD Λ) in
/-- **The cyclotomic crystal operator** `f̃_i M = hd (F_i^Λ M)`, the head of cyclotomic induction
`F_i^Λ = totalE i`; on simple modules it is the `f̃_i` of Brundan–Davidson, arXiv:1603.08938v2,
Theorem 4.31 (2). -/
def crystalF (i : I) (M : TotalCat.{u, v, w} Q a RD Λ) : TotalCat.{u, v, w} Q a RD Λ :=
  head ((totalE Q a RD Λ i).obj M)

/-- `f̃_i` respects isomorphism. -/
def crystalFIso (i : I) {M N : TotalCat.{u, v, w} Q a RD Λ} (e : M ≅ N) :
    crystalF RD Λ i M ≅ crystalF RD Λ i N :=
  headIso ((totalE Q a RD Λ i).mapIso e)

/-! ### Supports of induction and its powers -/

/-- Cyclotomic induction `F_i^Λ` moves the support from the block `β` to `{i} + β`. -/
theorem totalE_supported (i : I) {M : TotalCat.{u, v, w} Q a RD Λ} {β : Multiset I}
    (hM : Supported M β) : Supported ((totalE Q a RD Λ i).obj M) ({i} + β) := by
  intro y δ hδ
  let p : {x : X // x + RD.iX i = y} := ⟨y - RD.iX i, sub_add_cancel y _⟩
  let e := TwoRep.blockιIso (fun x => x + RD.iX i) (fun _ _ h => (globalE Q a RD Λ i h).obj) M p
    (fun q => Subsingleton.elim q p)
  refine IsZero.of_iso ?_ (Pi.isoApp e δ).symm
  change IsZero ((TwoRep.blockSum (blockSucc RD Λ i p.2) (indBlock Q a RD Λ i p.2)).obj
    (M p.1) δ)
  rw [TwoRep.blockSum_obj, IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext' _ _ fun q => ?_
  apply IsZero.eq_of_src
  apply Functor.map_isZero
  apply hM
  intro hq
  apply hδ
  rw [← q.property, blockSucc_val, hq]

/-- `(F_i^Λ)ⁿ` moves the support from the block `β` to `i^n + β`. -/
theorem epow_totalE_supported (i : I) (n : ℕ) {M : TotalCat.{u, v, w} Q a RD Λ}
    {β : Multiset I} (hM : Supported M β) :
    Supported ((Sl2.Epow (totalE Q a RD Λ i) n).obj M) (Multiset.replicate n i + β) := by
  induction n with
  | zero => simpa using hM
  | succ n ih =>
    have h := totalE_supported i ih
    rwa [← add_assoc, Multiset.singleton_add, ← Multiset.replicate_succ] at h

end Total

section Field

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {RD : QuantumGroup.UDot.WeightDatum C X Y} {Λ : X}

attribute [local instance] Sl2.hasFiniteBiproducts_functor in
/-- The divided power `F_i^{(n)}` moves the support from the block `β` to `i^n + β`: it is a
summand of `(F_i^Λ)ⁿ` (Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13,
`exists_totalDivE_iso`). -/
theorem totalDivE_supported (i : I) (n : ℕ) {M : TotalCat.{u, v, w} Q a RD Λ}
    {β : Multiset I} (hM : Supported M β) :
    Supported ((totalDivE Q a RD Λ i n).obj M) (Multiset.replicate n i + β) := by
  obtain ⟨J, _, _, hc, ⟨e⟩⟩ := exists_totalDivE_iso Q a RD Λ i n
  have : Nonempty J := Fintype.card_pos_iff.mp (hc ▸ n.factorial_pos)
  let j := Classical.arbitrary J
  let f := biproduct.ι (fun _ : J => totalDivE Q a RD Λ i n) j ≫ e.hom
  let g := e.inv ≫ biproduct.π (fun _ : J => totalDivE Q a RD Λ i n) j
  have hfg : f ≫ g = 𝟙 _ := by simp [f, g]
  intro x δ hδ
  have hz := epow_totalE_supported i n hM x δ hδ
  have h1 : 𝟙 (((totalDivE Q a RD Λ i n).obj M) x δ) = f.app M x δ ≫ g.app M x δ :=
    (congrArg (fun φ : totalDivE Q a RD Λ i n ⟶ totalDivE Q a RD Λ i n => φ.app M x δ) hfg).symm
  rw [IsZero.iff_id_eq_zero, h1, hz.eq_of_tgt (f.app M x δ) 0, zero_comp]

end Field

end

end Categorification.KLR.CyclotomicAction
