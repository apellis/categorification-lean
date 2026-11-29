/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.BalancedTensor
import Categorification.Algebra.RightOrthogonalExtension

/-!
# Induction from a corner is coinduction, for modules over non-unital corner embeddings

Let `A` and `D` be `k`-algebras and `ι, δ : D → A` non-unital algebra maps, with idempotents
`e_L = ι(1)` and `e_R = δ(1)`. Then `A e_L` is an `(A, D)`-bimodule (`d` acting by `ι(d)` on the
right) and `e_R A` a left `D`-module through `δ`.

* **Coinduction along a non-unital map** (`CornerCoindAlong e δ W`): for an idempotent `e` and a
  map `δ : D → C` into the corner `e C e`, the additive `f : C → W` with `f(e c) = f(c)` and
  `f(δ(d) c) = d f(c)`, i.e. `Hom_D(e C, W)`, a left `C`-module by `(c f)(x) = f(x c)`. It is
  right orthogonal to every `C`-module `L` with `e L = 0` (`CornerCoindAlong.isRightOrthogonal`).
  This is `CornerCoind` of `Categorification.Algebra.CornerCoinduced` with `δ` allowed to be
  non-unital: there `δ` is a unital ring map, and the hypothesis `e δ(d) = δ(d)` forces `e = 1`.
* **(IC′) on modules** (`inducedCornerEquiv`): suppose a `k`-linear trace `τ : A → D` with
  `τ(x ι(d)) = τ(x) d` and `τ(δ(d) x) = d τ(x)` identifies `A e_L` with `Hom_D(e_R A, D)`: every
  `D`-linear `G : A → D` is `y ↦ τ(y z)` for exactly one `z ∈ A e_L`. Suppose also that `e_R A` is
  finitely generated projective over `D`, given by a dual basis `(γ_j, κ_j)` with
  `e_R y = ∑_j δ(κ_j(y)) γ_j`. Then for every left `D`-module `V`,

    `A e_L ⊗_D V ≅ Hom_D(e_R A, V)`, `z ⊗ v ↦ (y ↦ τ(y z) v)`,

  as left `A`-modules. Hence `A e_L ⊗_D V` is right orthogonal to every `A`-module killed by `e_R`
  (`isRightOrthogonal_inducedCorner`).

This is the module form of (IC′) in B. Webster, *Knot invariants and higher representation
theory*, arXiv:1309.3796v3, proof of Lemma 7.19 (the trace half): layers induced from the corner
`T̃ e_L` are coinduced from `e_R T̃`, so `RHom(L, −)` kills them in degrees `0` and `1` when `L` has
no loading ending in the black block.

## Main definitions

* `CornerCoindAlong`, `CornerLeftIdeal` (`A e_L` with its bimodule structure),
  `inducedCornerEquiv`.

## Main results

* `CornerCoindAlong.isRightOrthogonal`, `isRightOrthogonal_inducedCorner`.
-/

universe u

noncomputable section

namespace Categorification

open MulOpposite

/-! ### Coinduction along a non-unital map into a corner -/

section CoindAlong

variable {C : Type u} [Ring C] (e : C) {D : Type u} [Ring D] (δ : D → C) (W : Type u)
  [AddCommGroup W] [Module D W]

/-- **The coinduced module `Hom_D(e C, W)`** along a map `δ : D → e C e`: the additive maps
`f : C → W` with `f(e c) = f(c)` and `f(δ(d) c) = d f(c)`. -/
def CornerCoindAlong : AddSubgroup (C →+ W) where
  carrier := {f | (∀ c, f (e * c) = f c) ∧ ∀ d c, f (δ d * c) = d • f c}
  add_mem' {f g} hf hg :=
    ⟨fun c => by simp only [AddMonoidHom.add_apply, hf.1, hg.1],
      fun d c => by simp only [AddMonoidHom.add_apply, hf.2, hg.2, smul_add]⟩
  zero_mem' := ⟨fun _ => rfl, fun d _ => (smul_zero d).symm⟩
  neg_mem' {f} hf :=
    ⟨fun c => by simp only [AddMonoidHom.neg_apply, hf.1],
      fun d c => by simp only [AddMonoidHom.neg_apply, hf.2, smul_neg]⟩

variable {e δ W}

namespace CornerCoindAlong

theorem map_e (f : CornerCoindAlong e δ W) (c : C) : f.1 (e * c) = f.1 c := f.2.1 c

theorem map_δ (f : CornerCoindAlong e δ W) (d : D) (c : C) : f.1 (δ d * c) = d • f.1 c :=
  f.2.2 d c

@[ext]
theorem ext {f g : CornerCoindAlong e δ W} (h : ∀ c, f.1 c = g.1 c) : f = g :=
  Subtype.ext (AddMonoidHom.ext h)

/-- `(c f)(x) = f(x c)`. -/
instance : SMul C (CornerCoindAlong e δ W) where
  smul c f := ⟨f.1.comp (AddMonoidHom.mulRight c),
    fun x => by simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, mul_assoc,
      map_e f],
    fun d x => by simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, mul_assoc,
      map_δ f]⟩

theorem smul_apply (c : C) (f : CornerCoindAlong e δ W) (x : C) : (c • f).1 x = f.1 (x * c) :=
  rfl

instance : Module C (CornerCoindAlong e δ W) where
  one_smul f := ext fun x => by rw [smul_apply, mul_one]
  mul_smul c c' f := ext fun x => by rw [smul_apply, smul_apply, smul_apply, mul_assoc]
  smul_zero c := ext fun x => rfl
  smul_add c f g := ext fun x => rfl
  add_smul c c' f := ext fun x => by
    change f.1 (x * (c + c')) = f.1 (x * c) + f.1 (x * c')
    rw [mul_add, map_add]
  zero_smul f := ext fun x => by
    change f.1 (x * 0) = 0
    rw [mul_zero, map_zero]

variable (he : IsIdempotentElem e) (hδl : ∀ d, e * δ d = δ d) (hδr : ∀ d, δ d * e = δ d)
  {L : Type u} [AddCommGroup L] [Module C L] (hL : ∀ l : L, e • l = 0)

include hL in
/-- **No maps from a module killed by `e` to a coinduced module.** -/
theorem hom_eq_zero (g : L →ₗ[C] CornerCoindAlong e δ W) : g = 0 := by
  ext l c
  have h1 : (g l).1 c = (g (c • l)).1 1 := by
    rw [map_smul g c l, smul_apply, one_mul]
  have h2 : (g (c • l)).1 1 = (g (e • c • l)).1 1 := by
    rw [map_smul g e (c • l), smul_apply, one_mul, ← map_e (g (c • l)) 1, mul_one]
  rw [h1, h2, hL, map_zero]
  rfl

section Lift

variable {E : Type u} [AddCommGroup E] [Module C E] (F : Submodule C E)
  (eF : F ≃ₗ[C] CornerCoindAlong e δ W) (g : L →ₗ[C] E ⧸ F)

/-- The preimage of the image of `g`. -/
def liftDomain : Submodule C E := (LinearMap.range g).comap F.mkQ

include hL in
theorem mem_of_mem_liftDomain {x : E} (hx : x ∈ liftDomain F g) (c : C) : (e * c) • x ∈ F := by
  obtain ⟨l, hl⟩ := hx
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul, ← hl, ← map_smul,
    mul_smul, hL, map_zero]

/-- The retraction of `liftDomain F g` onto `F`, at an element: `c ↦ eF((e c) x)(1)`. -/
def retractFun (x : liftDomain F g) : C →+ W where
  toFun c := (eF ⟨(e * c) • x.1, mem_of_mem_liftDomain hL F g x.2 c⟩).1 1
  map_zero' := by
    simp only [mul_zero, zero_smul]
    rw [show (⟨0, _⟩ : F) = 0 from rfl, map_zero]
    rfl
  map_add' c c' := by
    simp only [mul_add, add_smul]
    rw [show (⟨(e * c) • x.1 + (e * c') • x.1, _⟩ : F) =
      ⟨(e * c) • x.1, mem_of_mem_liftDomain hL F g x.2 c⟩ +
        ⟨(e * c') • x.1, mem_of_mem_liftDomain hL F g x.2 c'⟩ from rfl, map_add]
    rfl

theorem retractFun_apply (x : liftDomain F g) (c : C) :
    retractFun hL F eF g x c = (eF ⟨(e * c) • x.1, mem_of_mem_liftDomain hL F g x.2 c⟩).1 1 :=
  rfl

include he hδl hδr in
theorem retractFun_mem (x : liftDomain F g) :
    retractFun hL F eF g x ∈ CornerCoindAlong e δ W := by
  refine ⟨fun c => ?_, fun d c => ?_⟩
  · rw [retractFun_apply, retractFun_apply]
    simp only [← mul_assoc, he.eq]
  · rw [retractFun_apply, retractFun_apply]
    have hm : (⟨(e * (δ d * c)) • x.1, mem_of_mem_liftDomain hL F g x.2 _⟩ : F) =
        δ d • ⟨(e * c) • x.1, mem_of_mem_liftDomain hL F g x.2 c⟩ := by
      apply Subtype.ext
      change (e * (δ d * c)) • x.1 = δ d • (e * c) • x.1
      rw [← mul_smul, ← mul_assoc, hδl, ← mul_assoc, hδr]
    rw [hm, map_smul, smul_apply, one_mul, ← mul_one (δ d), map_δ]

/-- **The retraction** `liftDomain F g → Hom_D(e C, W)`. -/
def retract : liftDomain F g →ₗ[C] CornerCoindAlong e δ W where
  toFun x := ⟨retractFun hL F eF g x, retractFun_mem he hδl hδr hL F eF g x⟩
  map_add' x y := ext fun c => by
    change retractFun hL F eF g (x + y) c = retractFun hL F eF g x c + retractFun hL F eF g y c
    rw [retractFun_apply, retractFun_apply, retractFun_apply]
    rw [show (⟨(e * c) • (x + y).1, mem_of_mem_liftDomain hL F g (x + y).2 c⟩ : F) =
      ⟨(e * c) • x.1, mem_of_mem_liftDomain hL F g x.2 c⟩ +
        ⟨(e * c) • y.1, mem_of_mem_liftDomain hL F g y.2 c⟩ from
      Subtype.ext (smul_add _ _ _), map_add]
    rfl
  map_smul' c' x := ext fun c => by
    change retractFun hL F eF g (c' • x) c = retractFun hL F eF g x (c * c')
    rw [retractFun_apply, retractFun_apply]
    congr 3
    refine Subtype.ext ?_
    change (e * c) • c' • x.1 = (e * (c * c')) • x.1
    rw [← mul_smul, mul_assoc]

theorem retract_apply_of_mem (x : liftDomain F g) (hx : x.1 ∈ F) :
    retract he hδl hδr hL F eF g x = eF ⟨x.1, hx⟩ := ext fun c => by
  change (eF ⟨(e * c) • x.1, _⟩).1 1 = (eF ⟨x.1, hx⟩).1 c
  rw [show (⟨(e * c) • x.1, mem_of_mem_liftDomain hL F g x.2 c⟩ : F) =
    (e * c) • ⟨x.1, hx⟩ from rfl, map_smul, smul_apply, one_mul, map_e]

/-- The section on `liftDomain F g`: `x ↦ x - eF⁻¹(r(x))`, which kills `F`. -/
def sect : liftDomain F g →ₗ[C] E :=
  (liftDomain F g).subtype - F.subtype ∘ₗ eF.symm.toLinearMap ∘ₗ retract he hδl hδr hL F eF g

theorem sect_eq_zero_of_mem (x : liftDomain F g) (hx : x.1 ∈ F) :
    sect he hδl hδr hL F eF g x = 0 := by
  change x.1 - (eF.symm (retract he hδl hδr hL F eF g x)).1 = 0
  rw [retract_apply_of_mem he hδl hδr hL F eF g x hx, LinearEquiv.symm_apply_apply, sub_self]

theorem mkQ_sect (x : liftDomain F g) : F.mkQ (sect he hδl hδr hL F eF g x) = F.mkQ x.1 := by
  change F.mkQ (x.1 - (eF.symm _).1) = _
  rw [map_sub, Submodule.mkQ_apply F (eF.symm _).1,
    (Submodule.Quotient.mk_eq_zero F).2 (eF.symm _).2, sub_zero]

theorem exists_preimage (l : L) : ∃ x : liftDomain F g, F.mkQ x.1 = g l := by
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective F (g l)
  exact ⟨⟨x, l, hx.symm⟩, hx⟩

include he hδl hδr hL eF in
/-- **Every extension of `L` by `Hom_D(e C, W)` splits.** -/
theorem exists_lift : ∃ h : L →ₗ[C] E, F.mkQ ∘ₗ h = g := by
  classical
  choose pre hpre using exists_preimage F g
  have key : ∀ (x y : liftDomain F g), F.mkQ x.1 = F.mkQ y.1 →
      sect he hδl hδr hL F eF g x = sect he hδl hδr hL F eF g y := fun x y hxy => by
    rw [← sub_eq_zero, ← map_sub]
    refine sect_eq_zero_of_mem he hδl hδr hL F eF g _ ?_
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    change F.mkQ (x.1 - y.1) = 0
    rw [map_sub, hxy, sub_self]
  refine ⟨{ toFun := fun l => sect he hδl hδr hL F eF g (pre l)
            map_add' := fun l l' => ?_
            map_smul' := fun c l => ?_ }, ?_⟩
  · rw [← map_add]
    refine key _ _ ?_
    change F.mkQ (pre (l + l')).1 = F.mkQ ((pre l).1 + (pre l').1)
    rw [hpre, map_add, map_add, hpre, hpre]
  · rw [RingHom.id_apply, ← map_smul]
    refine key _ _ ?_
    change F.mkQ (pre (c • l)).1 = F.mkQ (c • (pre l).1)
    rw [hpre, map_smul, map_smul, hpre]
  · refine LinearMap.ext fun l => ?_
    change F.mkQ (sect he hδl hδr hL F eF g (pre l)) = g l
    rw [mkQ_sect, hpre]

end Lift

include he hδl hδr hL in
/-- **`Hom_D(e C, W)` is right orthogonal to every module killed by `e`.** -/
theorem isRightOrthogonal : IsRightOrthogonal C L (CornerCoindAlong e δ W) where
  hom_eq_zero := hom_eq_zero hL
  exists_lift _ _ _ F eF g := exists_lift he hδl hδr hL F eF g

end CornerCoindAlong

end CoindAlong

/-! ### Induction from the corner `A e_L` -/

section Induced

variable {k : Type u} [CommRing k] {A D : Type u} [Ring A] [Algebra k A] [Ring D] [Algebra k D]
  (ι : D →ₙₐ[k] A)

/-- The left ideal `A e_L = {z | z ι(1) = z}`. -/
def CornerLeftIdeal : Submodule A A where
  carrier := {z | z * ι 1 = z}
  add_mem' {z z'} hz hz' := by
    change (z + z') * _ = z + z'
    rw [add_mul, hz, hz']
  zero_mem' := zero_mul _
  smul_mem' a z hz := by
    change (a * z) * _ = a * z
    rw [mul_assoc, hz]

variable {ι}

theorem mul_mem_cornerLeftIdeal (z : A) (d : D) : z * ι d ∈ CornerLeftIdeal ι := by
  change z * ι d * ι 1 = z * ι d
  rw [mul_assoc, ← map_mul, mul_one]

/-- The right action of `D` on `A e_L`, `z · d = z ι(d)`. -/
instance : SMul Dᵐᵒᵖ (CornerLeftIdeal ι) where
  smul d z := ⟨z.1 * ι (unop d), mul_mem_cornerLeftIdeal _ _⟩

theorem op_smul_cornerLeftIdeal_coe (d : D) (z : CornerLeftIdeal ι) :
    ((op d • z : CornerLeftIdeal ι) : A) = z.1 * ι d := rfl

instance : Module Dᵐᵒᵖ (CornerLeftIdeal ι) where
  one_smul z := Subtype.ext z.2
  mul_smul d d' z := Subtype.ext (by
    change z.1 * ι (unop (d * d')) = z.1 * ι (unop d') * ι (unop d)
    rw [unop_mul, map_mul, mul_assoc])
  smul_zero d := Subtype.ext (zero_mul _)
  smul_add d z z' := Subtype.ext (add_mul _ _ _)
  add_smul d d' z := Subtype.ext (by
    change z.1 * ι (unop (d + d')) = z.1 * ι (unop d) + z.1 * ι (unop d')
    rw [unop_add, map_add, mul_add])
  zero_smul z := Subtype.ext (by
    change z.1 * ι (unop 0) = 0
    rw [unop_zero, map_zero, mul_zero])

instance : SMulCommClass A Dᵐᵒᵖ (CornerLeftIdeal ι) where
  smul_comm _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

variable (δ : D →ₙₐ[k] A) (V : Type u) [AddCommGroup V] [Module k V] [Module D V]
  [IsScalarTower k D V]

/-- The `k`-module structure of `Hom_D(e_R A, V)` through `k → A`. -/
instance : Module k (CornerCoindAlong (δ 1) δ V) :=
  Module.compHom _ (algebraMap k A)

instance : IsScalarTower k A (CornerCoindAlong (δ 1) δ V) where
  smul_assoc r a f := by
    change (r • a) • f = algebraMap k A r • (a • f)
    rw [Algebra.smul_def, mul_smul]

variable {δ V}

omit [Module k V] [IsScalarTower k D V] in
theorem coindAlong_smul_apply (a : A) (f : CornerCoindAlong (δ 1) δ V) (x : A) :
    (a • f).1 x = f.1 (x * a) := rfl

/-- `f(r x) = r f(x)` for `r ∈ k`. -/
theorem coindAlong_algebraMap_mul (f : CornerCoindAlong (δ 1) δ V) (r : k) (x : A) :
    f.1 (algebraMap k A r * x) = r • f.1 x := by
  have h1 : δ 1 * algebraMap k A r = δ (r • 1) := by
    rw [map_smul, ← Algebra.commutes, Algebra.smul_def]
  rw [← CornerCoindAlong.map_e f, ← mul_assoc, h1, CornerCoindAlong.map_δ, smul_assoc,
    one_smul]

variable (τ : A →ₗ[k] D) (hτι : ∀ x d, τ (x * ι d) = τ x * d)
  (hτδ : ∀ d x, τ (δ d * x) = d * τ x)

/-- The function `y ↦ τ(y z) v` on `A`. -/
def inducedCornerFun (z : A) (v : V) : A →+ V where
  toFun y := τ (y * z) • v
  map_zero' := by rw [zero_mul, map_zero, zero_smul]
  map_add' y y' := by rw [add_mul, map_add, add_smul]

omit [Module k V] [IsScalarTower k D V] in
include hτδ in
theorem inducedCornerFun_mem (z : A) (v : V) :
    inducedCornerFun τ z v ∈ CornerCoindAlong (δ 1) δ V := by
  refine ⟨fun c => ?_, fun d c => ?_⟩
  · change τ (δ 1 * c * z) • v = τ (c * z) • v
    rw [mul_assoc, hτδ, one_mul]
  · change τ (δ d * c * z) • v = d • τ (c * z) • v
    rw [mul_assoc, hτδ, mul_smul]

/-- The bilinear map `(z, v) ↦ (y ↦ τ(y z) v)`. -/
def inducedCornerBil :
    CornerLeftIdeal ι →ₗ[k] V →ₗ[k] CornerCoindAlong (δ 1) δ V :=
  LinearMap.mk₂ k (fun z v => ⟨inducedCornerFun τ z.1 v, inducedCornerFun_mem τ hτδ z.1 v⟩)
    (fun z z' v => CornerCoindAlong.ext fun y => by
      change τ (y * (z.1 + z'.1)) • v = τ (y * z.1) • v + τ (y * z'.1) • v
      rw [mul_add, map_add, add_smul])
    (fun r z v => CornerCoindAlong.ext fun y => by
      change τ (y * (r • z.1)) • v = τ (y * algebraMap k A r * z.1) • v
      rw [Algebra.smul_def, mul_assoc])
    (fun z v v' => CornerCoindAlong.ext fun y => smul_add _ _ _)
    (fun r z v => CornerCoindAlong.ext fun y => by
      change τ (y * z.1) • (r • v) = τ (y * algebraMap k A r * z.1) • v
      rw [← Algebra.commutes, mul_assoc, ← Algebra.smul_def, map_smul, smul_assoc, smul_comm])

include hτι in
theorem inducedCornerBil_balanced (z : CornerLeftIdeal ι) (d : D) (v : V) :
    inducedCornerBil τ hτδ (op d • z) v = inducedCornerBil τ hτδ z (d • v) :=
  CornerCoindAlong.ext fun y => by
    change τ (y * (z.1 * ι d)) • v = τ (y * z.1) • d • v
    rw [← mul_assoc, hτι, mul_smul]

/-- **The comparison** `A e_L ⊗_D V → Hom_D(e_R A, V)`, `z ⊗ v ↦ (y ↦ τ(y z) v)`, `A`-linear. -/
def inducedCornerMap :
    BalancedTensor k A D (CornerLeftIdeal ι) V →ₗ[A] CornerCoindAlong (δ 1) δ V :=
  BalancedTensor.liftB (inducedCornerBil τ hτδ) (inducedCornerBil_balanced τ hτι hτδ)
    (fun a z v => CornerCoindAlong.ext fun y => by
      change τ (y * (a * z.1)) • v = τ (y * a * z.1) • v
      rw [mul_assoc])

theorem inducedCornerMap_tmul_apply (z : CornerLeftIdeal ι) (v : V) (y : A) :
    (inducedCornerMap τ hτι hτδ (BalancedTensor.tmul z v)).1 y = τ (y * z.1) • v := rfl

variable {J : Type*} [Fintype J] (γ : J → A) (κ : J → A →ₗ[k] D)
  (hκ : ∀ j d y, κ j (δ d * y) = d * κ j y) (hsum : ∀ y, δ 1 * y = ∑ j, δ (κ j y) * γ j)
  (hex : ∀ G : A →ₗ[k] D, (∀ d y, G (δ d * y) = d * G y) →
    ∃ z, z * ι 1 = z ∧ ∀ y, τ (y * z) = G y)
  (huniq : ∀ z, z * ι 1 = z → (∀ y, τ (y * z) = 0) → z = 0)

/-- The dual elements `z_j ∈ A e_L` with `τ(y z_j) = κ_j(y)`, by (IC′). -/
def dualCornerElt (j : J) : CornerLeftIdeal ι :=
  ⟨(hex (κ j) (hκ j)).choose, (hex (κ j) (hκ j)).choose_spec.1⟩

omit [Fintype J] in
theorem trace_mul_dualCornerElt (j : J) (y : A) :
    τ (y * (dualCornerElt τ κ hκ hex j).1) = κ j y :=
  (hex (κ j) (hκ j)).choose_spec.2 y

/-- The inverse `f ↦ ∑_j z_j ⊗ f(γ_j)`, as an additive map. -/
def coindInducedCorner :
    CornerCoindAlong (δ 1) δ V →+ BalancedTensor k A D (CornerLeftIdeal ι) V where
  toFun f := ∑ j, BalancedTensor.tmul (dualCornerElt τ κ hκ hex j) (f.1 (γ j))
  map_zero' := by
    refine Finset.sum_eq_zero fun j _ => ?_
    change BalancedTensor.tmul _ ((0 : A →+ V) (γ j)) = 0
    rw [AddMonoidHom.zero_apply, BalancedTensor.tmul_zero]
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change BalancedTensor.tmul _ ((f.1 + g.1) (γ j)) = _
    rw [AddMonoidHom.add_apply, BalancedTensor.tmul_add]

include hsum in
theorem inducedCornerMap_coindInducedCorner (f : CornerCoindAlong (δ 1) δ V) :
    inducedCornerMap τ hτι hτδ (coindInducedCorner τ γ κ hκ hex f) = f := by
  refine CornerCoindAlong.ext fun y => ?_
  change (inducedCornerMap τ hτι hτδ (∑ j, BalancedTensor.tmul (dualCornerElt τ κ hκ hex j)
    (f.1 (γ j)))).1 y = f.1 y
  rw [map_sum, AddSubgroup.val_finsetSum, AddMonoidHom.finsetSum_apply]
  simp only [inducedCornerMap_tmul_apply, trace_mul_dualCornerElt]
  rw [← CornerCoindAlong.map_e f, hsum, map_sum]
  exact Finset.sum_congr rfl fun j _ => (CornerCoindAlong.map_δ f _ _).symm

include hτι hτδ hsum huniq in
/-- `∑_j z_j ι(τ(γ_j z)) = z` for `z ∈ A e_L`. -/
theorem sum_dualCornerElt_mul (z : CornerLeftIdeal ι) :
    ∑ j, (dualCornerElt τ κ hκ hex j).1 * ι (τ (γ j * z.1)) = z.1 := by
  rw [← sub_eq_zero]
  refine huniq _ ?_ fun y => ?_
  · rw [sub_mul, Finset.sum_mul, z.2]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← map_mul, mul_one]
  · rw [mul_sub, map_sub, Finset.mul_sum, map_sum, sub_eq_zero]
    simp only [← mul_assoc, hτι, trace_mul_dualCornerElt]
    rw [← one_mul (τ (y * z.1)), ← hτδ, ← mul_assoc, hsum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hτδ]

include hτι hτδ hsum huniq in
theorem coindInducedCorner_inducedCornerMap
    (t : BalancedTensor k A D (CornerLeftIdeal ι) V) :
    coindInducedCorner τ γ κ hκ hex (inducedCornerMap τ hτι hτδ t) = t := by
  induction t using BalancedTensor.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul z v =>
    change ∑ j, BalancedTensor.tmul (dualCornerElt τ κ hκ hex j) (τ (γ j * z.1) • v) = _
    have h1 : ∀ j, (BalancedTensor.tmul (dualCornerElt τ κ hκ hex j) (τ (γ j * z.1) • v) :
        BalancedTensor k A D (CornerLeftIdeal ι) V) =
        BalancedTensor.mkBil k A D (CornerLeftIdeal ι) V
          (op (τ (γ j * z.1)) • dualCornerElt τ κ hκ hex j) v := fun j =>
      (BalancedTensor.op_smul_tmul _ _ _).symm
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← LinearMap.sum_apply, ← map_sum]
    change BalancedTensor.tmul _ v = _
    congr 1
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    exact sum_dualCornerElt_mul τ hτι hτδ γ κ hκ hsum hex huniq z
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- **(IC′) on modules**: `A e_L ⊗_D V ≅ Hom_D(e_R A, V)` as left `A`-modules. -/
def inducedCornerEquiv :
    BalancedTensor k A D (CornerLeftIdeal ι) V ≃ₗ[A] CornerCoindAlong (δ 1) δ V :=
  LinearEquiv.ofBijective (inducedCornerMap τ hτι hτδ)
    ⟨fun s t hst => by
      rw [← coindInducedCorner_inducedCornerMap τ hτι hτδ γ κ hκ hsum hex huniq s, hst,
        coindInducedCorner_inducedCornerMap τ hτι hτδ γ κ hκ hsum hex huniq t],
      fun f => ⟨_, inducedCornerMap_coindInducedCorner τ hτι hτδ γ κ hκ hsum hex f⟩⟩

include hτι hτδ hκ hsum hex huniq in
/-- **Modules induced from `A e_L` are right orthogonal to modules killed by `e_R`**: under (IC′)
and a finite dual basis of `e_R A` over `D`, `A e_L ⊗_D V` is right orthogonal to every
`A`-module `L` with `e_R L = 0`. -/
theorem isRightOrthogonal_inducedCorner {L : Type u} [AddCommGroup L] [Module A L]
    (hL : ∀ l : L, δ 1 • l = 0) :
    IsRightOrthogonal A L (BalancedTensor k A D (CornerLeftIdeal ι) V) :=
  (CornerCoindAlong.isRightOrthogonal (W := V)
      (show IsIdempotentElem (δ 1) by rw [IsIdempotentElem, ← map_mul, mul_one])
      (fun d => by rw [← map_mul, one_mul]) (fun d => by rw [← map_mul, mul_one]) hL).of_linearEquiv
    (inducedCornerEquiv τ hτι hτδ γ κ hκ hsum hex huniq).symm

end Induced

end Categorification

end
