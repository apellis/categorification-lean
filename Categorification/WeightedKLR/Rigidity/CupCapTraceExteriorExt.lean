/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CompactModules
import Categorification.Algebra.DerivedTensorProjectiveHom
import Categorification.Algebra.ExtLinearShift
import Categorification.Algebra.ExtTorVanishing
import Categorification.WeightedKLR.Rigidity.CupCapTraceSpectatorDual
import Categorification.WeightedKLR.Rigidity.CupCapTraceMiddleDualInjective
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Exterior Ext for the trace test

In the right side of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the
middle Hom is taken against an injective module. For a free outer factor, induction
from the middle algebra and its exact restriction identify the Ext groups with the
middle Ext groups. A finite projective outer factor then follows by retract.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Categorification

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace TraceExterior

variable {k : Type} [Field k] {R : Type} [Ring R] [Algebra k R]

private abbrev baseModule (M : ModuleCat.{0} R) : Module k M :=
  Module.compHom M (algebraMap k R)

attribute [local instance] baseModule

private theorem baseTower (M : ModuleCat.{0} R) : IsScalarTower k R M :=
  ⟨fun c a x => by
    change (c • a) • x = (algebraMap k R c) • a • x
    rw [Algebra.smul_def, mul_smul]⟩

attribute [local instance] baseTower

variable (k A B : Type) [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

local notation "E" => A ⊗[k] B

private abbrev middleInclusion : B →ₐ[k] E := Algebra.TensorProduct.includeRight

private abbrev outerInclusion : A →ₐ[k] E := Algebra.TensorProduct.includeLeft

private abbrev freeOuter : ModuleCat.{0} B ⥤ ModuleCat.{0} E where
  obj N := ModuleCat.of E (ExtTensor k A N)
  map g := ModuleCat.ofHom (ExtTensor.map LinearMap.id g.hom)
  map_id _ := ModuleCat.hom_ext ExtTensor.map_id
  map_comp f g := ModuleCat.hom_ext (by simpa only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.id_comp] using
    (ExtTensor.map_comp (k := k) (LinearMap.id : A →ₗ[A] A) f.hom LinearMap.id g.hom))

private abbrev restriction : ModuleCat.{0} E ⥤ ModuleCat.{0} B :=
  ModuleCat.restrictScalars (middleInclusion k A B).toRingHom

local notation "Res" => restriction k A B

variable {B} in
private instance : (freeOuter k A B).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.ext fun x => by
    let idA : A →ₗ[A] A := LinearMap.id
    change ExtTensor.map (k := k) idA (f.hom + g.hom) x =
      ExtTensor.map (k := k) idA f.hom x + ExtTensor.map (k := k) idA g.hom x
    induction x using ExtTensor.induction_on with
    | zero => simp
    | tmul a y => simp only [ExtTensor.map_tmul, LinearMap.add_apply, ExtTensor.tmul_add]
    | add x y hx hy => simp only [map_add, hx, hy]; abel)

variable {k A B} {X : ModuleCat.{0} B} {Y : ModuleCat.{0} (A ⊗[k] B)}

private def restrictExteriorHom
    (f : (freeOuter k A B).obj X ⟶ Y) : X ⟶ (Res).obj Y := by
  let g : X →ₗ[B] (Res).obj Y :=
    { toFun := fun x => (show (Res).obj Y from f.hom (ExtTensor.tmul 1 x))
      map_add' a b := by rw [ExtTensor.tmul_add, map_add]
      map_smul' b x := by
        change f.hom (ExtTensor.tmul 1 (b • x)) = (middleInclusion k A B b) • f.hom (ExtTensor.tmul 1 x)
        rw [← map_smul]
        change _ = f.hom ((1 ⊗ₜ[k] b : E) • ExtTensor.tmul 1 x)
        rw [ExtTensor.smul_tmul]
        exact congrArg (fun a : A => f.hom (ExtTensor.tmul a (b • x)))
          (one_mul (1 : A)).symm }
  exact @ModuleCat.ofHom B _ X ((Res).obj Y) _ _ _ _ g

private def extendExteriorHom
    (f : X ⟶ (Res).obj Y) : (freeOuter k A B).obj X ⟶ Y := by
  let e : ExtTensor k A X →ₗ[k] Y := ExtTensor.lift
    (LinearMap.mk₂ k (fun (a : A) (x : X) => (outerInclusion k A B a) • (f.hom x : Y))
      (fun _ _ _ => by rw [map_add, add_smul])
      (fun c a x => by
        change (outerInclusion k A B (c • a)) • (show Y from f.hom x) =
          c • ((outerInclusion k A B a) • (show Y from f.hom x))
        rw [map_smul, smul_assoc])
      (fun a x y => by
        change (outerInclusion k A B a) • (f.hom (x + y) : Y) = _
        rw [map_add, smul_add])
      (fun c a x => by
        have hs : (show Y from f.hom (c • x)) = c • (show Y from f.hom x) := by
          change (show Y from f.hom ((algebraMap k B c) • x)) =
            (algebraMap k E c) • (show Y from f.hom x)
          rw [map_smul]
          change (middleInclusion k A B (algebraMap k B c)) • (show Y from f.hom x) = _
          rw [AlgHom.commutes]
        change (outerInclusion k A B a) • (show Y from f.hom (c • x)) = _
        rw [hs]
        change (outerInclusion k A B a) • ((algebraMap k E c) • (show Y from f.hom x)) =
          (algebraMap k E c) • ((outerInclusion k A B a) • (show Y from f.hom x))
        rw [smul_smul, smul_smul]
        exact congrArg (fun r : E => r • (show Y from f.hom x)) (Algebra.commutes c _).symm))
  refine ModuleCat.ofHom
    { toFun := e
      map_add' := map_add e
      map_smul' := ExtTensor.smul_eq_induction (map_add e) (map_zero e) fun a b p x => ?_ }
  rw [ExtTensor.smul_tmul]
  change (outerInclusion k A B (a * p)) • (f.hom (b • x) : Y) =
    (a ⊗ₜ[k] b : E) • (outerInclusion k A B p) • (f.hom x : Y)
  rw [map_smul f.hom]
  change ((a * p) ⊗ₜ[k] (1 : B) : E) • ((1 ⊗ₜ[k] b : E) • (f.hom x : Y)) =
    (a ⊗ₜ[k] b : E) • ((p ⊗ₜ[k] (1 : B) : E) • (f.hom x : Y))
  rw [smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [mul_one]

private theorem restrictExteriorHom_apply
    (f : (freeOuter k A B).obj X ⟶ Y) (x : X) :
    (show Y from (restrictExteriorHom f).hom x) = f.hom (ExtTensor.tmul 1 x) := rfl

private theorem extendExteriorHom_apply
    (f : X ⟶ (Res).obj Y) (a : A) (x : X) :
    (extendExteriorHom f).hom (ExtTensor.tmul a x) =
      (outerInclusion k A B a) • (show Y from f.hom x) := rfl

variable (k A B)

/-- The exterior tensor with the free outer regular module is left adjoint to
restriction to the middle algebra. -/
private def freeOuterAdj : freeOuter k A B ⊣ (Res) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := restrictExteriorHom
          invFun := extendExteriorHom
          left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext fun z => by
            induction z using ExtTensor.induction_on with
            | zero => rw [map_zero, map_zero]
            | add z z' hz hz' => rw [map_add, map_add, hz, hz']
            | tmul a x =>
              rw [extendExteriorHom_apply, restrictExteriorHom_apply, ← map_smul]
              change f.hom ((a ⊗ₜ[k] (1 : B) : E) • ExtTensor.tmul 1 x) = _
              rw [ExtTensor.smul_tmul, one_smul]
              exact congrArg (fun p : A => f.hom (ExtTensor.tmul p x)) (mul_one a))
          right_inv := fun f => ModuleCat.hom_ext (LinearMap.ext fun x => by
            have hx := restrictExteriorHom_apply (extendExteriorHom f) x
            rw [extendExteriorHom_apply, map_one, one_smul] at hx
            exact hx) }
      homEquiv_naturality_left_symm := fun f g => ModuleCat.hom_ext
        (LinearMap.ext fun z => by
          induction z using ExtTensor.induction_on with
          | zero => rw [map_zero, map_zero]
          | add z z' hz hz' => rw [map_add, map_add, hz, hz']
          | tmul a x => rfl)
      homEquiv_naturality_right := fun f g => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

private instance : PreservesFiniteLimits (freeOuter k A B) := by
  have := (freeOuterAdj k A B).leftAdjoint_preservesColimits
  have : (freeOuter k A B).PreservesMonomorphisms :=
    ⟨fun f hf => (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap (f.hom.restrictScalars k)
        ((ModuleCat.mono_iff_injective f).1 hf))⟩
  have := (freeOuter k A B).preservesHomology_of_preservesMonos_and_cokernels
  exact (freeOuter k A B).preservesFiniteLimits_of_preservesHomology

private instance : PreservesFiniteColimits (freeOuter k A B) :=
  have := (freeOuterAdj k A B).leftAdjoint_preservesColimits
  inferInstance

private instance : (Res).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact hS

private instance : PreservesFiniteLimits (Res) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

private instance : PreservesFiniteColimits (Res) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

private def restrictExteriorPi (W : ModuleCat.{0} A) [FiniteDimensional k W] (J : ModuleCat.{0} B) :
    (Res).obj (ModuleCat.of E (ExtTensor k W J)) ≅
      ModuleCat.of B (Fin (Module.finrank k W) → J) := by
  let basis := Module.finBasis k W
  let e : ExtTensor k W J ≃ₗ[k] (Fin (Module.finrank k W) → J) :=
    ExtTensor.equivTensor ≪≫ₗ TensorProduct.comm k W J ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k J) basis.equivFun ≪≫ₗ
    TensorProduct.piScalarRight k k J _
  have he (w : W) (v : J) : e (ExtTensor.tmul w v) = fun i => basis.equivFun w i • v := by
    change TensorProduct.piScalarRightHom k k J _ (v ⊗ₜ[k] basis.equivFun w) = _
    exact TensorProduct.piScalarRightHom_tmul k k J _ v _
  let eLin : ((Res).obj (ModuleCat.of E (ExtTensor k W J))) ≃ₗ[B] (Fin (Module.finrank k W) → J) :=
    { e.toAddEquiv with
      map_smul' := fun b x => by
        change e ((1 ⊗ₜ[k] b : E) • (show ExtTensor k W J from x)) = b • e x
        induction x using ExtTensor.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
        | tmul w j =>
          rw [ExtTensor.smul_tmul, one_smul, he, he]
          funext i
          exact smul_comm _ _ _ }
  exact eLin.toModuleIso

private theorem injective_modulePi (J : ModuleCat.{0} B) [Injective J] (r : ℕ) :
    Injective (ModuleCat.of B (Fin r → J)) := by
  constructor
  intro X Y f g hg
  let p (i : Fin r) : ModuleCat.of B (Fin r → J) ⟶ J := ModuleCat.ofHom (LinearMap.proj i)
  choose h hh using fun i => Injective.factors (f ≫ p i) g
  refine ⟨ModuleCat.ofHom (LinearMap.pi fun i => (h i).hom), ?_⟩
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => funext fun i => congrArg (fun q : X ⟶ J => q.hom x) (hh i)

private theorem subsingleton_ext_freeOuter (X : ModuleCat.{0} B) (W : ModuleCat.{0} A)
    [FiniteDimensional k W] (J : ModuleCat.{0} B) [Injective J] (n : ℕ) (hn : 0 < n) :
    Subsingleton (Abelian.Ext.{0} ((freeOuter k A B).obj X) (ModuleCat.of E (ExtTensor k W J)) n) := by
  have : Injective ((Res).obj (ModuleCat.of E (ExtTensor k W J))) :=
    Injective.of_iso (restrictExteriorPi k A B W J).symm
      (injective_modulePi B J (Module.finrank k W))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (freeOuterAdj k A B).extEquiv.subsingleton_congr.2
    (Abelian.Ext.subsingleton_of_injective X ((Res).obj (ModuleCat.of E (ExtTensor k W J))) m)

private def exteriorPiLeft (r : ℕ) (X : ModuleCat.{0} B) :
    ExtTensor k (Fin r → A) X ≃ₗ[E] (Fin r → ExtTensor k A X) := by
  let e : ExtTensor k (Fin r → A) X ≃ₗ[k] (Fin r → ExtTensor k A X) :=
    TensorProduct.piLeft k X (fun _ : Fin r => A)
  have he (a : Fin r → A) (x : X) : e (ExtTensor.tmul a x) = fun i => ExtTensor.tmul (a i) x := by
    funext i
    change (TensorProduct.piLeft k X (fun _ : Fin r => A)) (a ⊗ₜ[k] x) i = a i ⊗ₜ[k] x
    simp
  exact
    { e.toAddEquiv with
      map_smul' := fun s z => ExtTensor.smul_eq_induction (map_add e) (map_zero e)
        (fun a b p x => by
          rw [ExtTensor.smul_tmul, he, he]
          funext i
          exact (ExtTensor.smul_tmul a b (p i) x).symm) s z }

private theorem subsingleton_ext_of_retract {X X' Y : ModuleCat.{0} E}
    (i : X ⟶ X') (p : X' ⟶ X) (h : i ≫ p = 𝟙 X) (n : ℕ)
    (hbig : Subsingleton (Abelian.Ext.{0} X' Y n)) :
    Subsingleton (Abelian.Ext.{0} X Y n) := by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  have h₀ : (Abelian.Ext.mk₀ p).comp e (zero_add n) = 0 := Subsingleton.elim _ _
  have h₁ : (Abelian.Ext.mk₀ i).comp ((Abelian.Ext.mk₀ p).comp e (zero_add n)) (zero_add n) = e := by
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, h,
      Abelian.Ext.mk₀_id_comp]
  rw [h₀, Abelian.Ext.comp_zero] at h₁
  exact h₁.symm

/-- Positive Ext from the exterior product of a finite projective outer module and a
middle module vanishes into the exterior product of a finite-dimensional outer
module and an injective middle module. This gives the exterior vanishing used on the
right side of Webster v3, Lemma 7.19. -/
theorem subsingleton_ext_exterior_of_projective_outer_injective_middle
    (P W : ModuleCat.{0} A) (X J : ModuleCat.{0} B)
    [Module.Projective A P] [Module.Finite A P] [FiniteDimensional k W] [Injective J]
    (n : ℕ) (hn : 0 < n) :
    Subsingleton (Abelian.Ext.{0} (ModuleCat.of E (ExtTensor k P X))
      (ModuleCat.of E (ExtTensor k W J)) n) := by
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p (LinearMap.id : P →ₗ[A] P) hp
  let X₀ := (freeOuter k A B).obj X
  let Xr := ModuleCat.of E (ExtTensor k (Fin r → A) X)
  let Y := ModuleCat.of E (ExtTensor k W J)
  let copies : Fin r → ModuleCat.{0} E := fun _ => X₀
  let e : Xr ≅ ⨁ copies := (exteriorPiLeft k A B r X).toModuleIso ≪≫
    (ModuleCat.biproductIsoPi copies).symm
  have hCopies : ∀ i, Subsingleton (Abelian.Ext.{0} (copies i) Y n) :=
    fun _ => subsingleton_ext_freeOuter k A B X W J n hn
  have hb : Subsingleton (Abelian.Ext.{0} (⨁ copies) Y n) :=
    (Abelian.Ext.biproductAddEquiv (biproduct.isBilimit copies) Y n).subsingleton_congr.2
      ⟨fun f g => funext fun i => @Subsingleton.elim _ (hCopies i) (f i) (g i)⟩
  have hr : Subsingleton (Abelian.Ext.{0} Xr Y n) :=
    subsingleton_ext_of_retract k A B e.hom e.inv e.hom_inv_id n hb
  let ι : ModuleCat.of E (ExtTensor k P X) ⟶ Xr := ModuleCat.ofHom (ExtTensor.map i LinearMap.id)
  let π : Xr ⟶ ModuleCat.of E (ExtTensor k P X) := ModuleCat.ofHom (ExtTensor.map p LinearMap.id)
  have h : ι ≫ π = 𝟙 _ := by
    apply ModuleCat.hom_ext
    change (ExtTensor.map p LinearMap.id).comp (ExtTensor.map i LinearMap.id) = _
    rw [← ExtTensor.map_comp, hi, LinearMap.id_comp]
    exact ExtTensor.map_id
  exact subsingleton_ext_of_retract k A B ι π h n hr

section MidSpect

variable (k A B C : Type) [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C]

local notation "D" => A ⊗[k] C
set_option hygiene false in
local notation "TraceE" => A ⊗[k] (B ⊗[k] C)
local notation "E'" => (A ⊗[k] C) ⊗[k] B

/-- Put the two outer algebras first while preserving the order of their factors. -/
def traceOuterMiddleAlgEquiv : TraceE ≃ₐ[k] E' :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A)
    (Algebra.TensorProduct.comm k B C)).trans (Algebra.TensorProduct.assoc k k k A C B).symm

private theorem traceOuterMiddleAlgEquiv_tmul (a : A) (b : B) (c : C) :
    traceOuterMiddleAlgEquiv k A B C (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a ⊗ₜ[k] c) ⊗ₜ[k] b :=
  rfl

variable (P X : Type) [AddCommGroup P] [Module k P] [Module (A ⊗[k] C) P] [IsScalarTower k (A ⊗[k] C) P]
  [AddCommGroup X] [Module k X] [Module B X] [IsScalarTower k B X]

/-- The three-block module `MidSpect` is the ordered exterior product when the
middle algebra is placed last. -/
def traceMidSpectRestrictExteriorIso :
    ModuleCat.of TraceE (MidSpect (k := k) P X) ≅
      (ModuleCat.restrictScalars (traceOuterMiddleAlgEquiv k A B C).toRingHom).obj
        (ModuleCat.of E' (ExtTensor k P X)) := by
  have h : midSpectRep (k := k) (A := A) (B := B) (C := C) P X =
      (ExtTensor.action (k := k) (A := D) (B := B) (P := P) (Q := X)).comp
        (traceOuterMiddleAlgEquiv k A B C).toAlgHom := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply TensorProduct.ext'
    intro b c
    change midSpectRep (k := k) P X (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      ExtTensor.action (k := k) (A := D) (B := B) (P := P) (Q := X) (traceOuterMiddleAlgEquiv k A B C (a ⊗ₜ[k] (b ⊗ₜ[k] c)))
    apply TensorProduct.ext'
    intro p x
    change midSpectRep (k := k) P X (a ⊗ₜ[k] (b ⊗ₜ[k] c)) (p ⊗ₜ[k] x) =
      ExtTensor.action (k := k) (A := D) (B := B) (P := P) (Q := X) (traceOuterMiddleAlgEquiv k A B C (a ⊗ₜ[k] (b ⊗ₜ[k] c)))
        (p ⊗ₜ[k] x)
    rw [midSpectRep_tmul, traceOuterMiddleAlgEquiv_tmul, ExtTensor.action_tmul]
  exact
    (show (ModuleCat.of TraceE (MidSpect (k := k) P X)) ≃ₗ[TraceE]
        (ModuleCat.restrictScalars (traceOuterMiddleAlgEquiv k A B C).toRingHom).obj
          (ModuleCat.of E' (ExtTensor k P X)) from
      { AddEquiv.refl (P ⊗[k] X) with
        map_smul' := fun r x => DFunLike.congr_fun (DFunLike.congr_fun h r) x }).toModuleIso


local notation "OuterMiddle" => (A ⊗[k] C) ⊗[k] B

/-- The exterior Ext vanishing in the original three-block order of the
nonnegative trace test of Webster, arXiv:1309.3796v3, Lemma 7.19. -/
theorem subsingleton_ext_midSpect_of_projective_outer_injective_middle
    (P W : ModuleCat.{0} (A ⊗[k] C)) (X J : ModuleCat.{0} B)
    [Module.Projective (A ⊗[k] C) P] [Module.Finite (A ⊗[k] C) P]
    [FiniteDimensional k W] [Injective J] (n : ℕ) (hn : 0 < n) :
    Subsingleton (Abelian.Ext.{0} (ModuleCat.of TraceE (MidSpect (k := k) P X))
      (ModuleCat.of TraceE (MidSpect (k := k) W J)) n) := by
  let eqv : ModuleCat.{0} OuterMiddle ≌ ModuleCat.{0} TraceE :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv (traceOuterMiddleAlgEquiv k A B C).toRingEquiv
  let X' := ModuleCat.of OuterMiddle (ExtTensor k P X)
  let Y' := ModuleCat.of OuterMiddle (ExtTensor k W J)
  have hExt : Subsingleton (Abelian.Ext.{0} X' Y' n) :=
    TraceExterior.subsingleton_ext_exterior_of_projective_outer_injective_middle
      k (A ⊗[k] C) B P W X J n hn
  have hOrdered : Subsingleton (Abelian.Ext.{0} (eqv.functor.obj X') (eqv.functor.obj Y') n) := by
    let e : Y' ≅ eqv.inverse.obj (eqv.functor.obj Y') := eqv.unitIso.app Y'
    have h : Subsingleton (Abelian.Ext.{0} X' (eqv.inverse.obj (eqv.functor.obj Y')) n) :=
      (Abelian.Ext.linearEquivOfIsoRight ℤ X' e n).subsingleton_congr.1 hExt
    exact eqv.toAdjunction.extEquiv.subsingleton_congr.2 h
  let eX := traceMidSpectRestrictExteriorIso k A B C P X
  let eY := traceMidSpectRestrictExteriorIso k A B C W J
  have hTarget : Subsingleton (Abelian.Ext.{0} (eqv.functor.obj X')
      (ModuleCat.of TraceE (MidSpect (k := k) W J)) n) :=
    (Abelian.Ext.linearEquivOfIsoRight ℤ (eqv.functor.obj X') eY n).subsingleton_congr.2 hOrdered
  exact (Abelian.Ext.linearEquivOfIso ℤ eX _ n).subsingleton_congr.1 hTarget

/-- The three-block exterior product on ordinary module objects. -/
def midSpectObj (W : ModuleCat.{0} (A ⊗[k] C)) (J : ModuleCat.{0} B) :
    ModuleCat.{0} TraceE :=
  ModuleCat.of TraceE (MidSpect (k := k) W J)

/-- The ordered trace coefficient with the middle field dual of the regular
module supplies the injective middle factor of the nonnegative trace test. -/
theorem subsingleton_ext_midSpect_regularRightDual
    (P W : ModuleCat.{0} (A ⊗[k] C)) (X : ModuleCat.{0} B)
    [Module.Projective (A ⊗[k] C) P] [Module.Finite (A ⊗[k] C) P]
    [FiniteDimensional k W] (n : ℕ) (hn : 0 < n) :
    Subsingleton (Abelian.Ext.{0} (midSpectObj k A B C P X)
      (midSpectObj k A B C W (ModuleCat.of B (RightDual k B))) n) := by
  let J := ModuleCat.of B (RightDual k B)
  have : Injective J := injective_regularRightDual k B
  exact subsingleton_ext_midSpect_of_projective_outer_injective_middle k A B C P W X J n hn

section Derived

open DG DG.DerivedCategory
open scoped DG.DegreeZero

variable {T M : Type} [Ring T] [AddCommGroup M]
  [Module TraceE M] [Module Tᵐᵒᵖ M] [SMulCommClass TraceE Tᵐᵒᵖ M]
  [DG.HasDerivedCategory.{0, 0} TraceE] [DG.HasDerivedCategory.{0, 0} T]

/-- Once the ordinary balanced tensor is identified with the three-block exterior
module, it supplies the nonnegative singleton test in the trace argument. -/
theorem subsingleton_hom_traceNonnegative_shift_of_exterior (hE : IsNonposGraded TraceE)
    (N : ModuleCat.{0} T) (P W : ModuleCat.{0} D) (L : ModuleCat.{0} B)
    [Module.Projective D P] [Module.Finite D P] [FiniteDimensional k W]
    (e : TensorProductOver T M N ≃ₗ[TraceE] midSpectObj k A B C P L)
    {Z : DG.DerivedCategory.{0, 0} TraceE}
    (eZ : Z ≅ moduleObj (midSpectObj k A B C W (ModuleCat.of B (RightDual k B))))
    (i : ℤ) (hi : 0 < i) :
    Subsingleton (((tStructure hE).truncGE 0).obj
      ((derivedTensor.{0} TraceE T M).obj (moduleObj N)) ⟶ Z⟦i⟧) := by
  let eH : ((tStructure hE).truncGE 0).obj ((derivedTensor.{0} TraceE T M).obj (moduleObj N)) ≅
      moduleObj (midSpectObj k A B C P L) :=
    derivedTensorTruncGEZeroStalkIso (A := TraceE) M hE N ≪≫
      Q.mapIso ((degreeZeroModuleFunctor TraceE).mapIso e.toModuleIso)
  exact subsingleton_hom_traceNonnegative_shift_of_ext _ _ eH eZ
    (subsingleton_ext_midSpect_regularRightDual k A B C P W L) i hi

end Derived

section BundledDual

private def midSpectMiddleCongr (W : ModuleCat.{0} D) (J J' : Type)
    [AddCommGroup J] [Module k J] [Module B J] [IsScalarTower k B J]
    [AddCommGroup J'] [Module k J'] [Module B J'] [IsScalarTower k B J']
    (eJ : J ≃ₗ[B] J') :
    ModuleCat.of TraceE (MidSpect (k := k) W J) ≅
      ModuleCat.of TraceE (MidSpect (k := k) W J') := by
  let e := ExtTensor.congr (k := k) (LinearEquiv.refl D W) eJ
  let res := ModuleCat.restrictScalars (traceOuterMiddleAlgEquiv k A B C).toRingHom
  exact traceMidSpectRestrictExteriorIso k A B C W J ≪≫
    res.mapIso e.toModuleIso ≪≫ (traceMidSpectRestrictExteriorIso k A B C W J').symm

/-- Bundling the middle module changes its displayed field action to the action
by restriction of scalars, preserving the exterior coefficient. -/
def midSpectMiddleObjIso (W : ModuleCat.{0} D) (J : Type)
    [AddCommGroup J] [Module k J] [Module B J] [IsScalarTower k B J] :
    ModuleCat.of TraceE (MidSpect (k := k) W J) ≅
      midSpectObj k A B C W (ModuleCat.of B J) := by
  let J' := ModuleCat.of B J
  let eJ : J ≃ₗ[B] J' := LinearEquiv.refl _ _
  exact @midSpectMiddleCongr k A B C _ _ _ _ _ _ _ W J J' _ _ _ _
    _ (baseModule J') _ (baseTower J') eJ

/-- The middle regular dual in the exterior coefficient of Webster v3,
Lemma 7.19, may use the field action from restriction of scalars. -/
def midSpectRegularDualObjIso (W : ModuleCat.{0} D) :
    ModuleCat.of TraceE (MidSpect (k := k) W (RightDual k B)) ≅
      midSpectObj k A B C W (ModuleCat.of B (RightDual k B)) :=
  midSpectMiddleObjIso k A B C W (RightDual k B)

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]

local notation "Y" => ExtTensor k (RightDual k A) (RightDual k C)
local notation "Z" => ModuleCat.of D Y
local notation "J" => RightDual k B

/-- The regular dual comparison for the outer singleton standardizations in
Webster v3, Lemma 7.19. The outer spectator is bundled in `ModuleCat`, with
scalars restricted along the outer algebra map. -/
def midSpectRegularDualBundledIso :
    ModuleCat.of TraceE (MidSpect (k := k) Z J) ≅
      ModuleCat.of TraceE (RightDual k TraceE) := by
  let e : Z ≃ₗ[D] Y := LinearEquiv.refl _ _
  let eTensor : Z ⊗[k] J ≃ₗ[k] Y ⊗[k] J :=
    TensorProduct.congr (e.restrictScalars k) (LinearEquiv.refl k J)
  let eSpec : MidSpect (k := k) Z J ≃ₗ[TraceE] MidSpect (k := k) Y J :=
    { eTensor.toAddEquiv with
      map_smul' := fun r z => (midSpectMap (B := B) e.toLinearMap).map_smul r z }
  exact (eSpec ≪≫ₗ midSpectRegularDualEquiv (k := k) (A := A) (B := B) (C := C)).toModuleIso

end BundledDual

end MidSpect

end TraceExterior

end Categorification
