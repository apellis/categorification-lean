/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedKernelShift
import Categorification.Algebra.DerivedRightTensorInjective
import DG.Module.TensorProductOverExact

/-!
# Ordinary tensor filtrations from vanishing of `Tor₁`

If the first derived tensor vanishes on each layer of an ordinary module filtration,
tensoring with the coefficient gives a filtration by the ordinary tensors of the layers.
The same test applied to the quotient of an inclusion identifies the tensor of the
submodule with its image.
-/

open CategoryTheory CategoryTheory.Limits DG DG.DerivedCategory MulOpposite
open scoped DG.DegreeZero

noncomputable section

namespace Categorification

universe w u

variable {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M] [Module A M]
  [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- The ordinary tensor map in the second factor, linear for the left action on the
coefficient. -/
def ordinaryTensorMap {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module B X] [Module B Y]
    (f : X →ₗ[B] Y) : TensorProductOver B M X →ₗ[A] TensorProductOver B M Y where
  __ := TensorProductOver.map LinearMap.id f
  map_smul' c x := by
    have h : (TensorProductOver.map LinearMap.id f).comp
        (DistribSMul.toAddMonoidHom (TensorProductOver B M X) c) =
      (DistribSMul.toAddMonoidHom (TensorProductOver B M Y) c).comp
        (TensorProductOver.map LinearMap.id f) :=
      TensorProductOver.addHom_ext fun _ _ => rfl
    exact DFunLike.congr_fun h x

private theorem ordinaryTensorMap_surjective {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module B X] [Module B Y]
    (f : X →ₗ[B] Y) (hf : Function.Surjective f) :
    Function.Surjective (ordinaryTensorMap (A := A) (M := M) f) := by
  intro z
  induction z using TensorProductOver.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x z =>
    obtain ⟨y, rfl⟩ := hf z
    exact ⟨TensorProductOver.tmul B x y, rfl⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

private def ordinaryTensorEquiv {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module B X] [Module B Y]
    (e : X ≃ₗ[B] Y) : TensorProductOver B M X ≃ₗ[A] TensorProductOver B M Y :=
  LinearEquiv.ofLinearMap (ordinaryTensorMap e.toLinearMap) (ordinaryTensorMap e.symm.toLinearMap)
    (by
      apply LinearMap.toAddMonoidHom_injective
      exact TensorProductOver.addHom_ext fun m y => by
        change TensorProductOver.tmul B m (e (e.symm y)) = TensorProductOver.tmul B m y
        rw [e.apply_symm_apply])
    (by
      apply LinearMap.toAddMonoidHom_injective
      exact TensorProductOver.addHom_ext fun m x => by
        change TensorProductOver.tmul B m (e.symm (e x)) = TensorProductOver.tmul B m x
        rw [e.symm_apply_apply])

variable [HasDerivedCategory.{w, u} A] [HasDerivedCategory.{w, u} B]

/-- Vanishing of `Tor₁` on the quotient in a short exact sequence gives injectivity
of the corresponding ordinary tensor map. -/
theorem ordinaryTensorMap_injective_of_torOne
    {X Y Z : ModuleCat.{u} B} (f : X →ₗ[B] Y) (g : Y →ₗ[B] Z)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hZ : IsZero ((homologyFunctor ℤ (-1)).obj ((derivedTensor A B M).obj
      (Q.obj ((degreeZeroModuleFunctor B).obj Z))))) :
    Function.Injective (ordinaryTensorMap (A := A) (M := M) f) := by
  have hz : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0 := by
    ext x
    exact hfg.apply_apply_eq_zero x
  let S : ShortComplex (ModuleCat.{u} B) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) hz
  have hS : S.ShortExact := by
    let : Mono S.f := (ModuleCat.mono_iff_injective _).mpr hf
    let : Epi S.g := (ModuleCat.epi_iff_surjective _).mpr hg
    exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hfg⟩
  have hm := mono_homology_kernel_of_shortExact ℤ (derivedTensor A B M)
    (S.map (degreeZeroModuleFunctor B)) (degreeZeroModuleFunctor_shortExact S hS) hZ
  exact injective_of_mono_derivedTensorHomologyQ (A := A) (B := B) (M := M)
    ((degreeZeroModuleFunctor B).map (ModuleCat.ofHom f))
    (TensorProductOver.map LinearMap.id f) (fun _ _ => rfl) hm

/-- An ordinary tensor product inherits a finite filtration when `Tor₁` vanishes on all
its layers. Its subquotients are the ordinary tensors of the original layers. -/
theorem ModuleFiltration.HasFiltration.ordinaryTensor {ι : Type*}
    {L : ι → ModuleCat.{u} B} {n : List ι} {Y : ModuleCat.{u} B}
    (h : ModuleFiltration.HasFiltration L n Y)
    (hL : ∀ c ∈ n, IsZero ((homologyFunctor ℤ (-1)).obj ((derivedTensor A B M).obj
      (Q.obj ((degreeZeroModuleFunctor B).obj (L c)))))) :
    ModuleFiltration.HasFiltration (fun c => ModuleCat.of A (TensorProductOver B M (L c))) n
      (ModuleCat.of A (TensorProductOver B M Y)) := by
  let F := degreeZeroModuleFunctor B ⋙ Q ⋙ derivedTensor A B M ⋙ homologyFunctor ℤ (-1)
  induction h with
  | @zero Y hY =>
    let : Subsingleton Y := hY
    have hz (z : TensorProductOver B M Y) : z = 0 := by
      induction z using TensorProductOver.induction_on with
      | zero => rfl
      | tmul m y => rw [Subsingleton.elim y 0, TensorProductOver.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact .zero ⟨fun x y => (hz x).trans (hz y).symm⟩
  | @cons X Y Z f g n c hf hfg hg _ he ih =>
    obtain ⟨e⟩ := he
    have hZ : IsZero (F.obj Z) := (hL c List.mem_cons_self).of_iso (F.mapIso e.toModuleIso)
    exact .cons (X := ModuleCat.of A (TensorProductOver B M X))
      (Z := ModuleCat.of A (TensorProductOver B M Z)) (ordinaryTensorMap f) (ordinaryTensorMap g) n c
      (ordinaryTensorMap_injective_of_torOne f g hf hfg hg hZ)
      (TensorProductOver.exact_map_id_of_surjective (M := M) f g hfg hg)
      (ordinaryTensorMap_surjective g hg) (ih fun d hd => hL d (List.mem_cons_of_mem _ hd))
      ⟨ordinaryTensorEquiv e⟩

/-- If both the layers of a kernel and the quotient have zero `Tor₁`, the image kernel
after ordinary tensoring inherits the tensor filtration of the kernel. -/
theorem ModuleFiltration.HasFiltration.ordinaryTensorKer {ι : Type*}
    {L : ι → ModuleCat.{u} B} {n : List ι} {X Y Z : ModuleCat.{u} B}
    (h : ModuleFiltration.HasFiltration L n X)
    (f : X →ₗ[B] Y) (g : Y →ₗ[B] Z)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hL : ∀ c ∈ n, IsZero ((homologyFunctor ℤ (-1)).obj ((derivedTensor A B M).obj
      (Q.obj ((degreeZeroModuleFunctor B).obj (L c))))))
    (hZ : IsZero ((homologyFunctor ℤ (-1)).obj ((derivedTensor A B M).obj
      (Q.obj ((degreeZeroModuleFunctor B).obj Z))))) :
    ModuleFiltration.HasFiltration (fun c => ModuleCat.of A (TensorProductOver B M (L c))) n
      (ModuleCat.of A (LinearMap.ker (ordinaryTensorMap (A := A) (M := M) g))) := by
  have hi := ordinaryTensorMap_injective_of_torOne f g hf hfg hg hZ
  have he : Function.Exact (ordinaryTensorMap (A := A) (M := M) f)
      (ordinaryTensorMap (A := A) (M := M) g) :=
    TensorProductOver.exact_map_id_of_surjective f g hfg hg
  have hker := LinearMap.exact_iff.1 he
  exact (h.ordinaryTensor hL).of_equiv
    ((LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ hker.symm))

end Categorification
