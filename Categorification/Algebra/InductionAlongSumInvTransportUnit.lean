/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.InductionAlongSumInvTransport
import Categorification.Diagrams.KLR.MatEndModuleSumInvUnit
import Categorification.Algebra.InductionAlongTransportAdjunctionUnit

/-!
# Brundan's leftward cup survives transport along ring isomorphisms

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.14) and (1.18).
Let `Res_{φ₂} ⊣ Ind_{φ₂}` and `Res_{φ₂'} ⊣ Ind_{φ₂'}` be adjunctions whose units correspond under
`indResTransport`. If, on `M'`, an entry of the inverse of (1.8) is the unit (respectively a dotted
unit followed by minus the first entry of the inverse of (1.9) is the unit), then the same holds
on `M` for the transported inverse:

* `InductionAlong.sumInvTo_transport_g'_eq_unit`;
* `InductionAlong.sumInvFrom_transport_cup_eq_unit`.

For the transported adjunction `resIndAdjunctionTransport`, the hypothesis on the units holds
for every additive isomorphism `e` intertwining the actions along `a`
(`InductionAlong.indResTransport_resIndAdjunctionTransport_unit_of_addEquiv`).
-/

noncomputable section

namespace Categorification.InductionAlong

open CategoryTheory MulOpposite TwoRep

universe u

variable {A₀ A B A₀' A' B' : Type u} [Ring A₀] [Ring A] [Ring B] [Ring A₀'] [Ring A'] [Ring B']
  {φ₂ : A₀ →ₙ+* A} {φ₁ : A →ₙ+* B} {φ₂' : A₀' →ₙ+* A'} {φ₁' : A' →ₙ+* B'}
  (a₀ : A₀ ≃+* A₀') (a : A ≃+* A') (b : B ≃+* B')
  (h₂ : ∀ t, φ₂' (a₀ t) = a (φ₂ t)) (h₁ : ∀ t, φ₁' (a t) = b (φ₁ t))
  (M : ModuleCat.{u} A) (M' : ModuleCat.{u} A')
  (e : M ≃+ M') (he : ∀ (t : A) m, e (t • m) = a t • e m)
  {c : B} (hc : ∀ t, c * φ₁ (φ₂ t) = φ₁ (φ₂ t) * c) {c' : B'}
  (hc' : ∀ t, c' * φ₁' (φ₂' t) = φ₁' (φ₂' t) * c') (hcc : b c = c') {n : ℕ}
  (adj : resFunctor.{u, u} φ₂ ⊣ functor.{u, u} φ₂)
  (adj' : resFunctor.{u, u} φ₂' ⊣ functor.{u, u} φ₂')
  (hu : ∀ x : M, indResTransport a₀ a h₂ e he ((adj.unit.app M).hom x) =
    (adj'.unit.app M').hom (e x))

include hu in
/-- **The transported inverse of (1.8) keeps the unit** (Brundan, arXiv:1501.00350v1, (1.14)). -/
theorem sumInvTo_transport_g'_eq_unit {d : A} (hd : Intertwines φ₂ φ₂ d) {d' : A'}
    (hd' : Intertwines φ₂' φ₂' d') (hdd : a d = d')
    (S : SumInvTo (X := ModuleCat.of A' (Ind (Res φ₂' M') φ₂'))
      (Y := ModuleCat.of A' (Res φ₁' (Ind M' φ₁'))) (Z := M')
      (ModuleCat.ofHom (sigmaLin φ₂' φ₁' hc' M'))
      (fun m => ModuleCat.ofHom (counitMap (φ := φ₂') M' ∘ₗ (natMap hd' ^ m : Module.End _ _)))
      n) {m : ℕ} (hm : m < n) (hS : S.g' m = adj'.unit.app M') :
    (sumInvTo_transport a₀ a b h₂ h₁ M M' e he hc hc' hcc hd hd' hdd S).g' m =
      adj.unit.app M := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  apply (indResTransport a₀ a h₂ e he).injective
  refine Eq.trans ?_ (hu z).symm
  rw [← hS]
  unfold sumInvTo_transport
  erw [SumInvTo.transferAdd_g'_apply _ _ _ _ _ _ hm, AddEquiv.apply_symm_apply]
  rfl

include hu in
/-- **The transported inverse of (1.9) keeps Brundan's formula (1.18) for the unit**. -/
theorem sumInvFrom_transport_cup_eq_unit {d : B} (hd : Intertwines φ₁ φ₁ d) {d' : B'}
    (hd' : Intertwines φ₁' φ₁' d') (hdd : b d = d')
    (S : SumInvFrom (X := ModuleCat.of A' (Res φ₁' (Ind M' φ₁')))
      (Y := ModuleCat.of A' (Ind (Res φ₂' M') φ₂')) (Z := M')
      (ModuleCat.ofHom (sigmaLin φ₂' φ₁' hc' M'))
      (fun m => ModuleCat.ofHom (Res.map (natMap hd' ^ m : Module.End _ _) ∘ₗ
        unitMap (φ := φ₁') M')) n) (m : ℕ)
    (hS : ModuleCat.ofHom (Res.map (natMap hd' ^ m : Module.End _ _) ∘ₗ
        unitMap (φ := φ₁') M') ≫ (-S.f') = adj'.unit.app M') :
    ModuleCat.ofHom (Res.map (natMap hd ^ m : Module.End _ _) ∘ₗ unitMap (φ := φ₁) M) ≫
        (-(sumInvFrom_transport a₀ a b h₂ h₁ M M' e he hc hc' hcc hd hd' hdd S).f') =
      adj.unit.app M := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  apply (indResTransport a₀ a h₂ e he).injective
  refine Eq.trans ?_ ((congrArg (fun f => f.hom (e z)) hS).trans (hu z).symm)
  change indResTransport a₀ a h₂ e he
      (-((sumInvFrom_transport a₀ a b h₂ h₁ M M' e he hc hc' hcc hd hd' hdd S).f'.hom
        ((Res.map (natMap hd ^ m : Module.End _ _) ∘ₗ unitMap (φ := φ₁) M) z))) =
    -(S.f'.hom ((Res.map (natMap hd' ^ m : Module.End _ _) ∘ₗ unitMap (φ := φ₁') M') (e z)))
  rw [map_neg]
  unfold sumInvFrom_transport
  erw [SumInvFrom.transferAdd_f'_apply, AddEquiv.apply_symm_apply]
  congr 2
  change resIndTransport a b h₁ e he (Res.map (natMap hd ^ m : Module.End _ _)
      (unitMap M z)) = Res.map (natMap hd' ^ m : Module.End _ _) (unitMap M' (e z))
  rw [resIndTransport_resMap_natMap_pow a b h₁ M M' e he hd hd' hdd m,
    resIndTransport_unitMap]

omit [Ring B] [Ring B'] in
/-- `indResTransport_resIndAdjunctionTransport_unit` read through any additive isomorphism
`e : M ≃+ M'` that intertwines the actions along `a`. -/
theorem indResTransport_resIndAdjunctionTransport_unit_of_addEquiv
    (adj' : resFunctor.{u, u} φ₂' ⊣ functor.{u, u} φ₂') (x : M) :
    indResTransport a₀ a h₂ e he
        (((resIndAdjunctionTransport a₀ a h₂ adj').unit.app M).hom x) =
      (adj'.unit.app M').hom (e x) := by
  let ι : (ModuleCat.restrictScalars.{u} a.symm.toRingHom).obj M ⟶ M' :=
    ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} a.symm.toRingHom).obj M) (Y := M')
      { toFun := fun y => e ((restrictScalarsSymmAddEquiv.{u, u} a M).symm y)
        map_add' := fun y z => by rw [map_add, map_add]
        map_smul' := fun t y => by
          change e (a.symm t • (restrictScalarsSymmAddEquiv.{u, u} a M).symm y) =
            t • e ((restrictScalarsSymmAddEquiv.{u, u} a M).symm y)
          rw [he, RingEquiv.apply_symm_apply] }
  have hι : ∀ x : M, ι.hom (restrictScalarsSymmAddEquiv.{u, u} a M x) = e x := fun _ => rfl
  have key := indResTransport_resIndAdjunctionTransport_unit.{u, u} a₀ a h₂ adj' M x
  have nat := congrArg (fun f => f.hom (restrictScalarsSymmAddEquiv.{u, u} a M x))
    (adj'.unit.naturality ι)
  rw [← hι]
  refine Eq.trans ?_ nat.symm
  change _ = ((functor.{u, u} φ₂').map ((resFunctor.{u, u} φ₂').map ι)).hom
    ((adj'.unit.app _).hom (restrictScalarsSymmAddEquiv.{u, u} a M x))
  rw [← key]
  generalize ((resIndAdjunctionTransport a₀ a h₂ adj').unit.app M).hom x = w
  induction w using Ind.induction_on with
  | zero => erw [map_zero]
  | tmul z n =>
    change Ind.tmul _ _ = Ind.tmul _ _
    congr 1
  | add s t hs ht => erw [map_add, map_add, map_add, hs, ht]; rfl

/-- `sumInvTo_transport_g'_eq_unit` for the transported adjunction `resIndAdjunctionTransport`. -/
theorem sumInvTo_transport_g'_eq_unit_of_transport {d : A} (hd : Intertwines φ₂ φ₂ d) {d' : A'}
    (hd' : Intertwines φ₂' φ₂' d') (hdd : a d = d')
    (S : SumInvTo (X := ModuleCat.of A' (Ind (Res φ₂' M') φ₂'))
      (Y := ModuleCat.of A' (Res φ₁' (Ind M' φ₁'))) (Z := M')
      (ModuleCat.ofHom (sigmaLin φ₂' φ₁' hc' M'))
      (fun m => ModuleCat.ofHom (counitMap (φ := φ₂') M' ∘ₗ (natMap hd' ^ m : Module.End _ _)))
      n) {m : ℕ} (hm : m < n) (hS : S.g' m = adj'.unit.app M') :
    (sumInvTo_transport a₀ a b h₂ h₁ M M' e he hc hc' hcc hd hd' hdd S).g' m =
      (resIndAdjunctionTransport a₀ a h₂ adj').unit.app M :=
  sumInvTo_transport_g'_eq_unit a₀ a b h₂ h₁ M M' e he hc hc' hcc _ adj'
    (indResTransport_resIndAdjunctionTransport_unit_of_addEquiv a₀ a h₂ M M' e he adj')
    hd hd' hdd S hm hS

/-- `sumInvFrom_transport_cup_eq_unit` for the transported adjunction
`resIndAdjunctionTransport`. -/
theorem sumInvFrom_transport_cup_eq_unit_of_transport {d : B} (hd : Intertwines φ₁ φ₁ d)
    {d' : B'} (hd' : Intertwines φ₁' φ₁' d') (hdd : b d = d')
    (S : SumInvFrom (X := ModuleCat.of A' (Res φ₁' (Ind M' φ₁')))
      (Y := ModuleCat.of A' (Ind (Res φ₂' M') φ₂')) (Z := M')
      (ModuleCat.ofHom (sigmaLin φ₂' φ₁' hc' M'))
      (fun m => ModuleCat.ofHom (Res.map (natMap hd' ^ m : Module.End _ _) ∘ₗ
        unitMap (φ := φ₁') M')) n) (m : ℕ)
    (hS : ModuleCat.ofHom (Res.map (natMap hd' ^ m : Module.End _ _) ∘ₗ
        unitMap (φ := φ₁') M') ≫ (-S.f') = adj'.unit.app M') :
    ModuleCat.ofHom (Res.map (natMap hd ^ m : Module.End _ _) ∘ₗ unitMap (φ := φ₁) M) ≫
        (-(sumInvFrom_transport a₀ a b h₂ h₁ M M' e he hc hc' hcc hd hd' hdd S).f') =
      (resIndAdjunctionTransport a₀ a h₂ adj').unit.app M :=
  sumInvFrom_transport_cup_eq_unit a₀ a b h₂ h₁ M M' e he hc hc' hcc _ adj'
    (indResTransport_resIndAdjunctionTransport_unit_of_addEquiv a₀ a h₂ M M' e he adj')
    hd hd' hdd S m hS

end Categorification.InductionAlong
