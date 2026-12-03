/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CompactModules
import Categorification.Algebra.ExtTorVanishing
import DG.Compact.Thick
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Transport of the two spectator generations

In the trace argument of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the two grouped
spectator inputs can be generated independently by proper standard stalks. The exterior
tensor products with the fixed middle factor and the subsequent standardization are
used as exact functors in one spectator at a time. The ordinary comparisons on pairs
of generators suffice to transport the two thick closures to the derived category
in which the trace is tested.

For the Webster application, fix the middle module and take the two ordinary functors
given by exterior tensoring in the left and right grouped spectator, respectively,
over the three-block algebra. Both functors evaluate to the same ordered exterior
tensor on an ordinary pair. To check the resulting generator, identify each proper
standard with a singleton stage and use `plusOuterTensorIso` to insert the middle
module. This gives a test object in the derived category of the three-block algebra,
where the right orthogonal to all shifts of the negative trace truncation is thick.
For the corresponding test over the full algebra, apply `plusStandardFunctor` to the
ordinary comparison. The transport theorem takes the generator checks as inputs.
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated ZeroObject DG DG.DegreeZero
open scoped DG.DegreeZero

private theorem mem_of_thickClosure_map_obj
    {C D : Type*} [Category C] [Category D] [HasZeroObject C] [HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {S : ObjectProperty C} {P : ObjectProperty D} (hP : IsThick P)
    (hS : ∀ X, S X → P (F.obj X)) {X : C} (hX : ThickClosure S X) : P (F.obj X) :=
  thickClosure_le (P := fun X => P (F.obj X))
    { zero := hP.of_isZero (F.map_isZero (isZero_zero C))
      shift := fun X n h => hP.of_iso ((F.commShiftIso n).app X) (hP.shift _ n h)
      ext₂ := fun T hT h₁ h₃ => hP.ext₂ _ (F.map_distinguished T hT) h₁ h₃
      retract := fun e h => hP.retract (e.map F) h }
    hS X hX

universe w

variable {A B C : Type} [Ring A] [Ring B] [Ring C]
  [DG.HasDerivedCategory.{0, 0} A] [DG.HasDerivedCategory.{0, 0} B]
  [_root_.HasDerivedCategory.{w} (ModuleCat.{0} A)]
  [_root_.HasDerivedCategory.{w} (ModuleCat.{0} B)]
  [_root_.HasDerivedCategory.{w} (ModuleCat.{0} C)]

local notation "stalk" => _root_.DerivedCategory.singleFunctor (ModuleCat C) 0

private theorem mem_exactFunctor_stalk_of_thickClosure
    (F : ModuleCat.{0} A ⥤ ModuleCat.{0} C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {ι : Type*} (S : ι → ModuleCat.{0} A)
    {P : ObjectProperty (_root_.DerivedCategory (ModuleCat.{0} C))} (hP : IsThick P)
    (hS : ∀ i, P ((stalk).obj (F.obj (S i)))) {X : ModuleCat.{0} A}
    (hX : ThickClosure (fun Y => ∃ i, moduleObj (S i) = Y) (moduleObj X)) :
    P ((stalk).obj (F.obj X)) := by
  let T := derivedComparison A ⋙ F.mapDerivedCategory
  let e (M : ModuleCat.{0} A) : T.obj (moduleObj M) ≅ (stalk).obj (F.obj M) :=
    F.mapDerivedCategory.mapIso (derivedComparisonDegreeZeroIso M) ≪≫
      (F.mapDerivedCategorySingleFunctor 0).app M
  apply hP.of_iso (e X).symm
  apply mem_of_thickClosure_map_obj T hP _ hX
  rintro _ ⟨i, rfl⟩
  exact hP.of_iso (e (S i)) (hS i)

/-- To transport the two grouped spectators in Webster v3, Lemma 7.19, it suffices to
check an ordinary pair of proper standards. The exact functors implement exterior
tensoring with the other spectator and the fixed middle module. One may include the
same additional exact standardization in both functors. Their outputs are compared
as ordinary modules before applying the degree-zero stalk functor. -/
theorem mem_spectatorStalk_of_thickClosure
    (F : ModuleCat.{0} B → ModuleCat.{0} A ⥤ ModuleCat.{0} C)
    (G : ModuleCat.{0} A → ModuleCat.{0} B ⥤ ModuleCat.{0} C)
    [∀ Y, (F Y).Additive] [∀ Y, PreservesFiniteLimits (F Y)]
    [∀ Y, PreservesFiniteColimits (F Y)]
    [∀ X, (G X).Additive] [∀ X, PreservesFiniteLimits (G X)]
    [∀ X, PreservesFiniteColimits (G X)]
    (e : ∀ X Y, (F Y).obj X ≅ (G X).obj Y)
    {ι κ : Type*} (S : ι → ModuleCat.{0} A) (U : κ → ModuleCat.{0} B)
    {P : ObjectProperty (_root_.DerivedCategory (ModuleCat.{0} C))} (hP : IsThick P)
    (hSU : ∀ i j, P ((stalk).obj ((F (U j)).obj (S i))))
    {X : ModuleCat.{0} A} {Y : ModuleCat.{0} B}
    (hX : ThickClosure (fun V => ∃ i, moduleObj (S i) = V) (moduleObj X))
    (hY : ThickClosure (fun V => ∃ j, moduleObj (U j) = V) (moduleObj Y)) :
    P ((stalk).obj ((F Y).obj X)) := by
  apply mem_exactFunctor_stalk_of_thickClosure (F Y) S hP _ hX
  intro i
  apply hP.of_iso ((stalk).mapIso (e (S i) Y))
  apply mem_exactFunctor_stalk_of_thickClosure (G (S i)) U hP _ hY
  intro j
  exact hP.of_iso ((stalk).mapIso (e (S i) (U j)).symm) (hSU i j)

end Categorification.TensorProductCategorification
