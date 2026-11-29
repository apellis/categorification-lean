/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CyclotomicCartanMap
import Categorification.TensorProductCategorification.PowerCyclotomicFiniteAction
import Categorification.TensorProductCategorification.AbelianK0

/-!
# The Grothendieck group of the cyclotomic categorical action

For a categorical action `A`, `actionK0 A = ⨁_μ G₀(A_μ)` is the direct sum of the Grothendieck
groups of its weight spaces, with the maps `actionK0E`, `actionK0F` induced by the exact
functors `E_i`, `F_i` (for the associated graded action of a tensor product categorification
these are `TPCData.GrK0`, `TPCData.grK0E` and `TPCData.grK0F`).

For the cyclotomic action on finitely generated modules (`cyclotomicFiniteAction`), with
linearly independent simple roots, each weight space has at most one block: the weight space
of `Σ_{i ∈ ν} i_X - Λ` is equivalent to finitely generated `R^Λ(ν)`-modules
(`blockEquiv`). Composing the cyclotomic Cartan map with these equivalences gives a map
`cycToAction : K₀(R^Λ) → actionK0` from the graded projective Grothendieck group of
Kang–Kashiwara (arXiv:1102.4677v4, §6), which sends graded induction to `E_i` and normalized
graded restriction to `F_i` (`cycToAction_lower`, `cycToAction_raise`).
-/

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory CategoryTheory.Limits Categorification.Graded KLR KLR.CycKLR
  KLR.CyclotomicAction QuantumGroup QuantumGroup.UDot
open scoped Classical

universe w v u u₁

/-! ### The Grothendieck group of a categorical action -/

section ActionK0

variable {I : Type*} {Cd : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  {k : Type w} [Field k] {RD : WeightDatum Cd X Y} {Q : I → I → MvPolynomial (Fin 2) k}
  (A : CategoricalAction.{w, v, u} k RD Q)

/-- The Grothendieck group `⨁_μ G₀(A_μ)` of a categorical action. -/
abbrev actionK0 : Type _ :=
  DirectSum X fun μ =>
    letI := (A.isAbelian μ).abelian
    AbelianK0 (A.fam.obj μ)

/-- The class of `E_i` on `actionK0 A`. -/
def actionK0E (a : I) : actionK0 A →+ actionK0 A :=
  DirectSum.toAddMonoid fun μ =>
    letI := (A.isAbelian μ).abelian
    letI := (A.isAbelian (μ + RD.iX a)).abelian
    haveI := A.preservesFiniteLimits_E a (rfl : μ + RD.iX a = _)
    haveI := A.preservesFiniteColimits_E a (rfl : μ + RD.iX a = _)
    (DirectSum.of (fun μ => letI := (A.isAbelian μ).abelian
      AbelianK0 (A.fam.obj μ)) (μ + RD.iX a)).comp
      (AbelianK0.map (A.fam.E a rfl).obj)

/-- The class of `F_i` on `actionK0 A`. -/
def actionK0F (a : I) : actionK0 A →+ actionK0 A :=
  DirectSum.toAddMonoid fun μ =>
    letI := (A.isAbelian μ).abelian
    letI := (A.isAbelian (μ - RD.iX a)).abelian
    haveI := A.preservesFiniteLimits_F a (sub_add_cancel μ (RD.iX a))
    haveI := A.preservesFiniteColimits_F a (sub_add_cancel μ (RD.iX a))
    (DirectSum.of (fun μ => letI := (A.isAbelian μ).abelian
      AbelianK0 (A.fam.obj μ)) (μ - RD.iX a)).comp
      (AbelianK0.map (A.fam.F a (sub_add_cancel μ (RD.iX a))).obj)

end ActionK0

/-! ### Weight spaces of the cyclotomic action -/

section Cyclotomic

variable {I k : Type} [DecidableEq I] [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : WeightDatum C X Y) (Λ : X) [Fact (LinearIndependent ℤ RD.iX)] (Λ₀ : I → ℕ)
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hΛ : ∀ i, (((Polynomial.X : Polynomial k) ^ Λ₀ i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  [∀ ν : Multiset I, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)]

local notation "aΛ" => (fun j => (Polynomial.X : Polynomial k) ^ Λ₀ j)
local notation "Act" => cyclotomicFiniteAction RD Λ hQ hlead
  (fun _ => Polynomial.monic_X_pow _) hΛ hdeg

/-- **A cyclotomic weight space with a block `δ`** is finitely generated `R^Λ(δ)`-modules: with
linearly independent simple roots `δ` is its only block. -/
def blockEquiv (y : X) (δ : WeightBlocks RD Λ y) :
    (Act).fam.obj y ≌ FGModuleCat (CycKLR k Q aΛ δ.1) :=
  blockwiseFiniteEquivalence δ fun β : WeightBlocks RD Λ y => CycKLR k Q aΛ β.1

/-- The class in `actionK0` of a finitely generated `R^Λ(δ)`-module, for a block `δ` of
weight `y`. -/
def blockClass (y : X) (δ : WeightBlocks RD Λ y) :
    AbelianK0 (FGModuleCat (CycKLR k Q aΛ δ.1)) →+ actionK0 (Act) :=
  letI := ((Act).isAbelian y).abelian
  (DirectSum.of (fun μ => letI := ((Act).isAbelian μ).abelian
    AbelianK0 ((Act).fam.obj μ)) y).comp
    (AbelianK0.mapEquivOfEquivalence (blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg y δ)).symm.toAddMonoidHom

/-- `blockClass` depends only on the block, not on how its weight is written. -/
theorem blockClass_congr {y y' : X} (h : y = y') (δ : WeightBlocks RD Λ y)
    (x : AbelianK0 (FGModuleCat (CycKLR k Q aΛ δ.1))) :
    blockClass RD Λ Λ₀ hQ hlead hΛ hdeg y δ x =
      blockClass RD Λ Λ₀ hQ hlead hΛ hdeg y' ⟨δ.1, δ.2.trans h⟩ x := by
  subst h
  rfl

/-- `blockClass` of a module `M` is the class of an object of the weight space whose block is
isomorphic to `M`. -/
theorem blockClass_of_iso (y : X) (δ : WeightBlocks RD Λ y)
    (N : (Act).fam.obj y) (M : FGModuleCat (CycKLR k Q aΛ δ.1))
    (e : (blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg y δ).functor.obj N ≅ M) :
    blockClass RD Λ Λ₀ hQ hlead hΛ hdeg y δ (AbelianK0.of M) =
      letI := ((Act).isAbelian y).abelian
      DirectSum.of (fun μ => letI := ((Act).isAbelian μ).abelian
        AbelianK0 ((Act).fam.obj μ)) y (AbelianK0.of N) := by
  let _ := ((Act).isAbelian y).abelian
  rw [blockClass, AddMonoidHom.comp_apply]
  congr 1
  apply (AbelianK0.mapEquivOfEquivalence (blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg y δ)).injective
  rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply,
    AbelianK0.mapEquivOfEquivalence_of]
  exact (AbelianK0.of_eq_of_iso e).symm

/-- `blockClass` of a module `M` is the class of the corresponding object of the weight
space. -/
theorem blockClass_of (y : X) (δ : WeightBlocks RD Λ y)
    (M : FGModuleCat (CycKLR k Q aΛ δ.1)) :
    blockClass RD Λ Λ₀ hQ hlead hΛ hdeg y δ (AbelianK0.of M) =
      letI := ((Act).isAbelian y).abelian
      DirectSum.of (fun μ => letI := ((Act).isAbelian μ).abelian
        AbelianK0 ((Act).fam.obj μ)) y
        (AbelianK0.of ((blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg y δ).inverse.obj M)) :=
  blockClass_of_iso RD Λ Λ₀ hQ hlead hΛ hdeg y δ _ M
    ((blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg y δ).counitIso.app M)

/-- **The cyclotomic `K₀` in the Grothendieck group of the action**: the class of a graded
projective `R^Λ(ν)`-module, with its grading forgotten, in the weight space of `ν`. -/
def cycToAction (G : GradingDatum Q) : projectiveK0 G Λ₀ →+ actionK0 (Act) :=
  DirectSum.toAddMonoid fun ν =>
    (blockClass RD Λ Λ₀ hQ hlead hΛ hdeg (blockWeight RD Λ ν) ⟨ν, rfl⟩).comp
      (cycCartanMap G Λ₀ ν)

theorem cycToAction_lof (G : GradingDatum Q) (ν : Multiset I) (x : K0 (grade G Λ₀ ν)) :
    cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G (DirectSum.lof (LaurentPolynomial ℤ) _ _ ν x) =
      blockClass RD Λ Λ₀ hQ hlead hΛ hdeg (blockWeight RD Λ ν) ⟨ν, rfl⟩
        (cycCartanMap G Λ₀ ν x) := by
  rw [DirectSum.lof_eq_of, cycToAction, DirectSum.toAddMonoid_of]
  rfl

variable (i : I)

local notation "Si" => (Singleton.singleton i : Multiset I)

/-- The block `{i} + ν` of weight `wt(ν) + i_X`. -/
abbrev succBlock (ν : Multiset I) : WeightBlocks RD Λ (blockWeight RD Λ ν + RD.iX i) :=
  ⟨Si + ν, blockWeight_cons RD Λ i ν⟩

instance (ν : Multiset I) :
    Unique {β : WeightBlocks RD Λ (blockWeight RD Λ ν) //
      blockSucc RD Λ i rfl β = succBlock RD Λ i ν} :=
  uniqueOfSubsingleton ⟨⟨ν, rfl⟩, rfl⟩

/-- **`E_i` on a single block is cyclotomic induction**: for a graded projective `P` over
`R^Λ(ν)`, the block `{i} + ν` of `E_i P` is `Ind P` (`ind_obj_iso`). -/
def blockE_iso (G : GradingDatum Q) (ν : Multiset I) (P : GProj (grade G Λ₀ ν)) :
    (blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg _ (succBlock RD Λ i ν)).functor.obj
        (((Act).fam.E i rfl).obj.obj
          ((blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg _ ⟨ν, rfl⟩).inverse.obj
            (fgOf (CycKLR k Q aΛ ν) P.carrier))) ≅
      fgOf (CycKLR k Q aΛ (Si + ν)) (gradedIndProj G Λ₀ i ν P).carrier :=
  ObjectProperty.isoMk _
    (biproductUniqueIso _ ≪≫
      (ind Q aΛ i (rfl : Si + ν = Si + ν)).mapIso ((ObjectProperty.ι _).mapIso
        ((blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg _ ⟨ν, rfl⟩).counitIso.app
          (fgOf (CycKLR k Q aΛ ν) P.carrier))) ≪≫
      ind_obj_iso G Λ₀ i ν P)

/-- The block `β` of weight `wt({i} + β) - i_X`. -/
abbrev predBlock (β : Multiset I) :
    WeightBlocks RD Λ (blockWeight RD Λ (Si + β) - RD.iX i) :=
  ⟨β, by rw [blockWeight_cons, add_sub_cancel_right]⟩

/-- **`F_i` on a single block is cyclotomic restriction**: for a graded projective `P` over
`R^Λ({i} + β)`, the block `β` of `F_i P` is `e(β, i) P` (`res_obj_iso`). -/
def blockF_iso (G : GradingDatum Q) (β : Multiset I) (P : GProj (grade G Λ₀ (Si + β))) :
    (blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg _ (predBlock RD Λ i β)).functor.obj
        (((Act).fam.F i (sub_add_cancel _ _)).obj.obj
          ((blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg _ ⟨Si + β, rfl⟩).inverse.obj
            (fgOf (CycKLR k Q aΛ (Si + β)) P.carrier))) ≅
      fgOf (CycKLR k Q aΛ β) (gradedResProj G Λ₀ i β hQ hlead P).carrier :=
  ObjectProperty.isoMk _
    ((res Q aΛ i (rfl : Si + β = Si + β)).mapIso ((ObjectProperty.ι _).mapIso
        ((blockEquiv RD Λ Λ₀ hQ hlead hΛ hdeg _ ⟨Si + β, rfl⟩).counitIso.app
          (fgOf (CycKLR k Q aΛ (Si + β)) P.carrier))) ≪≫
      res_obj_iso G Λ₀ i β hQ hlead P)

/-- **Graded induction acts as `E_i`**: `cycToAction` intertwines Kang–Kashiwara's lowering
operator (graded induction, arXiv:1102.4677v4, §6) with the class of `E_i` on the
Grothendieck group of the cyclotomic action. -/
theorem cycToAction_lower (G : GradingDatum Q) (z : projectiveK0 G Λ₀) :
    cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G (lower G Λ₀ i z) =
      actionK0E (Act) i (cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of ν x =>
    rw [← DirectSum.lof_eq_of (LaurentPolynomial ℤ)]
    induction x using K0.induction_on with
    | of P =>
      let _ := ((Act).isAbelian (blockWeight RD Λ ν)).abelian
      let _ := ((Act).isAbelian (blockWeight RD Λ ν + RD.iX i)).abelian
      rw [lower_lof, cycToAction_lof, cycToAction_lof, cycCartanMap_indK0_of, cycCartanMap_of,
        blockClass_congr RD Λ Λ₀ hQ hlead hΛ hdeg (blockWeight_cons RD Λ i ν),
        blockClass_of_iso RD Λ Λ₀ hQ hlead hΛ hdeg _ _ _ _
          (blockE_iso RD Λ Λ₀ hQ hlead hΛ hdeg i G ν P),
        blockClass_of, actionK0E, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
        AbelianK0.map_of]
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | neg x hx => simp only [map_neg, hx]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

omit [Fact (LinearIndependent ℤ RD.iX)]
  [∀ ν : Multiset I, Module.Finite k (CycKLR k Q (fun j => Polynomial.X ^ Λ₀ j) ν)] in
/-- **A weight with no block has zero Grothendieck group**: its weight space is the product of
the empty family. -/
theorem eq_zero_of_isEmpty {x : X} (h : IsEmpty (WeightBlocks RD Λ x))
    (w : letI := ((Act).isAbelian x).abelian; AbelianK0 ((Act).fam.obj x)) : w = 0 := by
  let _ := ((Act).isAbelian x).abelian
  obtain ⟨w, rfl⟩ := AbelianK0.mk_surjective w
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact map_zero _
  | of M =>
    exact AbelianK0.of_zero (IsZero.of_full_of_faithful_of_isZero
      (D := ∀ β : WeightBlocks RD Λ x, ModuleCat.{0} (CycKLR k Q aΛ β.1))
      (ObjectProperty.ι (cycFinite Q aΛ RD Λ x)) M (isZero_pi_of_isEmpty M.obj))
  | neg M hM => rw [map_neg, hM, neg_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

omit [DecidableEq I] in
theorem isEmpty_weightBlocks_sub {ν : Multiset I} (hi : i ∉ ν) :
    IsEmpty (WeightBlocks RD Λ (blockWeight RD Λ ν - RD.iX i)) := by
  refine ⟨fun b => hi ?_⟩
  have h : {i} + b.1 = ν := congrArg Subtype.val
    (Subsingleton.elim (blockSucc RD Λ i (sub_add_cancel _ _) b) ⟨ν, rfl⟩)
  rw [← h]
  exact Multiset.mem_add.2 (Or.inl (Multiset.mem_singleton_self i))

/-- **Normalized graded restriction acts as `F_i`**: `cycToAction` intertwines
Kang–Kashiwara's raising operator (arXiv:1102.4677v4, §6) with the class of `F_i` on the
Grothendieck group of the cyclotomic action. -/
theorem cycToAction_raise (G : GradingDatum Q) (z : projectiveK0 G Λ₀) :
    cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G (raise G Λ₀ i hQ hlead C z) =
      actionK0F (Act) i (cycToAction RD Λ Λ₀ hQ hlead hΛ hdeg G z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of ν x =>
    rw [← DirectSum.lof_eq_of (LaurentPolynomial ℤ)]
    by_cases hi : i ∈ ν
    · obtain ⟨β, rfl⟩ : ∃ β, ν = Si + β :=
        ⟨ν.erase i, ((Multiset.singleton_add i _).trans (Multiset.cons_erase hi)).symm⟩
      induction x using K0.induction_on with
      | of P =>
        let _ := ((Act).isAbelian (blockWeight RD Λ (Si + β))).abelian
        let _ := ((Act).isAbelian (blockWeight RD Λ (Si + β) - RD.iX i)).abelian
        rw [raise_lof, cycToAction_lof, cycToAction_lof, cycCartanMap_raiseK0_of,
          cycCartanMap_of,
          blockClass_congr RD Λ Λ₀ hQ hlead hΛ hdeg
            (show blockWeight RD Λ β = blockWeight RD Λ (Si + β) - RD.iX i by
              rw [blockWeight_cons, add_sub_cancel_right]),
          blockClass_of_iso RD Λ Λ₀ hQ hlead hΛ hdeg _ _ _ _
            (blockF_iso RD Λ Λ₀ hQ hlead hΛ hdeg i G β P),
          blockClass_of, actionK0F, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
          AbelianK0.map_of]
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | neg x hx => simp only [map_neg, hx]
    · let _ := ((Act).isAbelian (blockWeight RD Λ ν)).abelian
      let _ := ((Act).isAbelian (blockWeight RD Λ ν - RD.iX i)).abelian
      have hz : ∀ w, DirectSum.of (fun μ => letI := ((Act).isAbelian μ).abelian
          AbelianK0 ((Act).fam.obj μ)) (blockWeight RD Λ ν - RD.iX i) w = 0 := fun w => by
        rw [eq_zero_of_isEmpty RD Λ Λ₀ hQ hlead hΛ hdeg (isEmpty_weightBlocks_sub RD Λ i hi) w,
          map_zero]
      rw [raise_lof_of_notMem _ _ _ _ _ _ ν hi, map_zero, cycToAction_lof]
      generalize cycCartanMap G Λ₀ ν x = w
      rw [blockClass, AddMonoidHom.comp_apply, actionK0F, DirectSum.toAddMonoid_of,
        AddMonoidHom.comp_apply, hz]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

end Cyclotomic

end Categorification.TensorProductCategorification
