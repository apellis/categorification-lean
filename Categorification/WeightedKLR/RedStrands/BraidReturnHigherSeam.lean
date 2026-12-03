/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlockPartialStandardTensor

/-!
# Higher intermediate cuts at the return braid

Webster v3, §7.3, proof of Lemma 7.19. A return crossing through a higher
intermediate loading gives zero after tensoring with the first-cut quotient.
The calculation uses the action of the full intermediate corner and preserves
the two separate braid factors of the tensor presentation.
-/

noncomputable section

namespace Categorification.Stendhal.BraidedStendhalAlgebra

open KLR MulOpposite DG CornerEndomorphism

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type*} [CommRing k] {ℓ : ℕ} {ν : Multiset I}
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
    (t : KLR.Seq (stendhalWeight ℓ ν)) (a b : Fin ℓ) (κ : List (Fin ℓ))

local notation "V" => ViolQuotient k Q Λ ν
local notation "mk" => violMk k Q Λ ν
local notation:max "E" κ:arg => mk (redProj k Q Λ ν κ)
local notation "U" => IsIdempotentElem.Corner (isIdempotentElem_violMk_redProj k Q Λ ν κ)
local notation "J" => blockUpperIdeal k Q Λ ν a b (adjacentBlockRoot a b t)
local notation "Rev" => OpBimodule U (braidingBimodule k Q Λ ν κ (redWord t))
local notation "CutQuot" => BraidCutQuotient Q Λ t a b κ
private abbrev returnDiagramValue (v : Rev) : V :=
  (show braidingBimodule k Q Λ ν κ (redWord t) from v).1

local notation "RV" => returnDiagramValue Q Λ t κ

/-- Cut an ambient diagram to the coefficient of the ordinary return braid. -/
private def returnCornerCut : V →+ Rev where
  toFun z := (⟨E κ * z * E (redWord t), mem_cornerBimodule.2
    ⟨by rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_violMk_redProj k Q Λ ν _).eq],
      by rw [mul_assoc, (isIdempotentElem_violMk_redProj k Q Λ ν _).eq]⟩⟩ :
    braidingBimodule k Q Λ ν κ (redWord t))
  map_zero' := Subtype.ext (by
    change E κ * 0 * E (redWord t) = 0
    rw [mul_zero, zero_mul])
  map_add' z w := Subtype.ext (by
    change E κ * (z + w) * E (redWord t) = E κ * z * E (redWord t) + E κ * w * E (redWord t)
    rw [mul_add, add_mul])

/-- A return diagram through a strictly higher intermediate loading gives zero in the
returned first-cut quotient. The intermediate corner element through that loading is
slid across the tensor seam and acts by zero on the first-cut quotient. This is the
higher-cut relation at the return seam in Webster v3, proof of Lemma 7.19. -/
theorem returnBraidCut_tmul_eq_zero_of_mem_blockUpper
    (v : Rev) (hv : RV v ∈ J κ) (x : CutQuot) :
    TensorProductOver.tmul Uᵐᵒᵖ v x = 0 := by
  let cut := returnCornerCut Q Λ t κ
  obtain ⟨y, rfl⟩ := braidCutMk_surjective Q Λ t a b κ x
  let X := braidCutMk Q Λ t a b κ y
  have step (z : V) (hz : z ∈ J κ) :
      ∀ d w, TensorProductOver.tmul Uᵐᵒᵖ (cut (d * z * w)) X = 0 := by
    induction hz using TwoSidedIdeal.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, hgt, rfl⟩ := hz
      intro d w
      let e := mk (ofKLR k Q Λ ν (KLRAlgebra.e u))
      have her : e * E κ = e := by
        change mk (ofKLR k Q Λ ν (KLRAlgebra.e u)) * E κ = _
        rw [← map_mul, e_mul_redProj, ite_eq_left hu]
      let c : U := ⟨E κ * d * e, (Subsemigroup.mem_corner_iff
        (isIdempotentElem_violMk_redProj k Q Λ ν κ)).2
        ⟨by rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_violMk_redProj k Q Λ ν κ).eq],
          by rw [mul_assoc, her]⟩⟩
      have he : e ∈ J κ := TwoSidedIdeal.subset_span ⟨u, hu, hgt, rfl⟩
      have hc : c.1 ∈ J κ := TwoSidedIdeal.mul_mem_left _ (E κ * d) _ he
      have hx : op c • X = 0 := by
        change op c • braidCutMk Q Λ t a b κ y = 0
        rw [← map_smul]
        apply (Submodule.Quotient.mk_eq_zero _).2
        change y.1 * c.1 ∈ J κ
        exact TwoSidedIdeal.mul_mem_left _ _ _ hc
      have hcut : cut (d * e * w) = op (op c) • cut w := by
        apply Subtype.ext
        change E κ * (d * e * w) * E (redWord t) =
          (E κ * d * e) * (E κ * w * E (redWord t))
        calc
          _ = (E κ * d) * (e * w * E (redWord t)) := by simp only [mul_assoc]
          _ = (E κ * d) * ((e * E κ) * w * E (redWord t)) := by rw [her]
          _ = _ := by simp only [mul_assoc]
      change TensorProductOver.tmul Uᵐᵒᵖ (cut (d * e * w)) X = 0
      rw [hcut, TensorProductOver.op_smul_tmul, hx, TensorProductOver.tmul_zero]
    | zero =>
      intro d w
      simp only [mul_zero, zero_mul, map_zero, TensorProductOver.zero_tmul]
    | add z z' _ _ hz hz' =>
      intro d w
      rw [mul_add, add_mul, map_add, TensorProductOver.add_tmul, hz d w, hz' d w, add_zero]
    | neg z _ hz =>
      intro d w
      rw [mul_neg, neg_mul, map_neg, TensorProductOver.neg_tmul, hz d w, neg_zero]
    | left_absorb d z _ hz =>
      intro c w
      simpa only [mul_assoc] using hz (c * d) w
    | right_absorb w z _ hz =>
      intro d c
      simpa only [mul_assoc] using hz d (w * c)
  let β : braidingBimodule k Q Λ ν κ (redWord t) := v
  have hends := mem_cornerBimodule.1 β.2
  have hcut : cut (1 * (RV v) * 1) = v := Subtype.ext (by
    change E κ * (1 * β.1 * 1) * E (redWord t) = β.1
    rw [one_mul, mul_one, hends.1, hends.2])
  rw [← hcut]
  exact step (RV v) hv 1 1

/-- The return coefficient diagrams through a higher loading of the intermediate order. -/
def returnBraidHigherCoefficient : Submodule Uᵐᵒᵖᵐᵒᵖ Rev where
  carrier := {v | RV v ∈ J κ}
  zero_mem' := (J κ).zero_mem
  add_mem' hv hw := (J κ).add_mem hv hw
  smul_mem' c v hv := by
    change c.unop.unop.1 * RV v ∈ J κ
    exact TwoSidedIdeal.mul_mem_left _ _ _ hv

local notation "Higher" => returnBraidHigherCoefficient Q Λ t a b κ
local notation "Reduced" => Rev ⧸ Higher
local notation "Returned" => TensorProductOver Uᵐᵒᵖ Rev CutQuot

private def returnSeamPair' (x : CutQuot) : Reduced →+ Returned :=
  QuotientAddGroup.lift (Higher).toAddSubgroup
    ((TensorProductOver.tmulAddHom Uᵐᵒᵖ Rev CutQuot).flip x)
    fun v hv => returnBraidCut_tmul_eq_zero_of_mem_blockUpper Q Λ t a b κ v hv x

private def returnSeamPair : Reduced →+ CutQuot →+ Returned :=
  { toFun := fun v =>
      { toFun := fun x => returnSeamPair' Q Λ t a b κ x v
        map_zero' := by
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Higher v
          exact TensorProductOver.tmul_zero (A := Uᵐᵒᵖ) v
        map_add' := by
          intro x y
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Higher v
          exact TensorProductOver.tmul_add (A := Uᵐᵒᵖ) v x y }
    map_zero' := AddMonoidHom.ext fun x => (returnSeamPair' Q Λ t a b κ x).map_zero
    map_add' := fun v w => AddMonoidHom.ext fun x => (returnSeamPair' Q Λ t a b κ x).map_add v w }

/-- The diagram at the return seam, reduced by higher intermediate diagrams, stacks with
a class in the first-cut quotient. This map is balanced over the whole intermediate
corner, with both braids retained in separate tensor factors. -/
def returnBraidFromReducedCoefficient :
    TensorProductOver Uᵐᵒᵖ Reduced CutQuot →+ Returned :=
  TensorProductOver.lift (returnSeamPair Q Λ t a b κ) fun c v x => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Higher v
    rw [← (Higher).mkQ.map_smul (op c) v]
    change TensorProductOver.tmul Uᵐᵒᵖ (op c • v) x = TensorProductOver.tmul Uᵐᵒᵖ v (c • x)
    exact TensorProductOver.op_smul_tmul (A := Uᵐᵒᵖ) c v x

/-- A pair of diagram representatives stacks as its original pure tensor. -/
theorem returnBraidFromReducedCoefficient_tmul (v : Rev) (x : CutQuot) :
    returnBraidFromReducedCoefficient Q Λ t a b κ
      (TensorProductOver.tmul Uᵐᵒᵖ ((Higher).mkQ v) x) =
      TensorProductOver.tmul Uᵐᵒᵖ v x :=
  rfl

/-- Bottom multiplication of a return diagram agrees with the outer corner action on
the resulting pure tensor. -/
theorem returnBraidFromReducedCoefficient_right
    (d : (isIdempotentElem_violMk_redProj k Q Λ ν (redWord t)).Cornerᵐᵒᵖ) (v : Rev) (x : CutQuot) :
    returnBraidFromReducedCoefficient Q Λ t a b κ
      (TensorProductOver.tmul Uᵐᵒᵖ ((Higher).mkQ (d • v)) x) =
      d • returnBraidFromReducedCoefficient Q Λ t a b κ
        (TensorProductOver.tmul Uᵐᵒᵖ ((Higher).mkQ v) x) := by
  simpa only [returnBraidFromReducedCoefficient_tmul] using
    (TensorProductOver.smul_tmul (A := Uᵐᵒᵖ) d v x).symm

/-- Imposing the higher intermediate relations on the return coefficient leaves the
returned quotient unchanged as an additive group. -/
def returnBraidReducedCoefficientEquiv :
    TensorProductOver Uᵐᵒᵖ Reduced CutQuot ≃+ Returned := by
  let mul := returnBraidFromReducedCoefficient Q Λ t a b κ
  let red := TensorProductOver.map (A := Uᵐᵒᵖ) (Higher).mkQ
    (LinearMap.id : CutQuot →ₗ[Uᵐᵒᵖ] CutQuot)
  refine { __ := mul, invFun := red, left_inv := ?_, right_inv := ?_ }
  · have h : red.comp mul = AddMonoidHom.id _ := TensorProductOver.addHom_ext fun v x => by
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Higher v
      rfl
    exact DFunLike.congr_fun h
  · have h : mul.comp red = AddMonoidHom.id _ := TensorProductOver.addHom_ext fun _ _ => rfl
    exact DFunLike.congr_fun h

end Categorification.Stendhal.BraidedStendhalAlgebra
