/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadInfiniteProjDim
import Categorification.WeightedKLR.Rigidity.RigidityExtCoevaluationTop
import Categorification.WeightedKLR.RedStrands.LabelTwoExteriorCokernelSimple
import Categorification.WeightedKLR.RedStrands.LabelTwoMiddleDots
import Categorification.WeightedKLR.RedStrands.SelfDualSimple
import Categorification.WeightedKLR.Rigidity.RigidityExtCoevaluationExt
import Categorification.WeightedKLR.RedStrands.BoundaryHomReflection
import Categorification.Algebra.ReflectedVectorDual

/-!
# The exterior cokernel and the label-two coevaluation head

For Webster, arXiv:1309.3796v3, Lemma 7.3, Definition 7.4 and §8.2, horizontal reflection
of the left exterior cokernel gives the right simple head of the wrapped divided projective.
The splitting of the undivided loading through the horizontally flipped divided idempotent
gives a nonzero map from the projective. Lemma 7.3 identifies its kernel with the cut trace.
-/

open CategoryTheory MulOpposite

namespace Categorification

private theorem nonempty_quotient_equiv_of_splitting {A M : Type*} [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] [IsSimpleModule Aᵐᵒᵖ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E e : A} {a b : ι → A} (h : Graded.IsSplitting E (fun _ => e) a b)
    (he : IsIdempotentElem e) (hE : ∀ x : M, op E • x = x)
    (H : Submodule Aᵐᵒᵖ (rIdeal e))
    (hu : ∀ N : Submodule Aᵐᵒᵖ (rIdeal e), IsSimpleModule Aᵐᵒᵖ (rIdeal e ⧸ N) → N = H) :
    Nonempty ((rIdeal e ⧸ H) ≃ₗ[Aᵐᵒᵖ] M) := by
  classical
  let : Nontrivial M := IsSimpleModule.nontrivial Aᵐᵒᵖ M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hn : ∃ m : M, op e • m ≠ 0 := by
    by_contra! hall
    have ha (j : ι) : op (a j) • x = 0 := by
      calc
        op (a j) • x = op (a j) • (op E • x) := by rw [hE]
        _ = op e • (op (a j) • x) := by rw [← mul_smul, ← op_mul, h.left_mul_a j, op_mul, mul_smul]
        _ = 0 := hall _
    apply hx
    calc
      x = op E • x := (hE _).symm
      _ = ∑ j, op (b j) • (op (a j) • x) := by
        rw [← h.sum_eq]
        change (opAddEquiv (∑ j, a j * b j)) • x = _
        rw [map_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
      _ = 0 := by simp [ha]
  obtain ⟨m, hm⟩ := hn
  let f : rIdeal e →ₗ[Aᵐᵒᵖ] M :=
    { toFun := fun y => op y.val • m
      map_add' := fun y z => add_smul (op y.val) (op z.val) m
      map_smul' := fun r y => mul_smul r (op y.val) m }
  have hf : f ≠ 0 := fun hz => hm (LinearMap.congr_fun hz ⟨e, he.eq⟩)
  let q := f.quotKerEquivOfSurjective (LinearMap.surjective_of_ne_zero hf)
  have hs := q.isSimpleModule_iff.mpr inferInstance
  exact ⟨(Submodule.quotEquivOfEq H _ (hu _ hs).symm).trans q⟩

private theorem reflectedRight_simple {k A M : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M] (τ : A →ₐ[k] Aᵐᵒᵖ)
    (hτ : Function.Involutive (fun a => (τ a).unop)) :
    IsSimpleModule Aᵐᵒᵖ (ReflectedRight τ M) := by
  have gen (x : M) (hx : x ≠ 0) (y : M) : ∃ a : A, a • x = y :=
    IsSimpleModule.toSpanSingleton_surjective A hx y
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨?_, ?_⟩
  · exact IsSimpleModule.nontrivial A M
  · intro m hm y
    obtain ⟨a, ha⟩ := gen m hm y
    refine ⟨τ a, ?_⟩
    change (τ (τ a).unop).unop • (show M from m) = y
    exact (congrArg (fun r : A => r • (show M from m)) (hτ a)).trans ha

private noncomputable def doubleReflectionIso {k A M : Type} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module A M] (τ : A →ₐ[k] Aᵐᵒᵖ)
    (hτ : Function.Involutive fun a => (τ a).unop) :
    (ModuleCat.restrictScalars τ.toRingHom).obj (ModuleCat.of Aᵐᵒᵖ (ReflectedRight τ M)) ≅
      ModuleCat.of A M := by
  let e : (ModuleCat.restrictScalars τ.toRingHom).obj
      (ModuleCat.of Aᵐᵒᵖ (ReflectedRight τ M)) ≃ₗ[A] M :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun z : A => z • (show M from x)) (hτ a) }
  exact e.toModuleIso

end Categorification

namespace Categorification.Stendhal.LabelTwo

set_option backward.isDefEq.respectTransparency false

open CategoryTheory KLR KLRAlgebra QuantumGroup MulOpposite
noncomputable section

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local notation "d₂" => ([((), 2)] : List (Unit × ℕ))
local notation "ν" => (expandDiv d₂ : Multiset Unit)
local notation "s₂" => KLRAlgebra.Seq.ofList (expandDiv d₂) rfl
local notation "Λ₂" => CycKLR.coevaluationLabels (fun _ => 2) UDot.sl2RootDatum 2 ν

/-- The two red labels of the coevaluation word for the weight-two representation of sl₂. -/
theorem coevaluationLabels_eq_weights : Λ₂ = weights := by
  funext r
  apply Finsupp.ext
  intro i
  fin_cases r <;> cases i <;>
    simp [weights, CycKLR.coevaluationLabels, CycKLR.dualRedLabel, expandDiv, UDot.sl2RootDatum]

variable (k : Type) [Field k]

private abbrev ambient (w : Fin 2 → Unit →₀ ℕ) := TensorProductAlgebra k (parameter k) w ν

private abbrev projector (w : Fin 2 → Unit →₀ ℕ) : ambient k w :=
  TwoRedErase.wrapIdem (parameter k) w ν (CycKLR.dividedIdem (Q := parameter k) (w 0) d₂)

private abbrev headAt (w : Fin 2 → Unit →₀ ℕ) : ModuleCat (ambient k w)ᵐᵒᵖ :=
  ModuleCat.of _ (rIdeal (projector k w) ⧸ coevaluationTrace (TwoRedErase.cutIdem (parameter k) w ν))

/-- Webster's coevaluation head on the weight-two diagram algebra, with its two labels
identified with the constant pair of weights. -/
def exteriorCoevaluationHead : ModuleCat (ambient k weights)ᵐᵒᵖ :=
  coevaluationLabels_eq_weights ▸
    (ModuleCat.of (ambient k Λ₂)ᵐᵒᵖ (coevaluationHead (parameter k) (fun _ => 2) UDot.sl2RootDatum 2 d₂))

private theorem transportedHead (w : Fin 2 → Unit →₀ ℕ) (h : Λ₂ = w) :
    (h ▸ (ModuleCat.of (ambient k Λ₂)ᵐᵒᵖ
      (coevaluationHead (parameter k) (fun _ => 2) UDot.sl2RootDatum 2 d₂))) = headAt k w := by
  subst w
  rfl

private theorem parameterRouquier : IsRouquierQ (CartanDatum.ofGraph (⊥ : SimpleGraph Unit)) (parameter k) where
  symm i j hij := (hij (Subsingleton.elim i j)).elim
  homogeneous i j hij := (hij (Subsingleton.elim i j)).elim
  unit_coeff i j hij := (hij (Subsingleton.elim i j)).elim

private theorem uniqueHead (w : Fin 2 → Unit →₀ ℕ) (h : Λ₂ = w) :
    ∀ N : Submodule (ambient k w)ᵐᵒᵖ (rIdeal (projector k w)),
      IsSimpleModule (ambient k w)ᵐᵒᵖ (_ ⧸ N) →
        N = coevaluationTrace (TwoRedErase.cutIdem (parameter k) w ν) := by
  subst w
  intro N h
  exact (CupCap.coevaluationTrace_eq_iff_isSimpleModule_sl₂_two (parameterRouquier k) N).mpr h

private theorem wrapWord_eq_exterior : TwoRedErase.wrap ν s₂ = labelTwoExteriorLeftLoading := by
  apply Subtype.ext
  funext i
  change (TwoRedErase.wrap ν s₂).lbl i = _
  rw [TwoRedErase.wrap_lbl]
  fin_cases i <;> rfl

local notation "σ" => tensorReflect (Q := parameter k) (Λ := weights) («ν» := ν)
local notation "L" => labelTwoExteriorCokernel (parameter k)
local notation "C" => ReflectedRight (σ) L
local notation "W" => TwoRedErase.wrapIdemHom (parameter k) weights ν
local notation "π" => CycKLR.mk k (parameter k) (fun i => Polynomial.X ^ weights 0 i) ν

private theorem reflected_loading (m : C) : op ((W) ((π) (e s₂))) • m = m := by
  rw [ReflectedRight.op_smul]
  change (σ (TwoRedErase.wrapIdem (parameter k) weights ν ((π) (e s₂)))).unop •
    (show L from m) = (show L from m)
  rw [TwoRedErase.wrapIdem_e, unop_tensorReflect_e]
  rw [← stendhalTensorProjection_e (Q := parameter k) weights ν
    (TwoRedErase.wrap ν s₂) (TwoRedErase.wrap_ordered ν s₂), wrapWord_eq_exterior]
  obtain ⟨z, hz⟩ := labelTwoExteriorAugmentation_surjective (parameter k) (show L from m)
  rw [← hz, ← LinearMap.map_smul]
  exact labelTwoExteriorAugmentation_loading_project (parameter k) z

/-- Forgetting the internal grading, the reflected exterior cokernel is the canonical
coevaluation head for sl₂ and label two (Webster, arXiv:1309.3796v3, Lemma 7.3 and §8.2). -/
theorem exteriorCoevaluationHead_iso_reflectedCokernel :
    Nonempty (exteriorCoevaluationHead k ≅ ModuleCat.of (ambient k weights)ᵐᵒᵖ C) := by
  let : IsSimpleModule (ambient k weights) L :=
    simple_iff_isSimpleModule.mp (labelTwoExteriorCokernel_simple (parameter k))
  let : IsSimpleModule (ambient k weights)ᵐᵒᵖ C :=
    reflectedRight_simple (σ) unop_tensorReflect_unop_tensorReflect
  obtain ⟨ι, _, _, a, b, hs, _⟩ := exists_isSplitting_cyc_hflip (Q := parameter k)
    (fun i => Polynomial.X ^ weights 0 i) (isBlocks_ofList d₂ rfl)
  have hw := hs.map_mul (W) (fun x y => (TwoRedErase.wrapIdem_mul (parameter k) weights ν x y).symm)
  have hp : IsIdempotentElem (projector k weights) := by
    change TwoRedErase.wrapIdem (parameter k) weights ν _ * TwoRedErase.wrapIdem _ _ _ _ = _
    rw [TwoRedErase.wrapIdem_mul, (CycKLR.isIdempotentElem_dividedIdem (Q := parameter k) (weights 0) d₂).eq]
  obtain ⟨e⟩ := nonempty_quotient_equiv_of_splitting hw hp (reflected_loading k) _
    (uniqueHead k weights coevaluationLabels_eq_weights)
  exact ⟨eqToIso (transportedHead k weights coevaluationLabels_eq_weights) ≪≫ e.toModuleIso⟩

/-- The two ordinary coefficients of the label-two unknot before the global shifts
(Webster, arXiv:1309.3796v3, Definition 7.4 and Proposition 7.13). Self-duality
identifies the right head with the ordinary dual of the exterior cokernel.
Twisting the right head through the diagram reflection recovers the left cokernel. -/
theorem exteriorCoevaluationHead_coefficients :
    Nonempty (exteriorCoevaluationHead k ≅ ModuleCat.of (ambient k weights)ᵐᵒᵖ
      (VectorDualRight.RightDual k (ambient k weights) L)) ∧
    Nonempty (flipLeft (parameter k) weights ν (exteriorCoevaluationHead k) ≅
      ModuleCat.of (ambient k weights) L) := by
  let : IsSimpleModule (ambient k weights) L :=
    simple_iff_isSimpleModule.mp (labelTwoExteriorCokernel_simple (parameter k))
  obtain ⟨e⟩ := exteriorCoevaluationHead_iso_reflectedCokernel k
  obtain ⟨s⟩ := nonempty_equiv_twistDual («L» := L) weights ν (parameterRouquier k)
  let d := VectorDualRight.reflectedEquivOfTwistDual (σ) unop_tensorReflect_unop_tensorReflect s
  let F := ModuleCat.restrictScalars (σ).toRingHom
  exact ⟨⟨e ≪≫ d.toModuleIso⟩,
    ⟨F.mapIso e ≪≫ doubleReflectionIso (σ) unop_tensorReflect_unop_tensorReflect⟩⟩

end
end Categorification.Stendhal.LabelTwo
