/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedBlackAppendGenerators
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendCapFMixed
import Categorification.WeightedKLR.Rigidity.CupCapProp721AppendMixedElem

set_option backward.isDefEq.respectTransparency false

/-!
# Crossings on two black inductions of the projectives `e(𝐢) T^λ`, one red strand

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.6, one
red strand. Under two applications of `SingleRed.blackFOfEqRedFirstIdealIso`
(`F_i F_j (e(𝐬) T^λ_μ) ≅ e(𝐬 j i) T^λ_δ`, `SingleRed.blackFFRedFirstIdealIso`), a
transformation of composites of inductions that sends the generator `1 ⊗ (1 ⊗ e(𝐬))` to
`c • (1 ⊗ (1 ⊗ e(𝐬)))` acts as the right multiplication by `c`
(`SingleRed.indCross_app_redFirstIdeal`). For the crossings `indCrossOfEq`:

* same colour (`SingleRed.indCrossOfEq_self_app_redFirstIdeal`): the right multiplication by
  minus the crossing `ψ_{|μ|}` of the two new strands (KL III's convention: the same-colour
  crossing acts by `-ψ`);
* distinct colours (`SingleRed.indCrossOfEq_ne_app_redFirstIdeal`): the right multiplication by
  the crossing `ψ_{|μ|}` of the two new strands, from `e(𝐬 b a)` to `e(𝐬 a b)`.

The element identities are `SingleRed.castOp_appendedCross_eq_insertRed` and
`SingleRed.castOp_mixedCrossElem_eq_insertRed`. The derived forms on single complexes in degree
`0` are `SingleRed.derivedIndCrossOfEq_self_app_single` and
`SingleRed.derivedIndCrossOfEq_ne_app_single`, through the generic
`CategoryTheory.NatTrans.derivedComp_app_singleFunctor_obj`.
-/
noncomputable section

namespace Categorification.Stendhal.SingleRed

open CategoryTheory MulOpposite KLR KLRAlgebra KLRAlgebra.AbsentColour InductionAlong
  QuantumGroup

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (Λ : Fin 1 → I →₀ ℕ)

/-- The generator `e(𝐬)` of `e(𝐬) T^λ_μ`. -/
def redFirstGen (μ : Multiset I) (s : Seq μ) : idemLeftIdeal (redFirstIdem Q Λ μ s) :=
  ⟨redFirstIdem Q Λ μ s, (redFirstIdem_isIdempotentElem Q Λ μ s).eq⟩

/-- The two-step induction isomorphism `F_i F_j (e(𝐬) T^λ_μ) ≅ e(𝐬 j i) T^λ_δ`. -/
def blackFFRedFirstIdealIso (i j : I) {μ β δ : Multiset I} (h₁ : ({j} : Multiset I) + μ = β)
    (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    (blackFOfEq Q Λ i h₂).obj ((blackFOfEq Q Λ j h₁).obj
        (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) ≅
      ModuleCat.of (TensorProductAlgebra k Q Λ δ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)))) :=
  (blackFOfEq Q Λ i h₂).mapIso (blackFOfEqRedFirstIdealIso Q Λ j h₁ s) ≪≫
    blackFOfEqRedFirstIdealIso Q Λ i h₂ (appendSeq j h₁ s)

theorem blackFFRedFirstIdealIso_hom_gen (i j : I) {μ β δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    (blackFFRedFirstIdealIso Q Λ i j h₁ h₂ s).hom.hom
        (Ind.tmul (unitGen (appendBlackOpOfEq Q Λ i h₂))
          (Ind.tmul (unitGen (appendBlackOpOfEq Q Λ j h₁)) (redFirstGen Q Λ μ s))) =
      redFirstGen Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)) := by
  apply Subtype.ext
  change appendBlackOpOfEq Q Λ i h₂ 1 * appendBlackOpOfEq Q Λ i h₂
    (appendBlackOpOfEq Q Λ j h₁ 1 * appendBlackOpOfEq Q Λ j h₁ (redFirstIdem Q Λ μ s)) = _
  rw [← map_mul, ← map_mul, one_mul, one_mul, appendBlackOpOfEq_redFirstIdem,
    appendBlackOpOfEq_redFirstIdem]
  rfl

/-- **A transformation of two inductions acting on the generator by `c`** acts on
`e(𝐬 j i) T^λ_δ` as the right multiplication by `c` (Webster, arXiv:1309.3796v3, §4.6). -/
theorem indCross_app_redFirstIdeal (i j : I) {μ β₁ β₂ δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β₁) (h₂ : ({i} : Multiset I) + β₁ = δ)
    (h₃ : ({i} : Multiset I) + μ = β₂) (h₄ : ({j} : Multiset I) + β₂ = δ) (s : Seq μ)
    (τ : blackFOfEq Q Λ j h₁ ⋙ blackFOfEq Q Λ i h₂ ⟶ blackFOfEq Q Λ i h₃ ⋙ blackFOfEq Q Λ j h₄)
    (c : (TensorProductAlgebra k Q Λ δ)ᵐᵒᵖ)
    (hτ : (τ.app (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ μ s)))).hom
        (Ind.tmul (unitGen (appendBlackOpOfEq Q Λ i h₂))
          (Ind.tmul (unitGen (appendBlackOpOfEq Q Λ j h₁)) (redFirstGen Q Λ μ s))) =
      c • Ind.tmul (unitGen (appendBlackOpOfEq Q Λ j h₄))
          (Ind.tmul (unitGen (appendBlackOpOfEq Q Λ i h₃)) (redFirstGen Q Λ μ s))) :
    τ.app (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ μ s))) ≫
        (blackFFRedFirstIdealIso Q Λ j i h₃ h₄ s).hom =
      (blackFFRedFirstIdealIso Q Λ i j h₁ h₂ s).hom ≫
        ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)))
          (redFirstIdem Q Λ δ (appendSeq j h₄ (appendSeq i h₃ s))) c
          (redFirstIdem_isIdempotentElem Q Λ δ _)) := by
  rw [← Iso.inv_comp_eq]
  ext1
  refine (eq_idemRightMul (redFirstIdem_isIdempotentElem Q Λ δ _)
    (redFirstIdem_isIdempotentElem Q Λ δ _) _).trans ?_
  have hinv : (blackFFRedFirstIdealIso Q Λ i j h₁ h₂ s).inv.hom
      (redFirstGen Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s))) =
      Ind.tmul (unitGen (appendBlackOpOfEq Q Λ i h₂))
        (Ind.tmul (unitGen (appendBlackOpOfEq Q Λ j h₁)) (redFirstGen Q Λ μ s)) := by
    rw [← blackFFRedFirstIdealIso_hom_gen]
    exact congrArg (fun f => ModuleCat.Hom.hom f _)
      (blackFFRedFirstIdealIso Q Λ i j h₁ h₂ s).hom_inv_id
  ext ⟨x, hx⟩
  change x * (((blackFFRedFirstIdealIso Q Λ j i h₃ h₄ s).hom.hom
      ((τ.app _).hom ((blackFFRedFirstIdealIso Q Λ i j h₁ h₂ s).inv.hom
        (redFirstGen Q Λ δ _))) : _)) * _ = x * c * _
  rw [hinv, hτ, map_smul, blackFFRedFirstIdealIso_hom_gen]
  change x * (c * redFirstIdem Q Λ δ _) * redFirstIdem Q Λ δ _ = _
  rw [mul_assoc x, mul_assoc c, (redFirstIdem_isIdempotentElem Q Λ δ _).eq, mul_assoc]

/-- The double cut `φ₂ (φ₁ 1)` of two inductions fixes the projective `e(𝐬 j i) T^λ_δ`. -/
theorem redFirstIdem_mul_doubleCut (i j : I) {μ β δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)) *
        appendBlackOpOfEq Q Λ i h₂ (appendBlackOpOfEq Q Λ j h₁ 1) =
      redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)) := by
  rw [← appendBlackOpOfEq_redFirstIdem, ← appendBlackOpOfEq_redFirstIdem, ← map_mul, ← map_mul,
    mul_one]

/-- A transformation acting on the generator through `σ(c₀)` (`sigmaElt` on `unitGen`) acts
by `φ₂ (φ₁ 1) * c₀`. -/
theorem tmul_sigmaElt_unitGen {A₀ A₁ A₂ : Type} [Ring A₀] [Ring A₁] [Ring A₂]
    (φ₁ : A₀ →ₙ+* A₁) (φ₂ : A₁ →ₙ+* A₂) (c₀ : A₂) {N : Type} [AddCommGroup N] [Module A₁ N]
    (x : N) :
    Ind.tmul (sigmaElt φ₁ φ₂ c₀ (unitGen φ₁)) x =
      (φ₂ (φ₁ 1) * c₀) • Ind.tmul (unitGen φ₂) x := by
  rw [Ind.smul_tmul]
  congr 1
  apply Subtype.ext
  change φ₂ (φ₁ 1) * (c₀ * φ₂ 1) = φ₂ (φ₁ 1) * c₀ * φ₂ 1
  rw [mul_assoc]

/-- **The crossing of the two appended strands** is minus the crossing `ψ_{|μ|}` of the last
two black strands, cut by the double cut (Webster, arXiv:1309.3796v3, §4.6, one red strand). -/
theorem castOp_appendedCross_eq_insertRed (i : I) {μ β δ : Multiset I}
    (h₁ : ({i} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) :
    castOp Q Λ (h₁ ▸ h₂ : ({i} : Multiset I) + (({i} : Multiset I) + μ) = δ)
        (op (appendedCross Q Λ i μ)) =
      appendBlackOpOfEq Q Λ i h₂ (appendBlackOpOfEq Q Λ i h₁ 1) *
        -op (insertRed Q Λ δ (KLRAlgebra.ψ (Multiset.card μ))) := by
  subst h₁ h₂
  change op (appendedCross Q Λ i μ) =
    op (appendBlack Q Λ i _ (appendBlack Q Λ i μ 1)) * _
  rw [appendedCross_eq, MulOpposite.op_neg, op_mul, mul_neg, insertRed_ψ _ _ _ _ (by simp)]
  congr 3
  rw [affineTensorProjection_ψ]
  refine congrArg (TensorProductAlgebra.mk Q Λ _) (Subtype.ext ?_)
  change _ * StendhalAlgebraAllOrders.redOrderedIdem k Q Λ _ = StendhalAlgebraAllOrders.ψ _
  rw [redOrderedIdem_eq_one, mul_one]
  congr 1
  simp [stendhalWeight]

/-- **The same-colour crossing on `F_i F_i (e(𝐬) T^λ_μ)`** (Webster, arXiv:1309.3796v3, §4.6, one
red strand): under `F_i F_i (e(𝐬) T^λ_μ) ≅ e(𝐬 i i) T^λ_δ`, `indCrossOfEq` acts as the right
multiplication by minus the crossing `ψ_{|μ|}` of the two new strands (KL III's convention: the
same-colour crossing acts by `-ψ`). -/
theorem indCrossOfEq_self_app_redFirstIdeal (hsym : KLRSymm Q) (i : I) {μ β δ : Multiset I}
    (h₁ : ({i} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    (indCrossOfEq Λ hsym i i h₁ h₂ h₁ h₂).app (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ μ s))) ≫
        (blackFFRedFirstIdealIso Q Λ i i h₁ h₂ s).hom =
      (blackFFRedFirstIdealIso Q Λ i i h₁ h₂ s).hom ≫
        ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq i h₁ s)))
          (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq i h₁ s)))
          (-op (insertRed Q Λ δ (KLRAlgebra.ψ (Multiset.card μ))))
          (redFirstIdem_isIdempotentElem Q Λ δ _)) := by
  have hcut := redFirstIdem_mul_doubleCut Q Λ i i h₁ h₂ s
  refine (indCross_app_redFirstIdeal Q Λ i i h₁ h₂ h₁ h₂ s _
    (appendBlackOpOfEq Q Λ i h₂ (appendBlackOpOfEq Q Λ i h₁ 1) *
      castOp Q Λ (h₁ ▸ h₂ : ({i} : Multiset I) + (({i} : Multiset I) + μ) = δ)
        (op (appendedCross Q Λ i μ))) ?_).trans ?_
  · rw [CupCap.indCrossOfEq_self_tmul]
    exact tmul_sigmaElt_unitGen _ _ _ _
  · rw [idemRightMul_mul_left_of_mul_eq hcut, castOp_appendedCross_eq_insertRed Q Λ i h₁ h₂,
      idemRightMul_mul_left_of_mul_eq hcut]

omit [DecidableEq I] [Field k] in
/-- A right multiplication into `T f` does not see a right factor `u` with `u f = f`. -/
theorem idemRightMul_mul_right_of_mul_eq {T : Type} [Ring T] {e f u : T} (huf : u * f = f)
    (c : T) (hf : IsIdempotentElem f) : idemRightMul e f (c * u) hf = idemRightMul e f c hf := by
  ext ⟨x, hx⟩
  change x * (c * u) * f = x * c * f
  rw [mul_assoc, mul_assoc, huf, ← mul_assoc]

/-- The double cut `φ₂ (φ₁ 1)` of two inductions fixes the projective `e(𝐬 j i) T^λ_δ` from the
left. -/
theorem doubleCut_mul_redFirstIdem (i j : I) {μ β δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    appendBlackOpOfEq Q Λ i h₂ (appendBlackOpOfEq Q Λ j h₁ 1) *
        redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)) =
      redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)) := by
  rw [← appendBlackOpOfEq_redFirstIdem, ← appendBlackOpOfEq_redFirstIdem, ← map_mul, ← map_mul,
    one_mul]

theorem castOp_op_appendBlackAt (a : I) {ν β : Multiset I} (h : ({a} : Multiset I) + ν = β)
    (h' : β = ({a} : Multiset I) + ν) (x : TensorProductAlgebra k Q Λ ν) :
    castOp Q Λ h' (op (appendBlackAt Λ a h x)) = op (appendBlack Q Λ a ν x) := by
  subst h
  rfl

theorem castOp_op_insertRed {ν ν' : Multiset I} (h : ν = ν') (j : ℕ) :
    castOp Q Λ h (op (insertRed Q Λ ν (KLRAlgebra.ψ j))) =
      op (insertRed Q Λ ν' (KLRAlgebra.ψ j)) := by
  subst h
  rfl

/-- **The crossing of two appended strands of different colours** is minus the crossing
`ψ_{|μ|}` of the last two black strands, between the double cuts of the two appending orders
(Webster, arXiv:1309.3796v3, §4.6, one red strand). -/
theorem castOp_mixedCrossElem_eq_insertRed {a b : I} {μ β₁ β₂ δ : Multiset I}
    (h₁ : ({b} : Multiset I) + μ = β₁) (h₂ : ({a} : Multiset I) + β₁ = δ)
    (h₃ : ({a} : Multiset I) + μ = β₂) (h₄ : ({b} : Multiset I) + β₂ = δ) :
    castOp Q Λ (h₃ ▸ h₄ : ({b} : Multiset I) + (({a} : Multiset I) + μ) = δ)
        (op (mixedCrossElem (Q := Q) Λ μ b a)) =
      appendBlackOpOfEq Q Λ a h₂ (appendBlackOpOfEq Q Λ b h₁ 1) *
        (-op (insertRed Q Λ δ (KLRAlgebra.ψ (Multiset.card μ))) *
          appendBlackOpOfEq Q Λ b h₄ (appendBlackOpOfEq Q Λ a h₃ 1)) := by
  subst h₁ h₂ h₃
  unfold mixedCrossElem
  rw [op_mul, op_mul, map_mul, map_mul, castOp_op_appendBlackAt]
  congr 1
  congr 1
  rw [CupCap.mixedBlackCrossing_eq_mk, map_neg, map_neg, MulOpposite.op_neg, map_neg,
    ← castOp_op_insertRed Q Λ h₄]
  congr 3
  rw [insertRed_ψ _ _ _ _ (by simp)]
  refine congrArg (TensorProductAlgebra.mk Q Λ _) (Subtype.ext ?_)
  change _ * StendhalAlgebraAllOrders.redOrderedIdem k Q Λ _ = StendhalAlgebraAllOrders.ψ _
  rw [redOrderedIdem_eq_one, mul_one]
  congr 1
  simp [stendhalWeight]

/-- **The crossing of different colours on `F_a F_b (e(𝐬) T^λ_μ)`** (Webster,
arXiv:1309.3796v3, §4.6, one red strand): for `a ≠ b`, under the isomorphisms
`F_a F_b (e(𝐬) T^λ_μ) ≅ e(𝐬 b a) T^λ_δ` and `F_b F_a (e(𝐬) T^λ_μ) ≅ e(𝐬 a b) T^λ_δ`,
`indCrossOfEq` acts as the right multiplication by the crossing `ψ_{|μ|}` of the two new
strands. -/
theorem indCrossOfEq_ne_app_redFirstIdeal (hsym : KLRSymm Q) {a b : I} (hab : a ≠ b)
    {μ β₁ β₂ δ : Multiset I}
    (h₁ : ({b} : Multiset I) + μ = β₁) (h₂ : ({a} : Multiset I) + β₁ = δ)
    (h₃ : ({a} : Multiset I) + μ = β₂) (h₄ : ({b} : Multiset I) + β₂ = δ) (s : Seq μ) :
    (indCrossOfEq Λ hsym a b h₁ h₂ h₃ h₄).app (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ μ s))) ≫
        (blackFFRedFirstIdealIso Q Λ b a h₃ h₄ s).hom =
      (blackFFRedFirstIdealIso Q Λ a b h₁ h₂ s).hom ≫
        ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ δ (appendSeq a h₂ (appendSeq b h₁ s)))
          (redFirstIdem Q Λ δ (appendSeq b h₄ (appendSeq a h₃ s)))
          (op (insertRed Q Λ δ (KLRAlgebra.ψ (Multiset.card μ))))
          (redFirstIdem_isIdempotentElem Q Λ δ _)) := by
  refine (indCross_app_redFirstIdeal Q Λ a b h₁ h₂ h₃ h₄ s _ _
    (CupCap.indCrossOfEq_ne_unitGen Λ hsym hab h₁ h₂ h₃ h₄ _ _)).trans ?_
  rw [castOp_mixedCrossElem_eq_insertRed Q Λ h₁ h₂ h₃ h₄, neg_mul, mul_neg, neg_neg,
    idemRightMul_mul_left_of_mul_eq (redFirstIdem_mul_doubleCut Q Λ a b h₁ h₂ s),
    idemRightMul_mul_right_of_mul_eq (doubleCut_mul_redFirstIdem Q Λ b a h₃ h₄ s)]

end Categorification.Stendhal.SingleRed

namespace CategoryTheory.NatTrans

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
  {C₂' : Type*} [Category* C₂'] [Abelian C₂'] [HasDerivedCategory C₂']
  {C₃ : Type*} [Category* C₃] [Abelian C₃] [HasDerivedCategory C₃]
  {F₁ : C₁ ⥤ C₂} [F₁.Additive] [Limits.PreservesFiniteLimits F₁]
  [Limits.PreservesFiniteColimits F₁]
  {F₁' : C₁ ⥤ C₂'} [F₁'.Additive] [Limits.PreservesFiniteLimits F₁']
  [Limits.PreservesFiniteColimits F₁']
  {F₂ : C₂ ⥤ C₃} [F₂.Additive] [Limits.PreservesFiniteLimits F₂]
  [Limits.PreservesFiniteColimits F₂]
  {F₂' : C₂' ⥤ C₃} [F₂'.Additive] [Limits.PreservesFiniteLimits F₂']
  [Limits.PreservesFiniteColimits F₂']

/-- **`derivedComp` on a single complex in degree `0`** is the underived transformation, through
the identifications `F₂ᴰ (F₁ᴰ (A[0])) ≅ (F₂ (F₁ A))[0]`. -/
@[reassoc]
theorem derivedComp_app_singleFunctor_obj (τ : F₁ ⋙ F₂ ⟶ F₁' ⋙ F₂') (A : C₁) :
    (derivedComp τ).app ((DerivedCategory.singleFunctor C₁ 0).obj A) ≫
        F₂'.mapDerivedCategory.map ((F₁'.mapDerivedCategorySingleFunctor 0).hom.app A) ≫
        (F₂'.mapDerivedCategorySingleFunctor 0).hom.app (F₁'.obj A) =
      F₂.mapDerivedCategory.map ((F₁.mapDerivedCategorySingleFunctor 0).hom.app A) ≫
        (F₂.mapDerivedCategorySingleFunctor 0).hom.app (F₁.obj A) ≫
        (DerivedCategory.singleFunctor C₃ 0).map (τ.app A) := by
  rw [← Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app,
    ← Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app_assoc]
  simp only [derivedComp, comp_app, Category.assoc, Iso.inv_hom_id_app_assoc,
    mapDerivedCategory_app_singleFunctor_obj, Iso.inv_hom_id_app]
  erw [Category.comp_id]

end CategoryTheory.NatTrans

namespace Categorification.Stendhal.SingleRed

open CategoryTheory MulOpposite KLR KLRAlgebra QuantumGroup

variable {I : Type} [DecidableEq I] {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (Λ : Fin 1 → I →₀ ℕ)
  [∀ β : Multiset I,
    HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  {C : CartanDatum I} (hQ : IsRouquierQ C Q)

set_option hygiene false in
local notation "𝕊" β => (DerivedCategory.singleFunctor
  (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ) 0)

/-- The two-step derived induction isomorphism `F_i F_j (e(𝐬) T^λ_μ[0]) ≅ e(𝐬 j i) T^λ_δ[0]`. -/
def derivedFFSingleRedFirstIdealIso (i j : I) {μ β δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    (derivedFOfEq Λ hQ i h₂).obj ((derivedFOfEq Λ hQ j h₁).obj ((𝕊 μ).obj
        (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ μ s))))) ≅
      (𝕊 δ).obj (ModuleCat.of (TensorProductAlgebra k Q Λ δ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s))))) :=
  (derivedFOfEq Λ hQ i h₂).mapIso (derivedFOfEqSingleRedFirstIdealIso Q Λ hQ j h₁ s) ≪≫
    derivedFOfEqSingleRedFirstIdealIso Q Λ hQ i h₂ (appendSeq j h₁ s)

theorem derivedFFSingleRedFirstIdealIso_hom (i j : I) {μ β δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    haveI := blackFOfEq_preservesFiniteLimits Λ hQ i h₂
    haveI := blackFOfEq_preservesFiniteColimits Λ hQ i h₂
    haveI := blackFOfEq_preservesFiniteLimits Λ hQ j h₁
    haveI := blackFOfEq_preservesFiniteColimits Λ hQ j h₁
    (derivedFFSingleRedFirstIdealIso Q Λ hQ i j h₁ h₂ s).hom =
      (blackFOfEq Q Λ i h₂).mapDerivedCategory.map
          (((blackFOfEq Q Λ j h₁).mapDerivedCategorySingleFunctor 0).hom.app _) ≫
        ((blackFOfEq Q Λ i h₂).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
        (𝕊 δ).map (blackFFRedFirstIdealIso Q Λ i j h₁ h₂ s).hom := by
  have := blackFOfEq_preservesFiniteLimits Λ hQ i h₂
  have := blackFOfEq_preservesFiniteColimits Λ hQ i h₂
  have := blackFOfEq_preservesFiniteLimits Λ hQ j h₁
  have := blackFOfEq_preservesFiniteColimits Λ hQ j h₁
  dsimp only [derivedFFSingleRedFirstIdealIso, derivedFOfEqSingleRedFirstIdealIso, derivedFOfEq,
    blackFFRedFirstIdealIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [Functor.map_comp, Functor.map_comp]
  have hn := ((blackFOfEq Q Λ i h₂).mapDerivedCategorySingleFunctor 0).hom.naturality_assoc
    (blackFOfEqRedFirstIdealIso Q Λ j h₁ s).hom
    ((𝕊 δ).map (blackFOfEqRedFirstIdealIso Q Λ i h₂ (appendSeq j h₁ s)).hom)
  rw [Functor.comp_map, Functor.comp_map] at hn
  simp only [Category.assoc]
  rw [hn]

/-- **The derived crossing on `F_i F_j (e(𝐬) T^λ_μ)` in degree `0`**: a transformation of
composites of inductions acting on `e(𝐬) T^λ_μ` as the right multiplication by `c` acts so on the
derived side too (derived form of `SingleRed.indCross_app_redFirstIdeal`). -/
theorem derivedComp_app_single_redFirstIdeal (i j : I) {μ β₁ β₂ δ : Multiset I}
    (h₁ : ({j} : Multiset I) + μ = β₁) (h₂ : ({i} : Multiset I) + β₁ = δ)
    (h₃ : ({i} : Multiset I) + μ = β₂) (h₄ : ({j} : Multiset I) + β₂ = δ) (s : Seq μ)
    (τ : blackFOfEq Q Λ j h₁ ⋙ blackFOfEq Q Λ i h₂ ⟶ blackFOfEq Q Λ i h₃ ⋙ blackFOfEq Q Λ j h₄)
    (c : (TensorProductAlgebra k Q Λ δ)ᵐᵒᵖ)
    (hτ : τ.app (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ μ s))) ≫
        (blackFFRedFirstIdealIso Q Λ j i h₃ h₄ s).hom =
      (blackFFRedFirstIdealIso Q Λ i j h₁ h₂ s).hom ≫
        ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)))
          (redFirstIdem Q Λ δ (appendSeq j h₄ (appendSeq i h₃ s))) c
          (redFirstIdem_isIdempotentElem Q Λ δ _))) :
    haveI := blackFOfEq_preservesFiniteLimits Λ hQ i h₂
    haveI := blackFOfEq_preservesFiniteColimits Λ hQ i h₂
    haveI := blackFOfEq_preservesFiniteLimits Λ hQ j h₁
    haveI := blackFOfEq_preservesFiniteColimits Λ hQ j h₁
    haveI := blackFOfEq_preservesFiniteLimits Λ hQ i h₃
    haveI := blackFOfEq_preservesFiniteColimits Λ hQ i h₃
    haveI := blackFOfEq_preservesFiniteLimits Λ hQ j h₄
    haveI := blackFOfEq_preservesFiniteColimits Λ hQ j h₄
    (NatTrans.derivedComp τ).app ((𝕊 μ).obj (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ
        (idemLeftIdeal (redFirstIdem Q Λ μ s)))) ≫
        (derivedFFSingleRedFirstIdealIso Q Λ hQ j i h₃ h₄ s).hom =
      (derivedFFSingleRedFirstIdealIso Q Λ hQ i j h₁ h₂ s).hom ≫
        (𝕊 δ).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq j h₁ s)))
          (redFirstIdem Q Λ δ (appendSeq j h₄ (appendSeq i h₃ s))) c
          (redFirstIdem_isIdempotentElem Q Λ δ _))) := by
  have := blackFOfEq_preservesFiniteLimits Λ hQ i h₂
  have := blackFOfEq_preservesFiniteColimits Λ hQ i h₂
  have := blackFOfEq_preservesFiniteLimits Λ hQ j h₁
  have := blackFOfEq_preservesFiniteColimits Λ hQ j h₁
  have := blackFOfEq_preservesFiniteLimits Λ hQ i h₃
  have := blackFOfEq_preservesFiniteColimits Λ hQ i h₃
  have := blackFOfEq_preservesFiniteLimits Λ hQ j h₄
  have := blackFOfEq_preservesFiniteColimits Λ hQ j h₄
  rw [derivedFFSingleRedFirstIdealIso_hom, derivedFFSingleRedFirstIdealIso_hom,
    NatTrans.derivedComp_app_singleFunctor_obj_assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, hτ, Functor.map_comp]

/-- **The derived same-colour crossing** on `F_i F_i (e(𝐬) T^λ_μ)` in degree `0` is the right
multiplication by `-ψ_{|μ|}` (Webster, arXiv:1309.3796v3, §4.6, one red strand; KL III's
convention). -/
theorem derivedIndCrossOfEq_self_app_single (hsym : KLRSymm Q) (i : I) {μ β δ : Multiset I}
    (h₁ : ({i} : Multiset I) + μ = β) (h₂ : ({i} : Multiset I) + β = δ) (s : Seq μ) :
    (derivedIndCrossOfEq Λ hQ hsym i i h₁ h₂ h₁ h₂).app ((𝕊 μ).obj
        (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) ≫
        (derivedFFSingleRedFirstIdealIso Q Λ hQ i i h₁ h₂ s).hom =
      (derivedFFSingleRedFirstIdealIso Q Λ hQ i i h₁ h₂ s).hom ≫
        (𝕊 δ).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq i h₁ s)))
          (redFirstIdem Q Λ δ (appendSeq i h₂ (appendSeq i h₁ s)))
          (-op (insertRed Q Λ δ (KLRAlgebra.ψ (Multiset.card μ))))
          (redFirstIdem_isIdempotentElem Q Λ δ _))) :=
  derivedComp_app_single_redFirstIdeal Q Λ hQ i i h₁ h₂ h₁ h₂ s _ _
    (indCrossOfEq_self_app_redFirstIdeal Q Λ hsym i h₁ h₂ s)

/-- **The derived crossing of different colours** on `F_a F_b (e(𝐬) T^λ_μ)` in degree `0` is
the right multiplication by `ψ_{|μ|}` (Webster, arXiv:1309.3796v3, §4.6, one red strand). -/
theorem derivedIndCrossOfEq_ne_app_single (hsym : KLRSymm Q) {a b : I} (hab : a ≠ b)
    {μ β₁ β₂ δ : Multiset I}
    (h₁ : ({b} : Multiset I) + μ = β₁) (h₂ : ({a} : Multiset I) + β₁ = δ)
    (h₃ : ({a} : Multiset I) + μ = β₂) (h₄ : ({b} : Multiset I) + β₂ = δ) (s : Seq μ) :
    (derivedIndCrossOfEq Λ hQ hsym a b h₁ h₂ h₃ h₄).app ((𝕊 μ).obj
        (ModuleCat.of (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ μ s)))) ≫
        (derivedFFSingleRedFirstIdealIso Q Λ hQ b a h₃ h₄ s).hom =
      (derivedFFSingleRedFirstIdealIso Q Λ hQ a b h₁ h₂ s).hom ≫
        (𝕊 δ).map (ModuleCat.ofHom (idemRightMul
          (redFirstIdem Q Λ δ (appendSeq a h₂ (appendSeq b h₁ s)))
          (redFirstIdem Q Λ δ (appendSeq b h₄ (appendSeq a h₃ s)))
          (op (insertRed Q Λ δ (KLRAlgebra.ψ (Multiset.card μ))))
          (redFirstIdem_isIdempotentElem Q Λ δ _))) :=
  derivedComp_app_single_redFirstIdeal Q Λ hQ a b h₁ h₂ h₃ h₄ s _ _
    (indCrossOfEq_ne_app_redFirstIdeal Q Λ hsym hab h₁ h₂ h₃ h₄ s)

end Categorification.Stendhal.SingleRed
