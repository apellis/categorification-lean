/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterCategoricalAction
import Categorification.Algebra.InductionAlongDotMate
import Categorification.WeightedKLR.RedStrands.BlackNilHeckeNilpotent

/-!
# The dot acts nilpotently in Webster's categorical action

Losev–Webster, arXiv:1303.1336v3, §3.2: in a categorical action the dot `y` acts locally
nilpotently on `F_i`. For Webster's action on `T^λ`-modules (`blackModuleCategoricalAction`;
Webster, arXiv:1309.3796v3, §4.6) the dot on `Fᵢ` is, on each block, right multiplication by the
dot on the newest black strand of `T^λ`, which is nilpotent in that algebra
(`isNilpotent_appendedDot`).

A weight space is the product of the module categories of all blocks of that weight, so the
dot is nilpotent on an object of a weight space once the nilpotency exponents of the blocks of
the source weight are bounded. This holds when each weight has finitely many blocks
(`WeightBlocks RD Λ₀ x` finite, for instance when the simple roots are linearly independent
in `X`).

## Main results

* `InductionAlong.natMap_pow_eq_zero`: right multiplication by an element `c` with `c ^ n = 0`
  on an induced module has `(n + 1)`-st power zero.
* `Stendhal.indDotOfEq_app_pow_eq_zero`: the dot on `Fᵢ N` is nilpotent, with exponent
  controlled by the dot on the newest black strand.
* `Stendhal.blackModDot_app_pow_eq_zero`: the same on weight spaces, for a uniform exponent on
  the blocks of the source weight.
* `Stendhal.blackModuleCategoricalAction_dotLocallyNilpotent`: **the dot acts locally
  nilpotently** (`CategoricalAction.DotLocallyNilpotent`) when every weight has finitely many
  blocks.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace Categorification.InductionAlong

universe u

variable {A B : Type u} [Ring A] [Ring B] {φ : A →ₙ+* B} {c : B}

/-- Powers of right multiplication by `c` on an induced module are right multiplication by the
powers of `c`. -/
theorem exists_natMap_pow_succ (hx : Intertwines φ φ c) {N : ModuleCat.{u} A}
    (f : End ((functor.{u, u} φ).obj N)) (hf : f = ModuleCat.ofHom (natMap hx)) (m : ℕ) :
    ∃ h : Intertwines φ φ (c ^ (m + 1)), f ^ (m + 1) = ModuleCat.ofHom (natMap h) := by
  induction m with
  | zero =>
    refine ⟨(pow_one c).symm ▸ hx, ?_⟩
    rw [pow_one, hf, natMap_congr hx (pow_one c).symm]
  | succ m ih =>
    obtain ⟨h, hm⟩ := ih
    refine ⟨(pow_succ' c (m + 1)).symm ▸ hx.mul h, ?_⟩
    rw [pow_succ, hm, End.mul_def, hf, ← ModuleCat.ofHom_comp, natMap_comp,
      natMap_congr (hx.mul h) (pow_succ' c (m + 1)).symm]

/-- **Right multiplication by a nilpotent element is nilpotent** on induced modules: if
`c ^ n = 0`, then right multiplication by `c` has `(n + 1)`-st power zero. -/
theorem natMap_pow_eq_zero (hx : Intertwines φ φ c) {n : ℕ} (hn : c ^ n = 0)
    {N : ModuleCat.{u} A} (f : End ((functor.{u, u} φ).obj N))
    (hf : f = ModuleCat.ofHom (natMap hx)) : f ^ (n + 1) = 0 := by
  obtain ⟨h, hm⟩ := exists_natMap_pow_succ hx f hf n
  have h0 : c ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  rw [hm, natMap_congr h h0, natMap_zero]
  rfl

end Categorification.InductionAlong

namespace Categorification.TwoRep

universe v u

/-- If `ι ≫ f = g ≫ ι`, then `ι ≫ f ^ n = g ^ n ≫ ι` for endomorphisms `f`, `g`. -/
theorem comp_pow_eq_pow_comp {C : Type u} [Category.{v} C] {P R : C} (ι : P ⟶ R) (g : End P)
    (f : End R) (h : ι ≫ f = g ≫ ι) (n : ℕ) :
    ι ≫ (f ^ n : End R) = (g ^ n : End P) ≫ ι := by
  induction n with
  | zero => exact (Category.comp_id ι).trans (Category.id_comp ι).symm
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc, h, Category.assoc, ih,
      Category.assoc]

/-- Powers of endomorphisms in a product category are computed componentwise. -/
theorem pi_pow_apply {J : Type*} {D : J → Type u} [∀ j, Category.{v} (D j)] {P : ∀ j, D j}
    (f : End P) (n : ℕ) (j : J) : (f ^ n : End P) j = (show End (P j) from f j) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← ih]
    rfl

end Categorification.TwoRep

namespace Categorification.Stendhal

open InductionAlong KLR TwoRep CyclotomicAction QuantumGroup

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u w u₁

section Blocks

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)

/-- The dot on the newest black strand, transported along `{i} + μ = β`, commutes with the image
of appending a black strand. -/
theorem castOp_appendedDot_commute_appendBlackOpOfEq (i : I) {μ β : Multiset I}
    (h : ({i} : Multiset I) + μ = β) (a : (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ) :
    castOp Q Λ h (op (appendedDot Q Λ i μ)) * appendBlackOpOfEq Q Λ i h a =
      appendBlackOpOfEq Q Λ i h a * castOp Q Λ h (op (appendedDot Q Λ i μ)) := by
  rw [appendBlackOpOfEq_apply, ← map_mul, ← map_mul, op_appendedDot_commute]

/-- **The dot on `Fᵢ N` is nilpotent** (Losev–Webster, arXiv:1303.1336v3, §3.2): if the dot on
the newest black strand satisfies `y ^ n = 0` in `T^λ`, the dot on `Fᵢ N` (`indDotOfEq`) has
`(n + 1)`-st power zero. -/
theorem indDotOfEq_app_pow_eq_zero (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β)
    {n : ℕ} (hn : op (appendedDot Q Λ i μ) ^ n = 0)
    (N : ModuleCat.{u} (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ) :
    (show End ((blackFOfEq Q Λ i h).obj N) from (indDotOfEq Q Λ i h).app N) ^ (n + 1) = 0 := by
  have hc := castOp_appendedDot_commute_appendBlackOpOfEq Q Λ i h
  have hn' : castOp Q Λ h (op (appendedDot Q Λ i μ)) ^ n = 0 := by
    rw [← map_pow, hn, map_zero]
  exact natMap_pow_eq_zero (intertwines_of_commute hc) hn' _
    (conjugateEquiv_symm_resAct_app hc (resDotOfEq Q Λ i h) (fun M => by subst h; rfl) N)

variable {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : UDot.WeightDatum C X Y) (Λ₀ : X)

/-- **The dot on `Fᵢ` on weight spaces is nilpotent on every object**, given a uniform
nilpotency exponent `n` of the dots on the newest black strand over the blocks of the source
weight. -/
theorem blackModDot_app_pow_eq_zero (i : I) {x y : X} (h : x + RD.iX i = y) {n : ℕ}
    (hn : ∀ β : WeightBlocks RD Λ₀ x, op (appendedDot Q Λ i β.1) ^ n = 0)
    (M : blackModWeightSpace Q Λ RD Λ₀ x) :
    (show End ((blackModE Q Λ RD Λ₀ i h).obj.obj M) from
      (blackModDot Q Λ RD Λ₀ i h).hom.app M) ^ (n + 1) = 0 := by
  funext δ
  rw [pi_pow_apply]
  refine biproduct.hom_ext' _ _ fun p => ?_
  refine (comp_pow_eq_pow_comp _ _ _
    (blockι_blockSumMap (blockSucc RD Λ₀ i h)
      (fun _ _ hβ => indDotOfEq Q Λ i (blockSucc_eq RD Λ₀ i hβ)) M p) (n + 1)).trans ?_
  refine (congrArg (· ≫ _) (indDotOfEq_app_pow_eq_zero Q Λ i _ (hn p.1) _)).trans ?_
  exact zero_comp.trans comp_zero.symm

end Blocks

section Uniform

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : UDot.WeightDatum C X Y) (Λ₀ : X)

/-- Over finitely many blocks of a weight, the dots on the newest black strand have a uniform
nilpotency exponent (Webster, arXiv:1309.3796v2, §5.1, `isNilpotent_appendedDot`). -/
theorem exists_appendedDot_pow_eq_zero_of_finite (hQ : IsRouquierQ C Q) (i : I) (x : X)
    [Finite (WeightBlocks RD Λ₀ x)] :
    ∃ n, ∀ β : WeightBlocks RD Λ₀ x, op (appendedDot Q Λ i β.1) ^ n = 0 := by
  classical
  have := Fintype.ofFinite (WeightBlocks RD Λ₀ x)
  choose m hm using fun β : WeightBlocks RD Λ₀ x =>
    (isNilpotent_appendedDot Q Λ i β.1 hQ).op
  refine ⟨Finset.univ.sup m, fun β => ?_⟩
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := m) (Finset.mem_univ β)), pow_add, hm β,
    mul_zero]

end Uniform

section Family

open DoubleDiagram KL3.Diagram StringDiagrams TensorProductCategorification

open scoped Classical

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I}
  {k : Type u} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {hQ : IsRouquierQ C Q} {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 : I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom) (hsym : KLRSymm Q)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))

/-- **The dot acts locally nilpotently in Webster's categorical action** (Losev–Webster,
arXiv:1303.1336v3, §3.2), when every weight has finitely many blocks: on every object `M` of a
weight space, the dot on `Fᵢ M` is nilpotent. The finiteness of the blocks of each weight
(`hfin`) bounds the nilpotency exponents of the dots on the newest black strand over the blocks
of the weight of `M`; it holds, for instance, when the simple roots are linearly independent
in `X`. -/
theorem blackModuleCategoricalAction_dotLocallyNilpotent
    (hfin : ∀ x : X, Finite (WeightBlocks RD Λ₀ x)) :
    (blackModuleCategoricalAction hP hwf hsym hΛ₀).DotLocallyNilpotent := by
  intro i x y h M
  have := hfin x
  obtain ⟨n, hn⟩ := exists_appendedDot_pow_eq_zero_of_finite Q Λ RD Λ₀ hQ i x
  exact ⟨n + 1, blackModDot_app_pow_eq_zero Q Λ RD Λ₀ i h hn M⟩

end Family

end Categorification.Stendhal
