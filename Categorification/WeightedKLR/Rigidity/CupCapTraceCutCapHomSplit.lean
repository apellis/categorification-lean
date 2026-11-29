/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowHomForm
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowSplit
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutMate

/-!
# Maps out of the reflected cap into `S₊ ⊗_E X`, loading by loading

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, at the cut at the `j`-th red
strand: the codomain of the Hom form `Θ_X` of the exchange map. For a module `X` over the algebra
`E` of the three blocks of `λ⁺`, let `M = S₊ ⊗_E X`.

* By the adjunction `reflectedCapHomEquiv`, `Hom_{T⁺}(K^σ, M) ≃ Hom_W(L', e · M)`.
* By Eilenberg–Watts, `M ≅ S_+(X)` as `T⁺`-modules, so `e · M ≃ e · S_+(X)` as `W`-modules
  (`windowPartEquivOfAction`, `plusTensorWindowPartEquiv`).
* By `plusWindowSplitEquiv`, `e · S_+(X) ≃ ∏_s e'_s S_+(X)`; so
  `Hom_{T⁺}(K^σ, M) ≃ ∏_s Hom_W(L', e'_s S_+(X))` (`capHomPlusPiEquiv`).
* For a loading `s` of `λ` whose red strands are out of order, `e'_s = 0`
  (`windowEndAt_redOrdered_of_not`), so only the red-ordered `s` contribute.
* For a red-ordered `s`, `plusWindowHomCut_bijective` identifies `Hom_W(L', e'_s S_+(X))` with
  `Hom_W(L', e(l_s) · 𝕊Lay^c(Res X))`, under its route hypothesis.

Altogether (`capHomPlusCut_bijective`), `h ↦ ((top ≃ e(l_s) · 𝕊Lay^c) ∘ (projection to the top) ∘
(e'_s-component of h))_s` is a bijection
`Hom_{T⁺}(K^σ, S₊ ⊗_E X) → ∏_{s red-ordered} Hom_W(L', e(l_s) · 𝕊Lay^c(Res X))`.

## Main definitions

* `Categorification.linearMapCongrRightAdd`, `Categorification.linearMapPiAddEquiv`,
* `Stendhal.CupCap.windowPartEquivOfAction`, `Stendhal.CupCap.plusTensorWindowPartEquiv`,
  `Stendhal.CupCap.capHomPlusPiEquiv`, `Stendhal.CupCap.HeadLayersRightOrthogonal`,
  `Stendhal.CupCap.capHomPlusCut`.

## Main results

* `Categorification.pi_map_bijective_of_subsingleton`,
* `Stendhal.CupCap.windowEndAt_redOrdered_of_not`,
* `Stendhal.CupCap.capHomPlusCut_bijective`.

## Route hypotheses

Those of `reflectedCapHomEquiv` (`hR`, `hP`, `hPL`, `hκ`, with `hL`), and the coinduced-layer
hypothesis of `plusWindowCorner_devissage` for every red-ordered loading
(`HeadLayersRightOrthogonal`), tracked for removal.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification

section Generic

/-- Composition with a linear equivalence, as an additive equivalence of the linear maps (over a
noncommutative ring). -/
def linearMapCongrRightAdd {R L A B : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) :
    (L →ₗ[R] A) ≃+ (L →ₗ[R] B) where
  toFun h := e.toLinearMap ∘ₗ h
  invFun h := e.symm.toLinearMap ∘ₗ h
  left_inv h := LinearMap.ext fun x => e.symm_apply_apply (h x)
  right_inv h := LinearMap.ext fun x => e.apply_symm_apply (h x)
  map_add' h h' := LinearMap.ext fun x => map_add e (h x) (h' x)

theorem linearMapCongrRightAdd_apply {R L A B : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] B) (h : L →ₗ[R] A)
    (x : L) : linearMapCongrRightAdd e h x = e (h x) :=
  rfl

/-- Linear maps into a product are families of linear maps. -/
def linearMapPiAddEquiv {R L : Type*} {ι : Type*} [Ring R] [AddCommGroup L] [Module R L]
    {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] :
    (L →ₗ[R] ∀ i, A i) ≃+ ∀ i, (L →ₗ[R] A i) where
  toFun h i := LinearMap.proj i ∘ₗ h
  invFun h := LinearMap.pi h
  left_inv _ := LinearMap.ext fun _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem linearMapPiAddEquiv_apply {R L : Type*} {ι : Type*} [Ring R] [AddCommGroup L]
    [Module R L] {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (h : L →ₗ[R] ∀ i, A i) (i : ι) (x : L) : linearMapPiAddEquiv h i x = h x i :=
  rfl

/-- **A family of bijections on the components in `p`, with subsingleton components outside
`p`, is a bijection of the products** (the components outside `p` are forgotten). -/
theorem pi_map_bijective_of_subsingleton {ι : Type*} (p : ι → Prop) {A : ι → Type*}
    [∀ i, Zero (A i)] {B : {i // p i} → Type*} (F : ∀ i : {i // p i}, A i.1 → B i)
    (hF : ∀ i, Function.Bijective (F i)) (hA : ∀ i, ¬ p i → Subsingleton (A i)) :
    Function.Bijective fun (a : ∀ i, A i) (i : {i // p i}) => F i (a i.1) := by
  classical
  refine ⟨fun a a' h => funext fun i => ?_, fun b => ?_⟩
  · by_cases hi : p i
    · exact (hF ⟨i, hi⟩).1 (congrFun h ⟨i, hi⟩)
    · exact (hA i hi).elim _ _
  · refine ⟨fun i => if hi : p i then ((hF ⟨i, hi⟩).2 (b ⟨i, hi⟩)).choose else 0,
      funext fun i => ?_⟩
    change F i (if hi : p i.1 then ((hF ⟨i.1, hi⟩).2 (b ⟨i.1, hi⟩)).choose else 0) = b i
    split_ifs with hi
    · exact ((hF ⟨i.1, hi⟩).2 (b ⟨i.1, hi⟩)).choose_spec
    · exact absurd i.2 hi

end Generic

namespace Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA MulOpposite TensorRepresented
open scoped TensorProduct DG.TensorProductOver.RightAction

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower

/-! ### The windows at loadings with reds out of order vanish -/

section Vanish

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

/-- **The red-ordered window idempotent at a loading with reds out of order is zero** in
`T^{λ⁺}`: its loadings are not red-ordered. -/
theorem windowHomAt_redOrdered_of_not {s : Seq (stendhalWeight ℓ (θ + γ))}
    (hs : ¬ IsRedOrdered s) :
    windowHomAt j hj Q Λ Λc θ γ ν₀ s (redOrderedKLR k Q Λc ν₀) = 0 := by
  rw [redOrderedKLR, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [windowHomAt_apply, insertMap_e]
  exact tensorOfKLR_e_of_not_isRedOrdered fun h => hs (isRedOrdered_of_insertSeq' _ h)

variable (X : Type) [AddCommGroup X] [Module k X] [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

theorem windowEndAt_redOrdered_of_not {s : Seq (stendhalWeight ℓ (θ + γ))}
    (hs : ¬ IsRedOrdered s) :
    windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s (redOrderedKLR k Q Λc ν₀) = 0 :=
  (congrArg (plusActionCast j hj Q Λ Λc θ γ ν₀ X hQ) (windowHomAt_redOrdered_of_not hs)).trans
    (map_zero _)

/-- **`e'_s S_+(X) = 0` for a loading `s` with reds out of order.** -/
theorem subsingleton_plusWindowCorner_of_not {s : Seq (stendhalWeight ℓ (θ + γ))}
    (hs : ¬ IsRedOrdered s) :
    Subsingleton (EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s)
      (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s (redOrderedKLR k Q Λc ν₀))
      (windowEndAt_comm X hQ s) (windowEndAt_one_mul X hQ s)) := by
  have h := windowEndAt_redOrdered_of_not (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
    (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ hs
  exact ⟨fun x y => EndCornerPart.ext (x.prop.symm.trans
    ((LinearMap.congr_fun h x.val).trans ((LinearMap.congr_fun h y.val).symm.trans y.prop)))⟩

end Vanish

/-! ### `e · M` for a module isomorphic to `S_+(X)` -/

section WindowPartEquiv

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Rc" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Tq" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)

variable (X : Type) [AddCommGroup X] [Module k X] [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "PA" => plusActionCast j hj Q Λ Λc θ γ ν₀ X hQ
set_option hygiene false in
local notation "WS" => windowSumEnd (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ
set_option hygiene false in
local notation "WSc" => windowSumEnd_comm (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ
set_option hygiene false in
local notation "WS1" => windowSumEnd_one_mul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ
set_option hygiene false in
local notation "Ered" => redOrderedKLR k Q Λc ν₀

variable {M : Type*} [AddCommGroup M] [Module Tq M]
  (φ : M ≃+ PlusStandard Q Λ Λc j hj θ ν₀ γ X hQ)
  (hφ : ∀ (t : Tq) (m : M), φ (t • m) = PA t (φ m))

include hφ in
theorem windowSumEnd_redOrdered_apply_of_action (m : WindowPart j hj Q Λ Λc (θ + γ) ν₀ M) :
    WS (Ered) (φ m.val) = φ m.val :=
  (hφ _ m.val).symm.trans (congrArg φ ((congrArg (fun t : Tq => t • m.val)
    (windowUnit_eq_windowAct (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (ν := θ + γ)
      (ν₀ := ν₀)).symm).trans m.prop))

include hφ in
theorem windowUnit_smul_symm_of_action
    (x : EndCornerPart (WS) (WS (Ered)) (WSc) (WS1)) :
    windowUnit j hj Q Λ Λc (θ + γ) ν₀ • φ.symm x.val = φ.symm x.val := by
  apply φ.injective
  rw [AddEquiv.apply_symm_apply, hφ, AddEquiv.apply_symm_apply,
    windowUnit_eq_windowAct (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (ν := θ + γ)
      (ν₀ := ν₀)]
  exact x.prop

/-- **`e · M ≃ e · S_+(X)` as `W`-modules**, for a `T^{λ⁺}`-module `M` with an additive
isomorphism `φ : M ≃ S_+(X)` intertwining the actions; `e · S_+(X)` is the corner of the
red-ordered window idempotent for the window action `x ↦ ∑_s ι_s(x)`. -/
def windowPartEquivOfAction :
    WindowPart j hj Q Λ Λc (θ + γ) ν₀ M ≃ₗ[Rc] EndCornerPart (WS) (WS (Ered)) (WSc) (WS1) where
  toFun m := EndCornerPart.mk (φ m.val) (windowSumEnd_redOrdered_apply_of_action X hQ φ hφ m)
  invFun x := WindowPart.mk (φ.symm x.val) (windowUnit_smul_symm_of_action X hQ φ hφ x)
  left_inv m := WindowPart.ext (φ.symm_apply_apply m.val)
  right_inv x := EndCornerPart.ext (φ.apply_symm_apply x.val)
  map_add' m m' := EndCornerPart.ext (map_add φ m.val m'.val)
  map_smul' _ m := EndCornerPart.ext (hφ _ m.val)

theorem windowPartEquivOfAction_val (m : WindowPart j hj Q Λ Λc (θ + γ) ν₀ M) :
    (windowPartEquivOfAction X hQ φ hφ m).val = φ m.val :=
  rfl

end WindowPartEquiv

/-! ### `S₊ ⊗_E X` -/

section Tensor

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I} (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Rc" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "PFc" => plusFactorAlgCat Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "Spb" => KappaSp j hj Q Λ Λc θ γ ν₀ hQ

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure. -/
private abbrev pfNonAssocSemiringH : NonAssocSemiring PF := Semiring.toNonAssocSemiring

attribute [local instance high] pfNonAssocSemiringH

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (as for modules over the bundled algebra). -/
private abbrev pfSemiringH : Semiring PF := Ring.toSemiring

attribute [local instance high] pfSemiringH

variable (X : Type) [AddCommGroup X] [Module PF X]

set_option hygiene false in
local notation "Xw" => PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X)
set_option hygiene false in
local notation "PTE" => plusTensorEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X

/-- **`S₊ ⊗_E X ≅ S_+(X)`** (Eilenberg–Watts, `ewEquiv`), as additive groups. -/
def plusTensorEquiv :
    DG.TensorProductOver PF Spb X ≃+ PlusStandard Q Λ Λc j hj θ ν₀ γ (Xw) hQ :=
  (ewEquiv (kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ)
    (isTensorRepresented_kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ) (ModuleCat.of PFc X)).toAddEquiv

/-- The action of `T^{λ⁺}` on `S_+(X)` as a value of the functor `S_+` is `plusActionCast`. -/
theorem kappaSpFunctor_obj_smul (t : Tp) (z : PlusStandard Q Λ Λc j hj θ ν₀ γ (Xw) hQ) :
    (t • (show (kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ).obj (ModuleCat.of PFc X) from z) :
      (kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ).obj (ModuleCat.of PFc X)) =
    plusActionCast j hj Q Λ Λc θ γ ν₀ (Xw) hQ t z := rfl

theorem plusTensorEquiv_smul (t : Tp) (m : DG.TensorProductOver PF Spb X) :
    PTE (t • m) = plusActionCast j hj Q Λ Λc θ γ ν₀ (Xw) hQ t (PTE m) :=
  ((ewEquiv (kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ)
    (isTensorRepresented_kappaSpFunctor j hj Q Λ Λc θ γ ν₀ hQ)
      (ModuleCat.of PFc X)).map_smul t m).trans
    (kappaSpFunctor_obj_smul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X t (PTE m))

/-- **`e · (S₊ ⊗_E X) ≃ e · S_+(X)` as `W`-modules.** -/
def plusTensorWindowPartEquiv :
    WindowPart j hj Q Λ Λc (θ + γ) ν₀ (DG.TensorProductOver PF Spb X) ≃ₗ[Rc]
      EndCornerPart (windowSumEnd (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
          (θ := θ) (γ := γ) (ν₀ := ν₀) (Xw) hQ)
        (windowSumEnd (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
          (γ := γ) (ν₀ := ν₀) (Xw) hQ (redOrderedKLR k Q Λc ν₀))
        (windowSumEnd_comm (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
          (γ := γ) (ν₀ := ν₀) (Xw) hQ)
        (windowSumEnd_one_mul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
          (θ := θ) (γ := γ) (ν₀ := ν₀) (Xw) hQ) :=
  windowPartEquivOfAction (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) (Xw) hQ (PTE)
    (plusTensorEquiv_smul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) hQ X)

end Tensor

/-! ### The chain -/

section Chain

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Rc" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Tp" => TensorProductAlgebra k Q (plusLabels Λ Λc j hj) ((θ + γ) + ν₀)
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "PFc" => plusFactorAlgCat Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)

/-- **The route hypothesis of `plusWindowCorner_devissage`** at the loading `s` (the
coinduced-layer hypothesis of the trace half of Webster v3, Lemma 7.19, tracked for removal):
the layers from the first on of the head-strand filtration of `e'_s S_+(N)` are right orthogonal
to `L`. -/
def HeadLayersRightOrthogonal (N : Type) [AddCommGroup N] [Module k N]
    [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) N]
    [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) N] (hQ : KLRSymm Q)
    (s : Seq (stendhalWeight ℓ (θ + γ))) (L : Type) [AddCommGroup L] [Module Rc L] : Prop :=
  ∀ m, 1 ≤ m → IsRightOrthogonal Rc L
    ((endCornerSub _ _ (windowEndAt_comm N hQ s) (windowEndAt_one_mul N hQ s)
        (plusHeadFilt j hj Q Λ Λc θ γ ν₀ N hQ s m) (plusHeadFilt_action N hQ s m)).map
      (endCornerSub _ _ (windowEndAt_comm N hQ s) (windowEndAt_one_mul N hQ s)
        (plusHeadFilt j hj Q Λ Λc θ γ ν₀ N hQ s (m + 1))
        (plusHeadFilt_action N hQ s (m + 1))).mkQ)

set_option hygiene false in
local notation "HLRO" => HeadLayersRightOrthogonal (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)

section PerLoading

variable (N : Type) [AddCommGroup N] [Module k N]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) N]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) N] (hQ : KLRSymm Q)
  (L : Type) [AddCommGroup L] [Module Rc L]

set_option hygiene false in
local notation "Epart" s => EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ N hQ s)
  (windowEndAt j hj Q Λ Λc θ γ ν₀ N hQ s (redOrderedKLR k Q Λc ν₀))
  (windowEndAt_comm N hQ s) (windowEndAt_one_mul N hQ s)

open Classical in
/-- **The Hom form of the leading layer at a red-ordered loading** `s`:
`h ↦ (top ≃ e(l_s) · 𝕊Lay^c) ∘ (projection to the top) ∘ h`, from `Hom_W(L, e'_s S_+(N))` to
`Hom_W(L, e(l_s) · 𝕊Lay^c(Res N))` (the map of `plusWindowHomCut_bijective`). -/
def plusWindowHomCut (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (h : L →ₗ[Rc] Epart s) :
    L →ₗ[Rc] CutWindowLayerCorner (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ s :=
  (plusWindowTopCutEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) N hQ s (fun _ ha _ hu => red_lt_of_lt_midPos hsr hu ha)
      (stendhalQ_symm Q (cutLabels j hj Λ) hQ) (stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ)
      hsr).toLinearMap ∘ₗ
    ((endCornerSub _ _ (windowEndAt_comm N hQ s) (windowEndAt_one_mul N hQ s)
      (plusHeadFilt j hj Q Λ Λc θ γ ν₀ N hQ s 1) (plusHeadFilt_action N hQ s 1)).mkQ ∘ₗ h)

theorem plusWindowHomCut_bijective' (s : Seq (stendhalWeight ℓ (θ + γ))) (hsr : IsRedOrdered s)
    (hlay : HLRO N hQ s L) :
    Function.Bijective (plusWindowHomCut (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ L s hsr) := by
  classical
  exact plusWindowHomCut_bijective (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ s (fun _ ha _ hu => red_lt_of_lt_midPos hsr hu ha)
    (stendhalQ_symm Q (cutLabels j hj Λ) hQ) (stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ)
    hsr L hlay

/-- **From the family over all loadings to the red-ordered ones**:
`(h_s)_s ↦ (plusWindowHomCut h_s)_{s red-ordered}`. -/
def plusWindowHomCutFamily (h : ∀ s : Seq (stendhalWeight ℓ (θ + γ)), L →ₗ[Rc] Epart s)
    (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) :
    L →ₗ[Rc] CutWindowLayerCorner (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ s.1 :=
  plusWindowHomCut (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
    (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ L s.1 s.2 (h s.1)

/-- **The family form is bijective**, under the route hypothesis at every red-ordered
loading; the loadings with reds out of order contribute nothing
(`subsingleton_plusWindowCorner_of_not`). -/
theorem plusWindowHomCutFamily_bijective
    (hlay : ∀ s : Seq (stendhalWeight ℓ (θ + γ)), IsRedOrdered s →
      HLRO N hQ s L) :
    Function.Bijective (plusWindowHomCutFamily (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ L) :=
  pi_map_bijective_of_subsingleton (fun s : Seq (stendhalWeight ℓ (θ + γ)) => IsRedOrdered s)
    (A := fun s => L →ₗ[Rc] Epart s)
    (fun s => plusWindowHomCut (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ L s.1 s.2)
    (fun s => plusWindowHomCut_bijective' (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ L s.1 s.2 (hlay s.1 s.2))
    (fun s hs => by
      have := subsingleton_plusWindowCorner_of_not (j := j) (hj := hj) (Q := Q) (Λ := Λ)
        (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) N hQ hs
      exact ⟨fun f g => LinearMap.ext fun _ => Subsingleton.elim _ _⟩)

end PerLoading

variable (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L']
  [Module (TensorProductAlgebra k Q Λc ν₀) L'] [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L']

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure. -/
private abbrev pfNonAssocSemiringC : NonAssocSemiring PF := Semiring.toNonAssocSemiring

attribute [local instance high] pfNonAssocSemiringC

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (as for modules over the bundled algebra). -/
private abbrev pfSemiringC : Semiring PF := Ring.toSemiring

attribute [local instance high] pfSemiringC

set_option hygiene false in
local notation "Kσ" => ReflectedCap j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L')
set_option hygiene false in
local notation "Spb" => KappaSp j hj Q Λ Λc θ γ ν₀ hQ

variable {hL : ∀ (w : Seq (stendhalWeight 2 ν₀)) (v : CapCoef Q Λc ν₀ L'), ¬ IsCapGood ν₀ w →
    op (cupMap k Q Λc ν₀ (KLRAlgebra.e w)) • v = 0}
  (hR : MidKLRRel j hj Q Λ Λc (θ + γ) ν₀ (CapCoef Q Λc ν₀ L') hL)
  (hP : PullOff k Q Λc ν₀ (CapCoef Q Λc ν₀ L')) (hPL : PullOffLeft k Q Λc ν₀ (CapCoef Q Λc ν₀ L'))
  (hκ : ∀ i, IsUnit (cupScalar Q ν₀ i))
  (X : Type) [AddCommGroup X] [Module PF X]

set_option hygiene false in
local notation "Xw" => PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X)
set_option hygiene false in
local notation "Mx" => DG.TensorProductOver PF Spb X

/-- **Maps out of the reflected cap into `S₊ ⊗_E X`, loading by loading** (Webster v3,
Lemma 7.19, trace half): `Hom_{T⁺}(K^σ, S₊ ⊗_E X) ≃ ∏_s Hom_W(L', e'_s S_+(X))`, the
composite of the adjunction `reflectedCapHomEquiv`, Eilenberg–Watts
(`plusTensorWindowPartEquiv`) and the splitting `plusWindowSplitEquiv`.

Route hypotheses: those of `reflectedCapHomEquiv`. -/
def capHomPlusPiEquiv :
    (Kσ →ₗ[Tp] Mx) ≃+ ∀ s : Seq (stendhalWeight ℓ (θ + γ)),
      (WindowCoef Q Λc ν₀ L' →ₗ[Rc] EndCornerPart (windowEndAt j hj Q Λ Λc θ γ ν₀ (Xw) hQ s)
        (windowEndAt j hj Q Λ Λc θ γ ν₀ (Xw) hQ s (redOrderedKLR k Q Λc ν₀))
        (windowEndAt_comm (Xw) hQ s) (windowEndAt_one_mul (Xw) hQ s)) :=
  ((reflectedCapHomEquiv (M := Mx) hR hP hPL hκ).trans
    (linearMapCongrRightAdd
      ((plusTensorWindowPartEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
          (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X).trans
        (plusWindowSplitEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
          (θ := θ) (γ := γ) (ν₀ := ν₀) (Xw) hQ)))).trans linearMapPiAddEquiv

/-- **The codomain of `Θ_X`, loading by loading** (Webster v3, Lemma 7.19, trace half, at the
cut): `h ↦ ((top ≃ e(l_s) · 𝕊Lay^c) ∘ (projection to the top) ∘ (e'_s-component of h))_s` for the
red-ordered loadings `s`. -/
def capHomPlusCut (h : Kσ →ₗ[Tp] Mx) (s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}) :
    WindowCoef Q Λc ν₀ L' →ₗ[Rc] CutWindowLayerCorner (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
      (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) (Xw) hQ s.1 :=
  plusWindowHomCutFamily (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
    (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) (Xw) hQ (WindowCoef Q Λc ν₀ L')
    (capHomPlusPiEquiv hQ L' hR hP hPL hκ X h) s

omit [IsScalarTower k (TensorProductAlgebra k Q Λc ν₀) L'] in
/-- **`Hom_{T⁺}(K^σ, S₊ ⊗_E X) ≃ ∏_{s red-ordered} Hom_W(L', e(l_s) · 𝕊Lay^c(Res X))`**
(Webster v3, Lemma 7.19, trace half, at the cut: the codomain of the Hom form `Θ_X` of the
exchange map).

Intermediate statement. Route hypotheses: those of `reflectedCapHomEquiv` (`hR`, `hP`, `hPL`,
`hκ`, with `hL`) and the coinduced-layer hypothesis `HeadLayersRightOrthogonal` at every
red-ordered loading (`hlay`, inherited from `plusWindowCorner_devissage`, tracked for removal). -/
theorem capHomPlusCut_bijective
    (hlay : ∀ s : Seq (stendhalWeight ℓ (θ + γ)), IsRedOrdered s →
      HLRO (Xw) hQ s (WindowCoef Q Λc ν₀ L')) :
    Function.Bijective (capHomPlusCut hQ L' hR hP hPL hκ X) :=
  (plusWindowHomCutFamily_bijective (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
    (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) (Xw) hQ (WindowCoef Q Λc ν₀ L') hlay).comp
    (capHomPlusPiEquiv hQ L' hR hP hPL hκ X).bijective

end Chain

end Stendhal.CupCap

end Categorification
