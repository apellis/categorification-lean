/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutResLoadingSplit
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutExchange

/-!
# The domain of the Hom form of the exchange map, loading by loading

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, at the cut at the `j`-th red
strand: the domain side (steps D1–D3) of the comparison of the Hom form
`Θ_X : S ⊗_D Hom_E(K_b, X) → Hom_{T⁺}(K^σ, S₊ ⊗_E X)` of the exchange map with `capHomPlusCut`.

For an `E`-module `X`, the map

`Δ_X : S ⊗_D Hom_E(K_b, X) → Hom_W(L', S_cut(Res X))`, `s ⊗ g ↦ (v ↦ s ⊗ g(1 ⊠ v))`

(through Eilenberg–Watts `S ⊗_D Res X ≅ S_cut(Res X)`) is well defined and `W`-linear in `v`
(`cutResTensorHom`). It is bijective (`cutResTensorHom_bijective`): its inverse is
`h ↦ ∑_i e_i ⊗ (d ⊠ v ↦ d · ev_{φ_i}(h v))` for a dual basis `(e_i, φ_i)` of the finitely
generated projective right `D`-module `S`. This combines the extension of scalars along
`W → E` (`Hom_E(D ⊠ L', X) = Hom_W(L', Res X)`, D1), the exchange of `S ⊗_D -` with `Hom_W(L', -)`
for `S` finitely generated projective (D2) and Eilenberg–Watts (D3). With `cutResLoadingHomEquiv`
(D4) it identifies the domain of `Θ_X` with `∏_{s red-ordered} Hom_W(L', e(l_s) · 𝕊Lay^c(Res X))`,
the target of `capHomPlusCut`.

No new hypothesis.

## Main definitions

* `Stendhal.CupCap.cutResTensorEquiv`, `Stendhal.CupCap.cutResTensorHom`,
  `Stendhal.CupCap.cutResTensorInv`.

## Main results

* `Stendhal.CupCap.cutResTensorHom_bijective`, `Stendhal.CupCap.cutResLoadingTensorHom_bijective`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.Stendhal.CupCap

open CategoryTheory KLR KLRAlgebra TypeA MulOpposite TensorRepresented
open scoped TensorProduct DG.TensorProductOver.RightAction

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] moduleCatScalars moduleCatScalars_isScalarTower


section Generic

variable {D : Type} [Ring D] {S : Type} [AddCommGroup S] [Module Dᵐᵒᵖ S]
  [Module.Projective Dᵐᵒᵖ S] [Module.Finite Dᵐᵒᵖ S] {Y : Type} [AddCommGroup Y] [Module D Y]

/-- **The dual basis on a tensor product**: `t = ∑_i e_i ⊗ ev_{φ_i}(t)` in `S ⊗_D Y`. -/
theorem sum_tmul_dualEv (t : DG.TensorProductOver D S Y) :
    ∑ i, DG.TensorProductOver.tmul D (RightDualModule.dualBasisVec D S i)
      (TensorMate.dualEv Y (RightDualModule.dualBasisCoord D S i) t) = t := by
  induction t using DG.TensorProductOver.induction_on with
  | zero => simp only [map_zero, DG.TensorProductOver.tmul_zero, Finset.sum_const_zero]
  | tmul p y =>
    simp only [TensorMate.dualEv_tmul]
    conv_rhs => rw [← RightDualModule.sum_dualBasis D S p, TensorMate.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← DG.TensorProductOver.op_smul_tmul, op_unop]
  | add t t' ht ht' =>
    simp only [map_add, DG.TensorProductOver.tmul_add, Finset.sum_add_distrib, ht, ht']

omit [Module.Projective Dᵐᵒᵖ S] [Module.Finite Dᵐᵒᵖ S] in
/-- The evaluation commutes with maps of `D`-modules. -/
theorem dualEv_map {Y' : Type} [AddCommGroup Y'] [Module D Y'] (f : Y →ₗ[D] Y')
    (φ : RightDualModule D S) (t : DG.TensorProductOver D S Y) :
    TensorMate.dualEv Y' φ (DG.TensorProductOver.map LinearMap.id f t) =
      f (TensorMate.dualEv Y φ t) := by
  induction t using DG.TensorProductOver.induction_on with
  | zero => simp only [map_zero]
  | tmul p y =>
    rw [DG.TensorProductOver.map_tmul, TensorMate.dualEv_tmul, TensorMate.dualEv_tmul,
      LinearMap.map_smul]
    rfl
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

end Generic

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Dc" => cutFactorAlgebra Q (cutLabels j hj Λ) θ γ
set_option hygiene false in
local notation "Tc" => TensorProductAlgebra k Q Λ (θ + γ)
set_option hygiene false in
local notation "PF" => PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "PFc" => plusFactorAlgCat Q Λ Λc j hj θ ν₀ γ
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "Bm" => TensorProductAlgebra k Q Λc ν₀

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure. -/
private abbrev pfNonAssocSemiringT : NonAssocSemiring PF := Semiring.toNonAssocSemiring

attribute [local instance high] pfNonAssocSemiringT

/-- The semiring structure of the algebra of the three blocks of `λ⁺`, through its ring
structure (as for modules over the bundled algebra). -/
private abbrev pfSemiringT : Semiring PF := Ring.toSemiring

attribute [local instance high] pfSemiringT

variable (hQ : KLRSymm Q)
  (L' : Type) [AddCommGroup L'] [Module k L'] [Module Bm L'] [IsScalarTower k Bm L']

set_option hygiene false in
local notation "Sb" => KappaS j hj Q Λ θ γ hQ
set_option hygiene false in
local notation "Kb" => KappaKb j hj Q Λ Λc θ γ ν₀ L'

/-! ### The spectator module `K_b = D ⊠ L'` -/

/-- The outer blocks act on `d ⊠ v` through `d`. -/
theorem plusOuterIncl_smul_midSpectTmul (d' d : Dc) (v : L') :
    (plusOuterIncl j hj Q Λ Λc θ γ ν₀ d' • (show Kb from midSpectTmul (k := k) d v) : Kb) =
      (show Kb from midSpectTmul (k := k) (d' * d) v) := by
  induction d' using TensorProduct.inductionOn with
  | tmul a c =>
    rw [plusOuterIncl_tmul]
    refine (midSpect_tmul_smul (A := TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) θ)
      (C := TensorProductAlgebra k Q (plusTailLabels Λ j hj) γ) a (1 : Bm) c d v).trans ?_
    rw [one_smul]
    rfl
  | add x y hx hy =>
    rw [map_add, add_smul, hx, hy, add_mul]
    exact (TensorProduct.add_tmul _ _ _).symm

/-- The middle block acts on `d ⊠ v` through `v`. -/
theorem plusMid_smul_midSpectTmul (u : Bm) (d : Dc) (v : L') :
    ((((1 : TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) θ) ⊗ₜ
        (u ⊗ₜ (1 : TensorProductAlgebra k Q (plusTailLabels Λ j hj) γ))) : PF) •
        (show Kb from midSpectTmul (k := k) d v) : Kb) =
      (show Kb from midSpectTmul (k := k) d (u • v)) := by
  refine (midSpect_tmul_smul (A := TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) θ)
    (C := TensorProductAlgebra k Q (plusTailLabels Λ j hj) γ) 1 u 1 d v).trans ?_
  rw [← Algebra.TensorProduct.one_def, one_smul]

/-! ### `Δ_X` -/

variable (X : Type) [AddCommGroup X] [Module PF X]

set_option hygiene false in
local notation "Xw" => PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X)
set_option hygiene false in
local notation "Rx" => PlusRes j hj Q Λ Λc θ γ ν₀ (PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X))
set_option hygiene false in
local notation "Yc" => ModuleCat.of Dc
  (PlusRes j hj Q Λ Λc θ γ ν₀ (PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X)))
set_option hygiene false in
local notation "CRS" => CutResStd j hj Q Λ Λc θ γ ν₀
  (PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X)) hQ
set_option hygiene false in
local notation "KbH" => TensorMate.KbHom Dc PF Kb X
set_option hygiene false in
local notation "PM" => plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
  (γ := γ) (ν₀ := ν₀) (PlusWrap Q Λ Λc j hj θ ν₀ γ (ModuleCat.of PFc X))

/-- **Eilenberg–Watts at `Res X`** (step D3): `S ⊗_D Res X ≅ S_cut(Res X)`. -/
def cutResTensorEquiv : DG.TensorProductOver Dc Sb (Yc) ≃+ CRS :=
  (ewEquiv (kappaSFunctor j hj Q Λ θ γ hQ) (isTensorRepresented_kappaSFunctor j hj Q Λ θ γ hQ)
    (Yc)).toAddEquiv

set_option hygiene false in
local notation "CTE" => cutResTensorEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X

/-- `S ⊗_D Res X ≅ S_cut(Res X)` intertwines the maps induced by a map `f` of `D`-modules. -/
theorem cutResTensorEquiv_map (f : Rx →ₗ[Dc] Rx) (t : DG.TensorProductOver Dc Sb (Yc)) :
    CTE (DG.TensorProductOver.map LinearMap.id f t) =
      (cutStandardMap Q (cutLabels j hj Λ) θ γ f (show CutStandard Q (cutLabels j hj Λ) θ γ Rx
        from CTE t) : CutStandard Q (cutLabels j hj Λ) θ γ Rx) :=
  (ewEquiv_natural (kappaSFunctor j hj Q Λ θ γ hQ)
    (isTensorRepresented_kappaSFunctor j hj Q Λ θ γ hQ) (ModuleCat.ofHom f) t).symm

/-- `g(1 ⊠ v) ∈ Res X`. -/
def kbUnitEval (g : KbH) (v : L') : Rx :=
  (g (show Kb from midSpectTmul (k := k) (1 : Dc) v) : X)

set_option hygiene false in
local notation "RU" => kbUnitEval (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) L' X

theorem kbUnitEval_add_left (g g' : KbH) (v : L') : RU (g + g') v = RU g v + RU g' v :=
  rfl

theorem kbUnitEval_add_right (g : KbH) (v v' : L') : RU g (v + v') = RU g v + RU g v' := by
  change g (show Kb from midSpectTmul (k := k) (1 : Dc) (v + v')) = _
  rw [show (show Kb from midSpectTmul (k := k) (1 : Dc) (v + v')) =
    (show Kb from midSpectTmul (k := k) (1 : Dc) v) +
      (show Kb from midSpectTmul (k := k) (1 : Dc) v') from TensorProduct.tmul_add _ _ _,
    map_add]
  rfl

theorem kbUnitEval_smul (g : KbH) (u : Bm) (v : L') : RU g (u • v) = PM u (RU g v) := by
  change g (show Kb from midSpectTmul (k := k) (1 : Dc) (u • v)) = _
  rw [← plusMid_smul_midSpectTmul, LinearMap.map_smul]
  rfl

theorem kbUnitEval_op_smul (g : KbH) (d : Dc) (v : L') : RU (d • g) v = d • RU g v := by
  change g (op d • (show Kb from midSpectTmul (k := k) (1 : Dc) v)) =
    (plusOuterIncl j hj Q Λ Λc θ γ ν₀ d • g (show Kb from midSpectTmul (k := k) (1 : Dc) v) : X)
  rw [← LinearMap.map_smul, plusOuterIncl_smul_midSpectTmul, mul_one]
  exact congrArg g ((kb_op_smul_tmul j hj Q Λ Λc θ γ ν₀ L' (op d) 1 v).trans
    (congrArg (fun x : Dc => (show Kb from midSpectTmul (k := k) x v)) (one_mul d)))

/-- `v ↦ s ⊗ g(1 ⊠ v)`, from `L'` to `S_cut(Res X)` (through Eilenberg–Watts). -/
def deltaGen (s : Sb) (g : KbH) : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS where
  toFun v := CTE (DG.TensorProductOver.tmul Dc s (RU g (ofWindowCoef v)))
  map_add' v v' := by
    change CTE (DG.TensorProductOver.tmul Dc s (RU g (ofWindowCoef v + ofWindowCoef v'))) = _
    rw [kbUnitEval_add_right, DG.TensorProductOver.tmul_add, map_add]
  map_smul' w v := by
    have h1 : RU g (tensorOfKLR Q Λc ν₀ w • ofWindowCoef v) =
        PM (tensorOfKLR Q Λc ν₀ w) (RU g (ofWindowCoef v)) :=
      kbUnitEval_smul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
        (γ := γ) (ν₀ := ν₀) L' X g _ _
    have h2 : DG.TensorProductOver.tmul Dc s (PM (tensorOfKLR Q Λc ν₀ w)
        (RU g (ofWindowCoef v))) = DG.TensorProductOver.map LinearMap.id
          (PM (tensorOfKLR Q Λc ν₀ w)) (DG.TensorProductOver.tmul Dc s
            (RU g (ofWindowCoef v))) :=
      (DG.TensorProductOver.map_tmul LinearMap.id _ s _).symm
    have h3 := cutResTensorEquiv_map (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X (PM (tensorOfKLR Q Λc ν₀ w))
      (DG.TensorProductOver.tmul Dc s (RU g (ofWindowCoef v)))
    exact (congrArg (fun y => CTE (DG.TensorProductOver.tmul Dc s y)) h1).trans
      ((congrArg CTE h2).trans h3)

set_option hygiene false in
local notation "DG'" => deltaGen (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X

theorem deltaGen_apply (s : Sb) (g : KbH) (v : WindowCoef Q Λc ν₀ L') :
    DG' s g v = CTE (DG.TensorProductOver.tmul Dc s (RU g (ofWindowCoef v))) :=
  rfl

/-- The bi-additive map `(s, g) ↦ deltaGen s g`. -/
def deltaBil : Sb →+ KbH →+ (WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) :=
  AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (DG' s) fun g g' => LinearMap.ext fun v =>
      (congrArg CTE (DG.TensorProductOver.tmul_add s (RU g (ofWindowCoef v))
        (RU g' (ofWindowCoef v)))).trans (map_add CTE _ _))
    fun s s' => AddMonoidHom.ext fun g => LinearMap.ext fun v =>
      (congrArg CTE (DG.TensorProductOver.add_tmul s s' (RU g (ofWindowCoef v)))).trans
        (map_add CTE _ _)

set_option hygiene false in
local notation "DB" => deltaBil (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X

theorem deltaBil_balanced (d : Dc) (s : Sb) (g : KbH) : DB (op d • s) g = DB s (d • g) :=
  LinearMap.ext fun v =>
    (congrArg CTE (DG.TensorProductOver.op_smul_tmul d s (RU g (ofWindowCoef v)))).trans
      (congrArg (fun y => CTE (DG.TensorProductOver.tmul Dc s y))
        (kbUnitEval_op_smul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
          (γ := γ) (ν₀ := ν₀) L' X g d (ofWindowCoef v)).symm)

/-- **`Δ_X : S ⊗_D Hom_E(K_b, X) → Hom_W(L', S_cut(Res X))`**, `s ⊗ g ↦ (v ↦ s ⊗ g(1 ⊠ v))`
(Webster v3, Lemma 7.19, trace half, at the cut: steps D1–D3). -/
def cutResTensorHom :
    DG.TensorProductOver Dc Sb KbH →+ (WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) :=
  DG.TensorProductOver.lift (DB) (deltaBil_balanced (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
    (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X)

set_option hygiene false in
local notation "Δ" => cutResTensorHom (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X

theorem cutResTensorHom_tmul (s : Sb) (g : KbH) (v : WindowCoef Q Λc ν₀ L') :
    Δ (DG.TensorProductOver.tmul Dc s g) v =
      CTE (DG.TensorProductOver.tmul Dc s (RU g (ofWindowCoef v))) :=
  rfl

/-! ### The inverse of `Δ_X` -/

theorem tensorOfKLR_exists (u : Bm) : ∃ w : Rw, tensorOfKLR Q Λc ν₀ w = u := by
  obtain ⟨c, rfl⟩ := (show Function.Surjective (TensorProductAlgebra.mk Q Λc ν₀) from
    RingCon.mkₐ_surjective _) u
  obtain ⟨b, rfl⟩ := orderProjection_surjective Q Λc ν₀ c
  obtain ⟨z, rfl⟩ := StendhalAlgebraAllOrders.ofKLR_surjective b
  exact ⟨z, rfl⟩

set_option hygiene false in
local notation "eS" => RightDualModule.dualBasisVec Dc Sb
set_option hygiene false in
local notation "φS" => RightDualModule.dualBasisCoord Dc Sb

/-- `ev_{φ_i}`, from `S_cut(Res X) ≅ S ⊗_D Res X` to `Res X`. -/
def cutResCoord (i : Fin (RightDualModule.dualRank Dc Sb)) (z : CRS) : Rx :=
  TensorMate.dualEv (Yc) (φS i) ((CTE).symm z)

set_option hygiene false in
local notation "CC" => cutResCoord (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X

theorem cutResCoord_add (i : Fin (RightDualModule.dualRank Dc Sb)) (z z' : CRS) :
    CC i (z + z') = CC i z + CC i z' :=
  (congrArg (TensorMate.dualEv (Yc) (φS i)) (map_add (CTE).symm z z')).trans (map_add _ _ _)

theorem cutResCoord_tmul (i : Fin (RightDualModule.dualRank Dc Sb)) (p : Sb) (y : Rx) :
    CC i (CTE (DG.TensorProductOver.tmul Dc p y)) = unop (φS i p) • y :=
  congrArg (TensorMate.dualEv (Yc) (φS i)) ((CTE).symm_apply_apply _)

theorem cutResCoord_map (i : Fin (RightDualModule.dualRank Dc Sb)) (f : Rx →ₗ[Dc] Rx)
    (z : CRS) :
    CC i (cutStandardMap Q (cutLabels j hj Λ) θ γ f
      (show CutStandard Q (cutLabels j hj Λ) θ γ Rx from z) : CRS) = f (CC i z) := by
  have h := cutResTensorEquiv_map (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X f ((CTE).symm z)
  rw [(CTE).apply_symm_apply] at h
  have h' : (CTE).symm (cutStandardMap Q (cutLabels j hj Λ) θ γ f
      (show CutStandard Q (cutLabels j hj Λ) θ γ Rx from z) : CRS) =
      DG.TensorProductOver.map LinearMap.id f ((CTE).symm z) :=
    ((CTE).symm_apply_eq).2 h.symm
  exact (congrArg (TensorMate.dualEv (Yc) (φS i)) h').trans (dualEv_map f (φS i) _)

theorem sum_cutResCoord (z : CRS) :
    ∑ i, CTE (DG.TensorProductOver.tmul Dc (eS i) (CC i z)) = z := by
  rw [← map_sum]
  exact (congrArg CTE (sum_tmul_dualEv ((CTE).symm z))).trans ((CTE).apply_symm_apply z)

variable {X}

omit [Module k L'] [IsScalarTower k Bm L'] in
/-- `ev_{φ_i} ∘ h` intertwines the middle block. -/
theorem cutResCoord_hom_smul (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS)
    (i : Fin (RightDualModule.dualRank Dc Sb)) (u : Bm) (v : L') :
    CC i (h (toWindowCoef (u • v))) = PM u (CC i (h (toWindowCoef v))) := by
  obtain ⟨w, rfl⟩ := tensorOfKLR_exists (k := k) (Q := Q) (Λc := Λc) (ν₀ := ν₀) u
  have h1 : h (toWindowCoef (tensorOfKLR Q Λc ν₀ w • v)) = w • h (toWindowCoef v) :=
    h.map_smul w (toWindowCoef v)
  exact (congrArg (CC i) h1).trans (cutResCoord_map hQ X i _ _)

set_option hygiene false in
local notation "PO" => plusOuterIncl j hj Q Λ Λc θ γ ν₀
set_option hygiene false in
local notation "MID" u => ((((1 : TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) θ) ⊗ₜ
  (u ⊗ₜ (1 : TensorProductAlgebra k Q (plusTailLabels Λ j hj) γ))) : PF))

theorem one_tmul_algebraMap_tmul_one (c : k) :
    (MID (algebraMap k Bm c)) = algebraMap k PF c := by
  rw [Algebra.algebraMap_eq_smul_one (A := Bm), Algebra.algebraMap_eq_smul_one (A := PF),
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
    ← Algebra.TensorProduct.one_def]

theorem plusOuterIncl_tmul_mul_mid (a : TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) θ)
    (c : TensorProductAlgebra k Q (plusTailLabels Λ j hj) γ) (u : Bm) :
    PO (a ⊗ₜ c) * (MID u) = (a ⊗ₜ (u ⊗ₜ c) : PF) := by
  rw [plusOuterIncl_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one]

variable (X) in
/-- The bi-additive map `(d, v) ↦ d · ev_{φ_i}(h v)`. -/
def coordBil (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) (i : Fin (RightDualModule.dualRank Dc Sb)) :
    Dc →+ L' →+ X :=
  AddMonoidHom.mk' (fun d => AddMonoidHom.mk'
      (fun v => (PO d • (show X from CC i (h (toWindowCoef v))) : X)) fun v v' =>
        (congrArg (fun z => (PO d • (show X from CC i z) : X))
          (map_add h (toWindowCoef v) (toWindowCoef v'))).trans
        ((congrArg (fun y : Rx => (PO d • (show X from y) : X))
          (cutResCoord_add (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
            (γ := γ) (ν₀ := ν₀) hQ X i (h (toWindowCoef v)) (h (toWindowCoef v')))).trans
          (smul_add (PO d) (show X from CC i (h (toWindowCoef v)))
            (show X from CC i (h (toWindowCoef v'))))))
    fun d d' => AddMonoidHom.ext fun v =>
      (congrArg (fun x : PF => (x • (show X from CC i (h (toWindowCoef v))) : X))
        (map_add (PO) d d')).trans (add_smul _ _ _)

set_option hygiene false in
local notation "CB" => coordBil (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X

omit [Module k L'] [IsScalarTower k Bm L'] in
theorem coordBil_apply (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS)
    (i : Fin (RightDualModule.dualRank Dc Sb)) (d : Dc) (v : L') :
    CB h i d v = (PO d • (show X from CC i (h (toWindowCoef v))) : X) :=
  rfl

theorem coordBil_balanced (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS)
    (i : Fin (RightDualModule.dualRank Dc Sb)) (c : k) (d : Dc) (v : L') :
    CB h i (c • d) v = CB h i d (c • v) := by
  rw [coordBil_apply, coordBil_apply, ← _root_.algebraMap_smul (Bm) c v,
    cutResCoord_hom_smul hQ L' h i (algebraMap k Bm c) v, map_smul]
  refine (congrArg (fun x : PF => (x • (show X from CC i (h (toWindowCoef v))) : X))
    (Algebra.smul_def c (PO d))).trans ?_
  change ((algebraMap k PF c * PO d) • (show X from CC i (h (toWindowCoef v))) : X) =
    (PO d • ((MID (algebraMap k Bm c)) • (show X from CC i (h (toWindowCoef v)))) : X)
  rw [one_tmul_algebraMap_tmul_one, smul_smul, Algebra.commutes]

variable (X) in
/-- The additive map `d ⊠ v ↦ d · ev_{φ_i}(h v)` on `K_b`. -/
def coordAdd (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) (i : Fin (RightDualModule.dualRank Dc Sb)) :
    Kb →+ X :=
  TensorProduct.liftAddHom (CB h i) (coordBil_balanced hQ L' h i)

set_option hygiene false in
local notation "CA" => coordAdd (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X

theorem coordAdd_tmul (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS)
    (i : Fin (RightDualModule.dualRank Dc Sb)) (d : Dc) (v : L') :
    CA h i (show Kb from midSpectTmul (k := k) d v) =
      (PO d • (show X from CC i (h (toWindowCoef v))) : X) :=
  rfl

/-- `d ⊠ v ↦ d · ev_{φ_i}(h v)` is linear over the three blocks of `λ⁺`. -/
theorem coordAdd_smul (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS)
    (i : Fin (RightDualModule.dualRank Dc Sb)) (x : PF) (z : Kb) :
    CA h i (x • z) = x • CA h i z := by
  refine TensorProduct.inductionOn (motive := fun z : Dc ⊗[k] L' =>
    CA h i (x • (show Kb from z)) = x • CA h i (show Kb from z)) z ?_ ?_
  · intro d v
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' =>
      rw [add_smul, map_add, hx, hx', add_smul]
    | tmul a y =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' =>
        rw [TensorProduct.tmul_add, add_smul, map_add, hy, hy', add_smul]
      | tmul u c =>
        have h1 := midSpect_tmul_smul (k := k) (A := TensorProductAlgebra k Q (Λ ∘ Fin.castLE hj) θ)
          (C := TensorProductAlgebra k Q (plusTailLabels Λ j hj) γ) a u c d v
        refine (congrArg (CA h i) h1).trans ?_
        refine (coordAdd_tmul hQ L' h i _ (u • v)).trans ?_
        rw [cutResCoord_hom_smul hQ L' h i u v]
        change (PO ((a ⊗ₜ c : Dc) * d) • ((MID u) • (show X from CC i (h (toWindowCoef v)))) :
          X) = ((a ⊗ₜ (u ⊗ₜ c) : PF) • (PO d • (show X from CC i (h (toWindowCoef v)))) : X)
        rw [smul_smul, smul_smul, map_mul, mul_assoc, ← plusMid_mul_plusOuterIncl, ← mul_assoc,
          plusOuterIncl_tmul_mul_mid]
  · intro z z' hz hz'
    exact (congrArg (CA h i) (smul_add x (show Kb from z) (show Kb from z'))).trans
      ((map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
        ((smul_add x _ _).symm.trans (congrArg (x • ·) (map_add _ _ _).symm))))

variable (X) in
/-- `g_i ∈ Hom_E(K_b, X)`, `d ⊠ v ↦ d · ev_{φ_i}(h v)`. -/
def coordHom (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) (i : Fin (RightDualModule.dualRank Dc Sb)) :
    KbH :=
  TensorMate.KbHom.of
    { toFun := CA h i
      map_add' := map_add (CA h i)
      map_smul' := coordAdd_smul hQ L' h i }

set_option hygiene false in
local notation "CH" => coordHom (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
  (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X

theorem coordHom_tmul (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS)
    (i : Fin (RightDualModule.dualRank Dc Sb)) (d : Dc) (v : L') :
    CH h i (show Kb from midSpectTmul (k := k) d v) =
      (PO d • (show X from CC i (h (toWindowCoef v))) : X) :=
  rfl

theorem kbUnitEval_coordHom (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS)
    (i : Fin (RightDualModule.dualRank Dc Sb)) (v : L') :
    RU (CH h i) v = CC i (h (toWindowCoef v)) := by
  change (PO 1 • (show X from CC i (h (toWindowCoef v))) : X) = _
  rw [map_one, one_smul]

theorem coordHom_deltaGen (s : Sb) (g : KbH) (i : Fin (RightDualModule.dualRank Dc Sb)) :
    CH (DG' s g) i = unop (φS i s) • g := by
  refine TensorMate.KbHom.ext fun z => ?_
  refine TensorProduct.inductionOn (motive := fun z : Dc ⊗[k] L' =>
    CH (DG' s g) i (show Kb from z) = (unop (φS i s) • g) (show Kb from z)) z ?_ ?_
  · intro d v
    refine (coordHom_tmul hQ L' (DG' s g) i d v).trans ?_
    rw [deltaGen_apply, cutResCoord_tmul]
    change (PO d • (PO (unop (φS i s)) • (show X from RU g v)) : X) =
      g (op (unop (φS i s)) • (show Kb from midSpectTmul (k := k) d v))
    rw [kb_op_smul_tmul, unop_op]
    change (PO d • (PO (unop (φS i s)) •
      g (show Kb from midSpectTmul (k := k) (1 : Dc) v)) : X) = _
    rw [← LinearMap.map_smul_of_tower, ← LinearMap.map_smul_of_tower,
      plusOuterIncl_smul_midSpectTmul, plusOuterIncl_smul_midSpectTmul, mul_one]
  · intro z z' hz hz'
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ _ _).symm)

variable (X) in
/-- **The inverse of `Δ_X`**: `h ↦ ∑_i e_i ⊗ g_i` with `g_i(d ⊠ v) = d · ev_{φ_i}(h v)`. -/
def cutResTensorInv (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) : DG.TensorProductOver Dc Sb KbH :=
  ∑ i, DG.TensorProductOver.tmul Dc (eS i) (CH h i)

set_option hygiene false in
local notation "ΔI" => cutResTensorInv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) hQ L' X

theorem cutResTensorHom_inv (h : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) : Δ (ΔI h) = h := by
  refine LinearMap.ext fun v => ?_
  change Δ (∑ i, DG.TensorProductOver.tmul Dc (eS i) (CH h i)) v = h v
  rw [map_sum, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (sum_cutResCoord hQ X (h v))
  exact (cutResTensorHom_tmul hQ L' X (eS i) (CH h i) v).trans
    (congrArg (fun y => CTE (DG.TensorProductOver.tmul Dc (eS i) y))
      (kbUnitEval_coordHom hQ L' h i (ofWindowCoef v)))

theorem cutResTensorInv_hom (t : DG.TensorProductOver Dc Sb KbH) : ΔI (Δ t) = t := by
  induction t using DG.TensorProductOver.induction_on with
  | zero =>
    change ∑ i, DG.TensorProductOver.tmul Dc (eS i) (CH (Δ 0) i) = 0
    rw [map_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : CH 0 i = 0 := TensorMate.KbHom.ext fun z => by
      refine TensorProduct.inductionOn (motive := fun z : Dc ⊗[k] L' =>
        CH 0 i (show Kb from z) = (0 : KbH) (show Kb from z)) z ?_ ?_
      · intro d v
        refine (coordHom_tmul hQ L' 0 i d v).trans ?_
        change (PO d • (show X from CC i 0) : X) = 0
        have : CC i 0 = 0 := by
          have := cutResCoord_add (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
            (θ := θ) (γ := γ) (ν₀ := ν₀) hQ X i 0 0
          rw [add_zero] at this
          exact add_left_cancel (this.symm.trans (add_zero _).symm)
        rw [this]
        exact smul_zero _
      · intro z z' hz hz'
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ _ _).symm)
    rw [h0, DG.TensorProductOver.tmul_zero]
  | tmul s g =>
    change ∑ i, DG.TensorProductOver.tmul Dc (eS i) (CH (DG' s g) i) = _
    simp only [coordHom_deltaGen]
    conv_rhs => rw [← RightDualModule.sum_dualBasis Dc Sb s, TensorMate.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← DG.TensorProductOver.op_smul_tmul, op_unop]
  | add t t' ht ht' =>
    change ∑ i, DG.TensorProductOver.tmul Dc (eS i) (CH (Δ (t + t')) i) = t + t'
    have hadd : ∀ (h h' : WindowCoef Q Λc ν₀ L' →ₗ[Rw] CRS) i, CH (h + h') i = CH h i + CH h' i :=
      fun h h' i => TensorMate.KbHom.ext fun z => by
        refine TensorProduct.inductionOn (motive := fun z : Dc ⊗[k] L' =>
          CH (h + h') i (show Kb from z) = (CH h i + CH h' i) (show Kb from z)) z ?_ ?_
        · intro d v
          refine (coordHom_tmul hQ L' (h + h') i d v).trans ?_
          rw [LinearMap.add_apply, cutResCoord_add]
          exact smul_add _ _ _
        · intro z z' hz hz'
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ _ _).symm)
    rw [map_add]
    simp only [hadd, DG.TensorProductOver.tmul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ht ht'

/-- **`Δ_X` is bijective** (Webster v3, Lemma 7.19, trace half, at the cut: steps D1–D3). -/
theorem cutResTensorHom_bijective : Function.Bijective Δ :=
  Function.bijective_iff_has_inverse.2 ⟨ΔI, cutResTensorInv_hom hQ L', cutResTensorHom_inv hQ L'⟩

/-- **The domain of `Θ_X`, loading by loading**: `Δ_X` followed by `cutResLoadingHomEquiv` (D4)
is a bijection `S ⊗_D Hom_E(K_b, X) → ∏_{s red-ordered} Hom_W(L', e(l_s) · 𝕊Lay^c(Res X))` onto
the target of `capHomPlusCut`. -/
theorem cutResLoadingTensorHom_bijective :
    Function.Bijective (fun t => cutResLoadingHomEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
      (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) (Xw) hQ (WindowCoef Q Λc ν₀ L') (Δ t)) :=
  (cutResLoadingHomEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) (Xw) hQ (WindowCoef Q Λc ν₀ L')).bijective.comp
      (cutResTensorHom_bijective hQ L')

end Categorification.Stendhal.CupCap
