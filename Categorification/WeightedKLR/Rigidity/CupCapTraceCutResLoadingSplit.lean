/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutCapHomSplit
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutFirstRed
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutSuffixSupport
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutShuffle

/-!
# `S_cut(Res X)` splits over the red-ordered loadings of `λ`

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, at the cut at the `j`-th red
strand: the domain side (step D4) of the comparison of the Hom form `Θ_X` of the exchange map
with `capHomPlusCut`.

The window algebra `W` acts on `S_cut(Res X)` through `Res X` (`cutResWindowHom`); write
`CutResStd X` for `S_cut(Res X)` with this action. For a red-ordered loading `s` of `λ`, the
idempotent `e(s)` maps `S_cut(Res X)` into the bottom step `F_0` of the Mackey filtration for
the top cut at `midPos s` (`kCutStdAction_e_mem`), and `F_{-1} = 0` (`cutMackeyFiltLower_zero`),
so `e(s) S_cut(Res X)` is the corner `e(l_s) · 𝕊Lay^c` of `CutWindowLayerCorner`. The `e(s)` are
orthogonal, the ones with red strands out of order vanish in `T^λ`, and `∑_s e(s) = 1`. Hence
(`cutResLoadingEquiv`)

`S_cut(Res X) ≃ ∏_{s red-ordered} e(l_s) · 𝕊Lay^c(Res X)` as `W`-modules,

and so `Hom_W(L', S_cut(Res X)) ≃ ∏_{s red-ordered} Hom_W(L', e(l_s) · 𝕊Lay^c(Res X))`
(`cutResLoadingHomEquiv`), the target of `capHomPlusCut`.

No new hypothesis.

## Main definitions

* `Categorification.EndCornerPart.piEquivOfSplit`,
* `Stendhal.CupCap.cutResWindowHom`, `Stendhal.CupCap.CutResStd`,
  `Stendhal.CupCap.cutResLoadingEquiv`, `Stendhal.CupCap.cutResLoadingHomEquiv`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace Categorification

namespace EndCornerPart

variable {k : Type*} [CommRing k] {R : Type u} [Ring R] {V : Type u} [AddCommGroup V]
  [Module R V] {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → Type u}
  [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
  (ψ : ∀ i, R →ₙ+* Module.End k (C i)) (ε : ∀ i, Module.End k (C i))
  (hcomm : ∀ i g, ε i * ψ i g = ψ i g * ε i) (hone : ∀ i, ψ i 1 * ε i = ε i)
  (p : ∀ i, V →+ C i) (u : ∀ i, C i →+ V)
  (hp : ∀ i v, ε i (p i v) = p i v)
  (hpsmul : ∀ i (g : R) v, p i (g • v) = ψ i g (p i v))
  (hpu : ∀ i y, ε i y = y → p i (u i y) = y)
  (hpu' : ∀ i i', i ≠ i' → ∀ y, ε i y = y → p i' (u i y) = 0)
  (hsum : ∀ v, ∑ i, u i (p i v) = v)

/-- **A module split by a finite family of projections onto corners**: if `p_i : V → C_i`
lands in the fixed points of `ε_i`, intertwines `R` with `ψ_i`, and `u_i : C_i → V` are sections
on the fixed points with `p_{i'} u_i = 0` for `i ≠ i'` and `∑_i u_i p_i = id`, then
`V ≃ ∏_i ε_i C_i` as `R`-modules. -/
def piEquivOfSplit : V ≃ₗ[R] ∀ i, EndCornerPart (ψ i) (ε i) (hcomm i) (hone i) where
  toFun v i := mk (p i v) (hp i v)
  map_add' v w := funext fun i => ext (map_add (p i) v w)
  map_smul' g v := funext fun i => ext (hpsmul i g v)
  invFun y := ∑ i, u i (y i).val
  left_inv v := hsum v
  right_inv y := funext fun i => ext (by
    change p i (∑ i', u i' (y i').val) = (y i).val
    rw [map_sum, Finset.sum_eq_single i
      (fun i' _ h => hpu' i' i h (y i').val (y i').prop)
      (fun h => absurd (Finset.mem_univ i) h)]
    exact hpu i (y i).val (y i).prop)

omit [DecidableEq ι] in
theorem piEquivOfSplit_apply_val (v : V) (i : ι) :
    (piEquivOfSplit ψ ε hcomm hone p u hp hpsmul hpu hpu' hsum v i).val = p i v :=
  rfl

omit [DecidableEq ι] in
theorem piEquivOfSplit_symm_apply
    (y : ∀ i, EndCornerPart (ψ i) (ε i) (hcomm i) (hone i)) :
    (piEquivOfSplit ψ ε hcomm hone p u hp hpsmul hpu hpu' hsum).symm y = ∑ i, u i (y i).val :=
  rfl

end EndCornerPart

namespace Stendhal.CupCap

open KLR KLRAlgebra TypeA

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "αC" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Rx" => PlusRes j hj Q Λ Λc θ γ ν₀ X
set_option hygiene false in
local notation "Vc" => CutStandard Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
set_option hygiene false in
local notation "PM" => plusMidEnd (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
  (γ := γ) (ν₀ := ν₀) X
set_option hygiene false in
local notation "CSM" => cutStandardMap Q (cutLabels j hj Λ) θ γ

/-! ### The window algebra on `S_cut(Res X)` -/

theorem cutResWindow_map_one : CSM (PM (tensorOfKLR Q Λc ν₀ (1 : Rw))) = LinearMap.id := by
  have h1 : tensorOfKLR Q Λc ν₀ (1 : Rw) = 1 := by simp only [tensorOfKLR, map_one]
  have h2 := plusMidEnd_one (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) X
  rw [h1, h2]
  exact cutStandardMap_id Q (cutLabels j hj Λ) θ γ

theorem cutResWindow_map_mul (g g' : Rw) :
    CSM (PM (tensorOfKLR Q Λc ν₀ (g * g'))) =
      CSM (PM (tensorOfKLR Q Λc ν₀ g)) * CSM (PM (tensorOfKLR Q Λc ν₀ g')) := by
  have hc : PM (tensorOfKLR Q Λc ν₀ g) ∘ₗ PM (tensorOfKLR Q Λc ν₀ g') =
      PM (tensorOfKLR Q Λc ν₀ (g * g')) := plusMidEnd_comp_tensorOfKLR X g g'
  refine LinearMap.ext fun z => ?_
  rw [← hc]
  exact cutStandardMap_comp Q (cutLabels j hj Λ) θ γ _ _ z

theorem cutResWindow_map_add (g g' : Rw) :
    CSM (PM (tensorOfKLR Q Λc ν₀ (g + g'))) =
      CSM (PM (tensorOfKLR Q Λc ν₀ g)) + CSM (PM (tensorOfKLR Q Λc ν₀ g')) := by
  have h0 : tensorOfKLR Q Λc ν₀ (g + g') = tensorOfKLR Q Λc ν₀ g + tensorOfKLR Q Λc ν₀ g' := by
    simp only [tensorOfKLR, map_add]
  refine LinearMap.ext fun z => ?_
  rw [h0, plusMidEnd_add X (tensorOfKLR Q Λc ν₀ g) (tensorOfKLR Q Λc ν₀ g')]
  exact cutStandardMap_add Q (cutLabels j hj Λ) θ γ _ _ z

theorem cutResWindow_map_zero : CSM (PM (tensorOfKLR Q Λc ν₀ (0 : Rw))) = 0 := by
  have h0 : tensorOfKLR Q Λc ν₀ (0 : Rw) = 0 := by simp only [tensorOfKLR, map_zero]
  have h1 := plusMidEnd_zero (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
    (γ := γ) (ν₀ := ν₀) X
  refine LinearMap.ext fun z => ?_
  rw [h0, h1]
  have h := cutStandardMap_add Q (cutLabels j hj Λ) θ γ (0 : Rx →ₗ[cutFactorAlgebra Q
    (cutLabels j hj Λ) θ γ] Rx) 0 z
  rw [add_zero] at h
  exact add_eq_left.1 h.symm

/-- **The window algebra on `S_cut(Res X)`**, through its action on `Res X`. -/
def cutResWindowHom : Rw →+* Module.End k Vc where
  toFun g := CSM (PM (tensorOfKLR Q Λc ν₀ g))
  map_one' := cutResWindow_map_one X
  map_mul' := cutResWindow_map_mul X
  map_zero' := cutResWindow_map_zero X
  map_add' := cutResWindow_map_add X

variable (j hj Q Λ Λc θ γ ν₀) in
/-- **`S_cut(Res X)` as a `W`-module**, through `Res X`. -/
@[nolint unusedArguments]
def CutResStd (_hQ : KLRSymm Q) : Type := Vc

set_option hygiene false in
local notation "CRS" => CutResStd j hj Q Λ Λc θ γ ν₀ X hQ

instance : AddCommGroup (CRS) := inferInstanceAs (AddCommGroup Vc)

instance : Module k (CRS) := inferInstanceAs (Module k Vc)

instance : Module Rw (CRS) :=
  Module.compHom Vc (cutResWindowHom (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
    (θ := θ) (γ := γ) (ν₀ := ν₀) X)

theorem cutResStd_smul_def (g : Rw) (z : CRS) :
    g • z = (CSM (PM (tensorOfKLR Q Λc ν₀ g)) (show Vc from z) : Vc) :=
  rfl

/-! ### The projections to the loadings -/

section Loading

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "Fs" => cutMackeyFilt Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
  (midPos j s) 0
set_option hygiene false in
local notation "CLay" => SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ
  (PlusRes j hj Q Λ Λc θ γ ν₀ X) (midPos j s) 0)
  (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X) (midPos j s) 0)
set_option hygiene false in
local notation "εc" => cutStandardAction Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
  hQ (affineToTensor Q (cutLabels j hj Λ) θ γ (e (cutLoading j hj θ γ s)))
set_option hygiene false in
local notation "Cl" => cutLayerAct (Λ := cutLabels j hj Λ) hQ (N := Rx)
  (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
    (cutLoading j hj θ γ s)) 0
set_option hygiene false in
local notation "CWH" => cutWindowResLayerHom (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s

theorem cutLoadingAct_mem (hsr : IsRedOrdered s) (v : Vc) : εc v ∈ Fs :=
  cutStandardAction_e_mem_of_black hQ (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
    (cutLoading j hj θ γ s) (midPos_le_card_cut s)
    (fun x hx hmem => cutLoading_black s (fun _ ha _ hu => red_lt_of_lt_midPos hsr hu ha) x hx
      hmem) v

omit [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
theorem cutMackeyFiltLower_comap_zero :
    (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx (midPos j s) 0).comap (Fs).subtype = ⊥ := by
  rw [cutMackeyFiltLower_zero, Submodule.comap_bot, Submodule.ker_subtype]

/-- `e(s)`, from `S_cut(Res X)` to the layer `0` at `midPos s`. -/
def cutLoadingProj (hsr : IsRedOrdered s) : Vc →ₗ[k] CLay :=
  (Submodule.mkQ _) ∘ₗ (εc).codRestrict (Fs) (cutLoadingAct_mem X hQ s hsr)

/-- The layer `0` at `midPos s` inside `S_cut(Res X)` (the layer below it is `0`). -/
def cutLoadingIncl : CLay →ₗ[k] Vc :=
  (Fs).subtype ∘ₗ (Submodule.quotEquivOfEqBot _ (cutMackeyFiltLower_comap_zero (k := k) (Q := Q)
    (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s)).toLinearMap

omit [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
theorem cutLoadingIncl_mk (w : Fs) :
    cutLoadingIncl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X s (Submodule.Quotient.mk w) = (w : Vc) := by
  change ((Submodule.quotEquivOfEqBot _ (cutMackeyFiltLower_comap_zero (k := k) (Q := Q)
    (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X s))
    (Submodule.Quotient.mk w) : Vc) = w
  rw [Submodule.quotEquivOfEqBot_apply_mk]

theorem cutLoadingProj_apply (hsr : IsRedOrdered s) (v : Vc) :
    cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ s hsr v =
      Submodule.Quotient.mk ⟨εc v, cutLoadingAct_mem X hQ s hsr v⟩ :=
  rfl

theorem cutLoadingIncl_cutLoadingProj (hsr : IsRedOrdered s) (v : Vc) :
    cutLoadingIncl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X s
      (cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
        (γ := γ) (ν₀ := ν₀) X hQ s hsr v) = εc v :=
  cutLoadingIncl_mk X s _

theorem cutLoadingAct_idem (v : Vc) : εc (εc v) = εc v := by
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, e_mul_self]

theorem cutLoadingIncl_layerAct (y : CLay) :
    cutLoadingIncl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X s (Cl y) =
      εc (cutLoadingIncl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
        (γ := γ) (ν₀ := ν₀) X s y) := by
  induction y using Submodule.Quotient.induction_on with
  | H w =>
  exact (cutLoadingIncl_mk X s _).trans (congrArg (εc) (cutLoadingIncl_mk X s w).symm)

theorem cutLoadingProj_layerAct (hsr : IsRedOrdered s) (v : Vc) :
    Cl (cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ s hsr v) =
      cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
        (γ := γ) (ν₀ := ν₀) X hQ s hsr v :=
  congrArg Submodule.Quotient.mk (Subtype.ext (cutLoadingAct_idem X hQ s v))

theorem cutLoadingProj_smul (hsr : IsRedOrdered s) (g : Rw) (v : Vc) :
    cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ s hsr (CSM (PM (tensorOfKLR Q Λc ν₀ g)) v) =
      CWH g (cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
        (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s hsr v) :=
  congrArg Submodule.Quotient.mk (Subtype.ext
    (cutStandardMap_action Q (cutLabels j hj Λ) θ γ hQ (PM (tensorOfKLR Q Λc ν₀ g))
      (affineToTensor Q (cutLabels j hj Λ) θ γ (e (cutLoading j hj θ γ s))) v).symm)

theorem cutLoadingProj_incl (hsr : IsRedOrdered s) (y : CLay) (hy : Cl y = y) :
    cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ s hsr
      (cutLoadingIncl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
        (γ := γ) (ν₀ := ν₀) X s y) = y := by
  induction y using Submodule.Quotient.induction_on with
  | H w =>
  rw [cutLoadingIncl_mk]
  exact hy

end Loading

/-! ### Orthogonality and completeness of the loadings -/

set_option hygiene false in
local notation "εc" s => cutStandardAction Q (cutLabels j hj Λ) θ γ
  (PlusRes j hj Q Λ Λc θ γ ν₀ X) hQ
  (affineToTensor Q (cutLabels j hj Λ) θ γ (e (cutLoading j hj θ γ s)))

set_option hygiene false in
local notation "KA" => kCutStdAction j hj Q Λ θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X) hQ

theorem cutLoadingAct_eq_apply (s : Seq (stendhalWeight ℓ (θ + γ))) (v : Vc) :
    (εc s) v = KA (tensorOfKLR Q Λ (θ + γ) (e s)) v :=
  (LinearMap.congr_fun (kCutStdAction_e Rx hQ s) v).symm

theorem cutLoadingAct_orth {s s' : Seq (stendhalWeight ℓ (θ + γ))} (h : s ≠ s') (v : Vc) :
    (εc s') ((εc s) v) = 0 := by
  have he : (e s' * e s : KLRAlgebra k (stendhalQ Q Λ) (stendhalWeight ℓ (θ + γ))) = 0 := by
    rw [KLRAlgebra.e_mul_e]
    exact ite_eq_right_iff.2 (fun hh => absurd hh (Ne.symm h))
  have ht : tensorOfKLR Q Λ (θ + γ) (e s' * e s) =
      tensorOfKLR Q Λ (θ + γ) (e s') * tensorOfKLR Q Λ (θ + γ) (e s) := by
    simp only [tensorOfKLR, map_mul]
  have hz : tensorOfKLR Q Λ (θ + γ) (e s' * e s) = 0 := by
    rw [he]
    simp only [tensorOfKLR, map_zero]
  have h1 : KA (tensorOfKLR Q Λ (θ + γ) (e s')) (KA (tensorOfKLR Q Λ (θ + γ) (e s)) v) = 0 :=
    ((LinearMap.congr_fun (map_mul KA _ _) v).symm.trans
      (congrArg (fun t => KA t v) ht.symm)).trans
      ((congrArg (fun t => KA t v) hz).trans (LinearMap.congr_fun (map_zero KA) v))
  exact (congrArg (εc s') (cutLoadingAct_eq_apply X hQ s v)).trans
    ((cutLoadingAct_eq_apply X hQ s' _).trans h1)

theorem sum_cutLoadingAct (v : Vc) :
    ∑ s : Seq (stendhalWeight ℓ (θ + γ)), (εc s) v = v := by
  have h1 : tensorOfKLR Q Λ (θ + γ)
      (∑ s : Seq (stendhalWeight ℓ (θ + γ)), (e s : KLRAlgebra k (stendhalQ Q Λ)
        (stendhalWeight ℓ (θ + γ)))) = 1 := by
    rw [KLRAlgebra.sum_e]
    simp only [tensorOfKLR, map_one]
  have h2 : tensorOfKLR Q Λ (θ + γ)
      (∑ s : Seq (stendhalWeight ℓ (θ + γ)), (e s : KLRAlgebra k (stendhalQ Q Λ)
        (stendhalWeight ℓ (θ + γ)))) =
      ∑ s : Seq (stendhalWeight ℓ (θ + γ)), tensorOfKLR Q Λ (θ + γ) (e s) := by
    simp only [tensorOfKLR, map_sum]
  have h3 : KA (∑ s : Seq (stendhalWeight ℓ (θ + γ)), tensorOfKLR Q Λ (θ + γ) (e s)) v =
      ∑ s : Seq (stendhalWeight ℓ (θ + γ)), KA (tensorOfKLR Q Λ (θ + γ) (e s)) v :=
    (LinearMap.congr_fun (map_sum KA _ _) v).trans (LinearMap.sum_apply _ _ _)
  have h4 : KA (∑ s : Seq (stendhalWeight ℓ (θ + γ)), tensorOfKLR Q Λ (θ + γ) (e s)) v = v :=
    (congrArg (fun t => KA t v) (h2.symm.trans h1)).trans (LinearMap.congr_fun (map_one KA) v)
  exact (Finset.sum_congr rfl fun s _ => cutLoadingAct_eq_apply X hQ s v).trans (h3.symm.trans h4)

open Classical in
theorem sum_redOrdered_cutLoadingAct (v : Vc) :
    ∑ s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}, (εc s.1) v = v := by
  have h0 : ∑ s ∈ Finset.univ.filter IsRedOrdered, (εc s) v =
      ∑ s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}, (εc s.1) v :=
    Finset.sum_subtype (Finset.univ.filter IsRedOrdered)
      (fun s => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun s => (εc s) v)
  refine h0.symm.trans ((Finset.sum_filter_of_ne fun s _ hne => ?_).trans
    (sum_cutLoadingAct X hQ v))
  by_contra hs
  refine hne ?_
  exact (cutLoadingAct_eq_apply X hQ s v).trans
    ((congrArg (fun t => KA t v) (tensorOfKLR_e_of_not_isRedOrdered hs)).trans
      (LinearMap.congr_fun (map_zero KA) v))

/-! ### The splitting -/

set_option hygiene false in
local notation "CWLC" s => CutWindowLayerCorner (k := k) (Q := Q) (Λ := Λ) (Λc := Λc)
  (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s

variable (j hj Q Λ Λc θ γ ν₀) in
/-- **The corners `e(l_s) · 𝕊Lay^c(Res X)` over the red-ordered loadings `s`.** -/
abbrev CutResLoadingPi : Type :=
  ∀ s : {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}, CWLC s.1

instance (s : Seq (stendhalWeight ℓ (θ + γ))) : AddCommGroup (CWLC s) :=
  inferInstance

instance (s : Seq (stendhalWeight ℓ (θ + γ))) : Module Rw (CWLC s) :=
  inferInstance

instance : AddCommGroup (CutResLoadingPi j hj Q Λ Λc θ γ ν₀ X hQ) := Pi.addCommGroup

instance : Module Rw (CutResLoadingPi j hj Q Λ Λc θ γ ν₀ X hQ) := Pi.module _ _ _

set_option hygiene false in
local notation "cLP" => cutLoadingProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)
set_option hygiene false in
local notation "cLI" => cutLoadingIncl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)
set_option hygiene false in
local notation "CWHs" => cutWindowResLayerHom (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀)
set_option hygiene false in
local notation "Cls" s => cutLayerAct (Λ := cutLabels j hj Λ) hQ (N := Rx)
  (preservesMackeyFilt_e (Q := Sc) (n := midPos j s) (n'' := Multiset.card αC)
    (cutLoading j hj θ γ s)) 0
set_option hygiene false in
local notation "RO" => {s : Seq (stendhalWeight ℓ (θ + γ)) // IsRedOrdered s}
/-- The projection `v ↦ e(s) v` to the corner at a red-ordered loading. -/
def cutResProj (s : RO) : CRS →+
    SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
      (midPos j s.1) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
        (midPos j s.1) 0) :=
  (cLP X hQ s.1 s.2).toAddMonoidHom

/-- The inclusion of the corner at a red-ordered loading. -/
def cutResIncl (s : RO) :
    SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
      (midPos j s.1) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
        (midPos j s.1) 0) →+ CRS :=
  (cLI X s.1).toAddMonoidHom

set_option hygiene false in
local notation "cRP" => cutResProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ
set_option hygiene false in
local notation "cRI" => cutResIncl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
  (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ

local notation "δC" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (ℓ - j) γ)
local notation "RCutLay" n:max => SubLayer
  (cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx n 0)
  (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx n 0)
local notation "RAff" => affineToTensor Q (cutLabels j hj Λ) θ γ
local notation "RAct" => cutStandardAction Q (cutLabels j hj Λ) θ γ Rx hQ
local notation "RUnit" => cutStandardUnit Q (cutLabels j hj Λ) θ γ Rx

local notation "RPrefix" s:max => Seq.prefixWt (cutLoading j hj θ γ s)
  (midPos j s) (midPos_le_card_cut (j := j) s)
local notation "RSuffix" s:max => Seq.suffixWt (cutLoading j hj θ γ s)
  (midPos j s) (midPos_le_card_cut (j := j) s)

omit [Module k X] [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
/-- Every supported cut shuffle sends the first strand of its right block back
to the maximum at `midPos s`, provided that the right block has a red strand. -/
theorem cutLoading_supportedShuffle_firstRight (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hr : j < ℓ) (hδ : 0 < Multiset.card δC) (u : Shuffle (Seq.card_add' αC δC))
    (x : CutInput Q (cutLabels j hj Λ) θ γ Rx)
    (hx : concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • x ≠ 0) :
    (u.1⁻¹ (blockEquiv (Seq.card_add' αC δC) (.inr ⟨0, hδ⟩))).val = midPos j s := by
  obtain ⟨b, hb, hl⟩ := midPos_of_lt j s hr
  have hcard : (αC + δC).card = Multiset.card (stendhalWeight ℓ (θ + γ)) := by
    rw [cutInputWeights_add]
    simp [stendhalWeight, Nat.add_sub_of_le hj]
  have hp : midPos j s < (αC + δC).card := by
    rw [hcard, ← hb]
    exact b.isLt
  have htail : 0 < ℓ - j := by omega
  have hfirst : (cutLoading j hj θ γ s).lbl ⟨midPos j s, hp⟩ =
      .inr (Fin.natAdd j ⟨0, htail⟩) := by
    change (cutLoading j hj θ γ s).1 _ = _
    rw [cutLoading_apply s _ b hb.symm, hl]
    exact congrArg Sum.inr (Fin.ext (by simp))
  have he := cutShuffle_firstTailRed_preimage (cutLoading j hj θ γ s) u x hx
    htail hδ (midPos j s) hp hfirst
  exact congrArg Fin.val he

omit [Module k X] [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
/-- The inverse word of a supported cut shuffle is represented by a shifted
suffix word. This is the family of words used in the leading trace comparison. -/
theorem cutLoading_supportedShuffle_suffixWord (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hr : j < ℓ) (hδ : 0 < Multiset.card δC) (u : Shuffle (Seq.card_add' αC δC))
    (x : CutInput Q (cutLabels j hj Λ) θ γ Rx)
    (hx : concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • x ≠ 0) :
    ∃ w : List ℕ, ValidWord (RSuffix s).card w ∧
      u.1 = (wordProd (αC + δC).card (shiftWord (midPos j s) w))⁻¹ ∧
      (ψw (shufWord u).reverse : KLRAlgebra k Sc (αC + δC)) = ψw (shiftWord (midPos j s) w) := by
  let p := midPos j s
  have hfirst := cutLoading_supportedShuffle_firstRight X s hr hδ u x hx
  obtain ⟨hle, v, _, hblock, _⟩ := u.2.factor_of_firstRight (Seq.card_add' αC δC) hδ hfirst
  let m := Multiset.card αC - p + Multiset.card δC
  have hm : p + m = (αC + δC).card := by
    dsimp [p, m] at *
    rw [Multiset.card_add]
    omega
  have hsuffix : (RSuffix s).card = m := by
    rw [Seq.card_suffixWt, ← hm, Nat.add_sub_cancel_left]
  let w := canWord m v⁻¹
  have hw : ValidWord m w := validWord_canWord m v⁻¹
  have hprod : wordProd (αC + δC).card (shiftWord p w) = u.1⁻¹ := by
    rw [wordProd_shiftWord hm hw, show w = canWord m v⁻¹ from rfl, wordProd_canWord,
      hblock, blockPerm_inv, inv_one]
  refine ⟨w, hsuffix.symm ▸ hw, ?_, ?_⟩
  · rw [hprod, inv_inv]
  · exact ψw_shufWord_reverse_eq_shiftWord_of_blockPerm u hm hblock

omit [Module k X] [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
/-- The supported suffix shuffle at the leading cut consists of the first-red
range and a reduced residual word strictly to its right. The range has the
outgoing cardinality of the cut Mackey datum. -/
theorem cutLoading_supportedShuffle_firstRedFactor (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hs : PrefixInFirstBlock j hj θ s) (hr : j < ℓ) (hδ : 0 < Multiset.card δC)
    (u : Shuffle (Seq.card_add' αC δC)) (x : CutInput Q (cutLabels j hj Λ) θ γ Rx)
    (hx : concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • x ≠ 0) :
    let p := midPos j s
    let d := (cutLeadingQuad j hj θ γ s hs).1.γ.card
    ∃ ρ : List ℕ, 0 ∉ ρ ∧ IsReduced (RSuffix s).card (ρ ++ List.range' 0 d) ∧
      (∀ b ∈ shiftWord p ρ, p < b ∧ b + 1 < (αC + δC).card) ∧
      (∀ a : Fin d, p + 1 + a.val < (αC + δC).card) ∧
      u.1 = (wordProd (αC + δC).card (shiftWord p (ρ ++ List.range' 0 d)))⁻¹ ∧
      (ψw (shufWord u).reverse : KLRAlgebra k Sc (αC + δC)) =
        ψw (shiftWord p (ρ ++ List.range' 0 d)) := by
  intro p d
  have hfirst := cutLoading_supportedShuffle_firstRight X s hr hδ u x hx
  obtain ⟨hle, v, hv, hblock, hred⟩ := u.2.factor_of_firstRight (Seq.card_add' αC δC) hδ hfirst
  let d' := Multiset.card αC - p
  let n := d' + Multiset.card δC
  have hn : p + n = (αC + δC).card := by
    dsimp only [n, d']
    rw [Multiset.card_add]
    omega
  have hμ : n = (RSuffix s).card := by
    rw [Seq.card_suffixWt, ← hn, Nat.add_sub_cancel_left]
  have hd' : d' < n := Nat.lt_add_of_pos_right hδ
  have hred' : (v⁻¹ ⟨d', hd'⟩).val = 0 := by
    have hindex : blockEquiv (rfl : d' + Multiset.card δC = n) (.inr ⟨0, hδ⟩) =
        ⟨d', hd'⟩ := Fin.ext (by simp)
    rw [← hindex]
    exact hred
  obtain ⟨ρ, hzero, hloc, hperm, hKLR⟩ :=
    ψw_shufWord_reverse_eq_firstRed_of_blockPerm (Q := Sc) u hn hμ rfl v hv hblock hd' hred'
  have hdc : d = d' := cutLeadingQuad_outgoing_card s hs
  refine ⟨ρ, hzero, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hdc] using hloc
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun h => hzero (h ▸ ha))
    have hvρ := (validWord_append.1 hloc.validWord).1
    have hpμ : p + (RSuffix s).card = (αC + δC).card :=
      (congrArg (p + ·) hμ).symm.trans hn
    exact ⟨by omega, hvρ.shiftWord hpμ _ (List.mem_map_of_mem ha)⟩
  · intro a
    have ha := a.isLt
    omega
  · rw [hdc, hperm, inv_inv]
  · simpa only [hdc] using hKLR

omit [Module k X] [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
/-- In the trace half of Webster v3, §7.3, proof of Lemma 7.19, the residual word
places the outgoing black strands after the first tail red. Their colours are in
the bottom order of the leading Mackey datum, so products over these colours
are products over its outgoing weight. -/
theorem cutLoading_supportedShuffle_firstRedColours (s : Seq (stendhalWeight ℓ (θ + γ)))
    (hsr : IsRedOrdered s) (hs : PrefixInFirstBlock j hj θ s) (hδ : 0 < Multiset.card δC)
    (ρ : List ℕ)
    (hw : ValidWord (RSuffix s).card (ρ ++ List.range' 0 (cutLeadingQuad j hj θ γ s hs).1.γ.card))
    (u : Shuffle (Seq.card_add' αC δC))
    (hu : u.1 = (wordProd (αC + δC).card (shiftWord (midPos j s)
      (ρ ++ List.range' 0 (cutLeadingQuad j hj θ γ s hs).1.γ.card)))⁻¹)
    (x : CutInput Q (cutLabels j hj Λ) θ γ Rx)
    (hx : concatIdem (Q := Sc) (u.1 • cutLoading j hj θ γ s) • x ≠ 0)
    {M : Type*} [CommMonoid M] (f : I → M) :
    let d := (cutLeadingQuad j hj θ γ s hs).1.γ.card
    ∃ (i : Fin d → I)
      (hb : ∀ a : Fin d, midPos j s + 1 + a.val < (stendhalWeight ℓ (θ + γ)).card),
      (∀ a, (wordProd (stendhalWeight ℓ (θ + γ)).card
        (shiftWord (midPos j s) ρ).reverse • s).lbl ⟨midPos j s + 1 + a.val, hb a⟩ = .inl (i a)) ∧
      (∏ a, f (i a)) = ((cutLeadingQuad j hj θ γ s hs).1.γ.map (Sum.elim f (fun _ => 1))).prod := by
  let l := cutLoading j hj θ γ s
  let p := midPos j s
  let hp := midPos_le_card_cut (j := j) s
  let q := (cutLeadingQuad j hj θ γ s hs).1
  let d := q.γ.card
  let h := (Seq.prefixWt_add_suffixWt l p hp).symm
  let pre := Seq.prefixSeq l p hp
  let suf := Seq.suffixSeq l p hp
  have hβ : q.β = 0 := cutLeadingQuad_β s hs
  have hα := congrArg Multiset.card q.h₁
  rw [Multiset.card_add, hβ, Multiset.card_zero, add_zero, Seq.card_prefixWt] at hα
  change q.α.card = p at hα
  have hs' : seqCast h.symm (pre.append suf) = l := Seq.seqCast_append_prefixSeq_suffixSeq l p hp
  have hx' : concatIdem (Q := Sc) (u.1 • seqCast h.symm (pre.append suf)) • x ≠ 0 := by
    rw [hs']
    exact hx
  have hu' : u.1 = (wordProd (αC + δC).card
      (shiftWord (RPrefix s).card (ρ ++ List.range' 0 d)))⁻¹ := by
    rw [Seq.card_prefixWt]
    exact hu
  obtain ⟨iα, iβ, iγ, iδ, hsupp, _, _⟩ :=
    cutInput_suffixShuffle_bottom_support h q hβ pre suf (ρ ++ List.range' 0 d) hw u hu' x hx'
  have hshift : shiftWord p (ρ ++ List.range' 0 d) =
      shiftWord p ρ ++ List.range' p d := by
    simp only [shiftWord, List.map_append, List.map_add_range', Nat.add_zero]
  have hroom : q.α.card + q.γ.card < (αC + δC).card := by
    rw [← Multiset.card_add, q.h₃, Multiset.card_add]
    omega
  have hbottom :
      (wordProd (αC + δC).card (shiftWord p ρ ++ List.range' q.α.card d))⁻¹ • l =
        (seqCast q.h₃ (iα.append iγ)).append (seqCast q.h₄ (iβ.append iδ)) := by
    rw [hα, ← hshift, ← hu]
    exact (congrArg (u.1 • ·) hs'.symm).trans hsupp
  obtain ⟨i, hi⟩ := exists_firstRed_pass_colours q l (shiftWord p ρ) iα iγ
    (seqCast q.h₄ (iβ.append iδ)) hroom hbottom (fun _ => cutLeadingQuad_outgoing_isLeft s hsr hs)
  have hn : (αC + δC).card = (stendhalWeight ℓ (θ + γ)).card := by
    rw [cutInputWeights_add]
    simp [stendhalWeight, Nat.add_sub_of_le hj]
  have hb (a : Fin d) : p + 1 + a.val < (stendhalWeight ℓ (θ + γ)).card := by
    have ha : a.val < q.γ.card := a.isLt
    omega
  refine ⟨i, hb, ?_, prod_firstRed_pass_eq_prod_outgoing q l (shiftWord p ρ) iα iγ
    (seqCast q.h₄ (iβ.append iδ)) hroom hbottom i hi f⟩
  intro a
  let w := (shiftWord p ρ).reverse
  let z : Fin (stendhalWeight ℓ (θ + γ)).card := ⟨p + 1 + a.val, hb a⟩
  have hpos : (⟨q.α.card + 1 + a.val, by
        have ha : a.val < q.γ.card := a.isLt
        omega⟩ : Fin ((αC + δC).card)) = Fin.cast hn.symm z :=
    Fin.ext (by simp only [Fin.val_cast, z, hα])
  have hcast {m n : ℕ} (h : m = n) (t : Fin m) :
      (wordProd n w).symm (Fin.cast h t) = Fin.cast h ((wordProd m w).symm t) := by
    subst n
    rfl
  have ha := hi a
  rw [hpos] at ha
  change l.1 ((wordProd (αC + δC).card w).symm (Fin.cast hn.symm z)) = _ at ha
  rw [hcast, cutLoading_apply s _ _ rfl] at ha
  change s.lbl ((wordProd (stendhalWeight ℓ (θ + γ)).card w).symm z) = _
  rcases hl : s.lbl ((wordProd (stendhalWeight ℓ (θ + γ)).card w).symm z) with b | r
  · simpa only [hl, Sum.map_inl, id_eq, Sum.inl.injEq] using ha
  · simp [hl] at ha

private def cutResSuffixLayerValueOfQuad (s : RO)
    (q : MackeyQuad (RPrefix s.1) (RSuffix s.1) αC δC) (h₀ : q.β.card = 0)
    (w : List ℕ) (u : Shuffle (Seq.card_add' αC δC)) (x : Rx) :
    RCutLay (midPos j s.1) :=
  cutMackeySuffixLayerValue (Λ := cutLabels j hj Λ) (N := Rx)
    (cutLoading j hj θ γ s.1) (midPos j s.1) (midPos_le_card_cut (j := j) s.1) q h₀ w u x

/-- The pure suffix tensor evaluated in the zero Mackey layer at `midPos s`. -/
def cutResSuffixLayerValue (s : RO) (hs : PrefixInFirstBlock j hj θ s.1)
    (w : List ℕ) (u : Shuffle (Seq.card_add' αC δC)) (x : Rx) :
    RCutLay (midPos j s.1) :=
  cutResSuffixLayerValueOfQuad X s (cutLeadingQuad j hj θ γ s.1 hs).1
    (cutLeadingQuad j hj θ γ s.1 hs).2 w u x

omit [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] in
/-- `cutResSuffixLayerValue` is the cut Mackey suffix class of the leading datum. -/
theorem cutResSuffixLayerValue_eq (s : RO) (hs : PrefixInFirstBlock j hj θ s.1)
    (w : List ℕ) (u : Shuffle (Seq.card_add' αC δC)) (x : Rx) :
    cutResSuffixLayerValue X s hs w u x =
      cutMackeySuffixLayerValue (Λ := cutLabels j hj Λ) (N := Rx)
        (cutLoading j hj θ γ s.1) (midPos j s.1) (midPos_le_card_cut (j := j) s.1)
        (cutLeadingQuad j hj θ γ s.1 hs).1 (cutLeadingQuad j hj θ γ s.1 hs).2 w u x :=
  rfl

private theorem cutResProj_eq_class (s : RO) (v z : Vc)
    (hz : z ∈ cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx (midPos j s.1) 0)
    (he : z = RAct (RAff (e (cutLoading j hj θ γ s.1))) v) :
    (Submodule.Quotient.mk ⟨z, hz⟩ : RCutLay (midPos j s.1)) =
      cRP s (show CRS from v) := by
  change _ = cLP X hQ s.1 s.2 v
  rw [cutLoadingProj_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext he)

private theorem cutResAction_mul_apply (b b' : KLRAlgebra k Sc (αC + δC)) (v : Vc) :
    RAct (RAff (b * b')) v = RAct (RAff b) (RAct (RAff b') v) := by
  rw [map_mul, map_mul]
  rfl

private def cutResSuffixStdValue (s : RO) (w : List ℕ) (x : Rx) : CRS :=
  RAct (RAff (ψw (shiftWord (midPos j s.1) w))) (RUnit x)

private theorem cutResProj_suffixShuffle_unit_of_quad (s : RO)
    (q : MackeyQuad (RPrefix s.1) (RSuffix s.1) αC δC) (hβ : q.β = 0)
    (h₀ : q.β.card = 0) (w : List ℕ) (hw : ValidWord (RSuffix s.1).card w)
    (u : Shuffle (Seq.card_add' αC δC))
    (hu : u.1 = (wordProd (αC + δC).card (shiftWord (midPos j s.1) w))⁻¹) (x : Rx) :
    cutResSuffixLayerValueOfQuad X s q h₀ w u x =
      cRP s (cutResSuffixStdValue X hQ s w x) := by
  let l := cutLoading j hj θ γ s.1
  let p := midPos j s.1
  let hp := midPos_le_card_cut (j := j) s.1
  let a : KLRAlgebra k Sc (αC + δC) := ψw (shiftWord p w)
  let v : Vc := RAct (RAff a) (RUnit x)
  let z : Vc := RAct (RAff (e l * a)) (RUnit x)
  have he : z = RAct (RAff (e l)) v := cutResAction_mul_apply X hQ (e l) a (RUnit x)
  have hz : z ∈ cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx p 0 :=
    he.symm ▸ cutLoadingAct_mem X hQ s.1 s.2 v
  have ht : cutResSuffixLayerValueOfQuad X s q h₀ w u x =
      (Submodule.Quotient.mk ⟨z, hz⟩ : RCutLay p) :=
    cutMackeyLayerMap_suffixShuffle_unit_at (Λ := cutLabels j hj Λ) (N := Rx)
      hQ l p hp q hβ w hw u hu x hz
  exact ht.trans (cutResProj_eq_class X hQ s v z hz he)

/-- The cut loading projection on a suffix shuffle is the image of the pure
Mackey tensor chosen by the inverse-shuffled input coordinate. The top cut is
at `midPos s` in the trace half of Webster v3, Lemma 7.19. -/
theorem cutResProj_suffixShuffle_unit (s : RO) (hs : PrefixInFirstBlock j hj θ s.1)
    (w : List ℕ)
    (hw : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s.1)
      (midPos j s.1) (midPos_le_card_cut (j := j) s.1)).card w)
    (u : Shuffle (Seq.card_add' αC δC))
    (hu : u.1 = (wordProd (αC + δC).card (shiftWord (midPos j s.1) w))⁻¹)
    (x : Rx) :
    cutResSuffixLayerValue X s hs w u x =
      cRP s (cutResSuffixStdValue X hQ s w x) :=
  cutResProj_suffixShuffle_unit_of_quad X hQ s (cutLeadingQuad j hj θ γ s.1 hs).1
    (cutLeadingQuad_β s.1 hs) (cutLeadingQuad j hj θ γ s.1 hs).2 w hw u hu x

/-- The suffix formula for the original algebra action on the unit, as it occurs
in the cut arm of the trace comparison of Webster v3, Lemma 7.19. -/
theorem cutResProj_suffixShuffle_kCutUnit (s : RO) (hs : PrefixInFirstBlock j hj θ s.1)
    (w : List ℕ) (hw : ValidWord (RSuffix s.1).card w)
    (u : Shuffle (Seq.card_add' αC δC))
    (hu : u.1 = (wordProd (αC + δC).card (shiftWord (midPos j s.1) w))⁻¹) (x : Rx) :
    cutResSuffixLayerValue X s hs w u x =
      cRP s (show KCutStd j hj Q Λ θ γ Rx hQ from
        tensorOfKLR Q Λ (θ + γ) (ψw (shiftWord (midPos j s.1) w)) •
          kCutUnit j hj Q Λ θ γ Rx hQ x) := by
  have he : (show CRS from (show KCutStd j hj Q Λ θ γ Rx hQ from
        tensorOfKLR Q Λ (θ + γ) (ψw (shiftWord (midPos j s.1) w)) •
          kCutUnit j hj Q Λ θ γ Rx hQ x)) =
      cutResSuffixStdValue X hQ s w x :=
    LinearMap.congr_fun (kCutStdAction_ψw Rx hQ (shiftWord (midPos j s.1) w)) _
  exact (cutResProj_suffixShuffle_unit X hQ s hs w hw u hu x).trans
    (congrArg (fun z : CRS => cRP s z) he.symm)

theorem cutResProj_fixed (s : RO) (v : CRS) : (Cls s.1) (cRP s v) = cRP s v :=
  cutLoadingProj_layerAct X hQ s.1 s.2 v

theorem cutResProj_smul (s : RO) (g : Rw) (v : CRS) : cRP s (g • v) = CWHs X s.1 g (cRP s v) :=
  cutLoadingProj_smul X hQ s.1 s.2 g v

theorem cutResProj_incl (s : RO) (y : SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ
      (PlusRes j hj Q Λ Λc θ γ ν₀ X) (midPos j s.1) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
        (midPos j s.1) 0)) (hy : (Cls s.1) y = y) : cRP s (cRI s y) = y :=
  cutLoadingProj_incl X hQ s.1 s.2 y hy

theorem cutResProj_incl_of_ne (s s' : RO) (h : s ≠ s')
    (y : SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ
      (PlusRes j hj Q Λ Λc θ γ ν₀ X) (midPos j s.1) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
        (midPos j s.1) 0)) (hy : (Cls s.1) y = y) : cRP s' (cRI s y) = 0 := by
  have hy' := (cutLoadingIncl_layerAct X hQ s.1 y).symm.trans (congrArg (cLI X s.1) hy)
  have h0 := cutLoadingAct_orth X hQ (fun h' => h (Subtype.ext h')) (cLI X s.1 y)
  refine (cutLoadingProj_apply X hQ s'.1 s'.2 _).trans ?_
  refine Eq.trans ?_ (Submodule.Quotient.mk_zero _)
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact (congrArg _ hy').symm.trans h0

open Classical in
theorem sum_cutResIncl_cutResProj (v : CRS) : ∑ s : RO, cRI s (cRP s v) = v :=
  (Finset.sum_congr rfl fun s _ => cutLoadingIncl_cutLoadingProj X hQ s.1 s.2 v).trans
    (sum_redOrdered_cutLoadingAct X hQ v)

open Classical in
/-- **`S_cut(Res X)` splits over the red-ordered loadings** (Webster v3, Lemma 7.19, trace half,
at the cut, step D4): `S_cut(Res X) ≃ ∏_{s red-ordered} e(l_s) · 𝕊Lay^c(Res X)` as `W`-modules,
`v ↦ (e(s) v)_s`. -/
def cutResLoadingEquiv : CRS ≃ₗ[Rw] CutResLoadingPi j hj Q Λ Λc θ γ ν₀ X hQ :=
  EndCornerPart.piEquivOfSplit (k := k) (R := Rw) (V := CRS) (ι := RO)
    (C := fun s => SubLayer (cutMackeyFilt Q (cutLabels j hj Λ) θ γ
      (PlusRes j hj Q Λ Λc θ γ ν₀ X) (midPos j s.1) 0)
      (cutMackeyFiltLower Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
        (midPos j s.1) 0))
    (fun s => CWHs X s.1) (fun s => Cls s.1)
    (fun s => cutWindowResLayerHom_comm (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s.1)
    (fun s => cutWindowResLayerHom_one_mul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
      (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s.1)
    cRP cRI
    (cutResProj_fixed (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ)
    (cutResProj_smul (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ)
    (cutResProj_incl (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ)
    (cutResProj_incl_of_ne (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ)
    (sum_cutResIncl_cutResProj (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj)
      (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ)

theorem cutResLoadingEquiv_apply_val (v : CRS) (s : RO) :
    (cutResLoadingEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j) (hj := hj) (θ := θ)
      (γ := γ) (ν₀ := ν₀) X hQ v s).val = cRP s v :=
  rfl

/-- **`Hom_W(L', S_cut(Res X)) ≃ ∏_{s red-ordered} Hom_W(L', e(l_s) · 𝕊Lay^c(Res X))`**
(Webster v3, Lemma 7.19, trace half, at the cut, step D4 on Hom), the target of
`capHomPlusCut`. -/
def cutResLoadingHomEquiv (L : Type) [AddCommGroup L] [Module Rw L] :
    (L →ₗ[Rw] CRS) ≃+ ∀ s : RO, (L →ₗ[Rw] CutWindowLayerCorner (k := k) (Q := Q) (Λ := Λ)
      (Λc := Λc) (j := j) (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s.1) :=
  (linearMapCongrRightAdd (cutResLoadingEquiv (k := k) (Q := Q) (Λ := Λ) (Λc := Λc) (j := j)
    (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ)).trans linearMapPiAddEquiv

end Stendhal.CupCap

end Categorification
