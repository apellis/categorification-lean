/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DG.Derived.Bar
import DG.Homotopy.Comparison

/-!
# The bar resolution of a dg bimodule

Let `A` be a dg ring and `M` a dg `(A, B)`-bimodule, for a ring `B` concentrated in degree `0`.
The bar construction `Bar(A, M) = ⨁_{n ≥ 0} A ⊗ (A⟦1⟧)^{⊗ n} ⊗ M` of dg-lean (`DG.Bar`), with
`A` acting on the first factor, is functorial in `M` for chain endomorphisms of `M` commuting
with `A`: such a map `φ` acts on the last factor (`barMap`). Taking for `φ` the right
multiplications of `M` makes `Bar(A, M)` a dg `(A, B)`-bimodule (`instDGBimodule`), and the
augmentation `Bar(A, M) → M` is a map of bimodules (`augmentation_op_smul`). Since the
augmentation is a quasi-isomorphism (`DG.Bar.isQuasiIso_augmentation`), this is a bimodule
resolution of `M`, K-projective over `A` when its terms are (`DG.Bar.isKProjective`).

It supplies the bimodule resolutions in the bimodule form of B. Webster, *Knot invariants and
higher representation theory*, arXiv:1309.3796v3, proof of Proposition 7.22 (b). The results
are generic dg algebra.

## Main definitions and results

* `Categorification.BarBimodule.levelMap`, `termMap`, `barMap`: `φ` on `(A⟦1⟧)^{⊗ n} ⊗ M`,
  on `A ⊗ (A⟦1⟧)^{⊗ n} ⊗ M` and on `Bar(A, M)`; `barMap_d`, `barMap_smul`, `barMap_mem`.
* `Categorification.BarBimodule.instDGBimodule`: `Bar(A, M)` is a dg `(A, B)`-bimodule.
* `Categorification.BarBimodule.augmentation_op_smul`: the augmentation is right `B`-linear.
-/

open DG DG.Bar TensorProduct MulOpposite

universe u

noncomputable section

namespace Categorification.BarBimodule

section Map

variable {A : Type u} [Ring A] [DGAddCommGroup A] [DGRing A]
  {M : Type u} [AddCommGroup M] [DGAddCommGroup M] [Module A M] [DGModule A M]

variable (A) in
/-- An additive endomorphism of a dg `A`-module of degree `0`, commuting with the differential
and with the action of `A`. -/
structure IsChainEnd (φ : M →+ M) : Prop where
  map_smul : ∀ (a : A) (m : M), φ (a • m) = a • φ m
  map_mem : ∀ {n : ℤ} {m : M}, m ∈ grading n → φ m ∈ grading n
  map_d : ∀ m : M, φ (d m) = d (φ m)

variable (A) in
/-- `φ` acting on the last factor of `(A⟦1⟧)^{⊗ n} ⊗ M`. -/
def levelMap (φ : M →+ M) : (n : ℕ) → T A M n →+ T A M n
  | 0 => φ
  | n + 1 => tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap φ n)

theorem levelMap_zero_apply (φ : M →+ M) (m : T A M 0) : levelMap A φ 0 m = φ m := rfl

theorem levelMap_succ_tmul (φ : M →+ M) (n : ℕ) (s : Shift 1 A) (x : T A M n) :
    levelMap A φ (n + 1) (s ⊗ₜ x) = s ⊗ₜ levelMap A φ n x := rfl

theorem levelMap_mem {φ : M →+ M} (hφ : IsChainEnd A φ) (n : ℕ) {k : ℤ} {x : T A M n}
    (hx : x ∈ grading k) : levelMap A φ n x ∈ grading k := by
  induction n generalizing k with
  | zero => exact hφ.map_mem hx
  | succ n ih =>
    exact tensorMap_mem (AddMonoidHom.id (Shift 1 A)) (levelMap A φ n) (fun h => h)
      (fun h => ih h) hx

theorem levelMap_d {φ : M →+ M} (hφ : IsChainEnd A φ) (n : ℕ) (x : T A M n) :
    levelMap A φ n (d x) = d (levelMap A φ n x) := by
  induction n with
  | zero => exact hφ.map_d x
  | succ n ih =>
    exact tensorMap_d (AddMonoidHom.id (Shift 1 A)) (levelMap A φ n) (fun h => h)
      (fun _ => rfl) ih x

section Generic

variable {X : Type*} [AddCommGroup X] [DGAddCommGroup X]

omit [DGRing A] in
/-- The recursion step `DG.Bar.stepHom` commutes with a map `L` on the last factor if `f`
does. -/
theorem stepHom_tensorMap {f : A ⊗[ℤ] X →+ X} {L : X →+ X}
    (hL : ∀ y, f (tensorMap (AddMonoidHom.id A) L y) = L (f y))
    (y : A ⊗[ℤ] (Shift 1 A ⊗[ℤ] X)) :
    stepHom f (tensorMap (AddMonoidHom.id A) (tensorMap (AddMonoidHom.id (Shift 1 A)) L) y) =
      tensorMap (AddMonoidHom.id (Shift 1 A)) L (stepHom f y) := by
  induction y using induction_on₃ with
  | zero => simp
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
  | @tmul i j l a₀ a₁ x ha₀ _ _ =>
    have h := hL (a₁ ⊗ₜ x)
    rw [tensorMap_tmul, AddMonoidHom.id_apply] at h
    rw [tensorMap_tmul, AddMonoidHom.id_apply, tensorMap_tmul, AddMonoidHom.id_apply,
      stepHom_tmul _ ha₀, stepHom_tmul _ ha₀, h, map_units_zsmul, map_sub, tensorMap_tmul,
      tensorMap_tmul, AddMonoidHom.id_apply, AddMonoidHom.id_apply]

omit [DGAddCommGroup A] [DGRing A] [DGAddCommGroup X] in
/-- The desuspension commutes with a map on the last factor. -/
theorem desusp_tensorMap (L : X →+ X) (z : Shift 1 A ⊗[ℤ] X) :
    desusp A X (tensorMap (AddMonoidHom.id (Shift 1 A)) L z) =
      tensorMap (AddMonoidHom.id A) L (desusp A X z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    obtain ⟨a, rfl⟩ := Shift.mk_surjective s
    rfl
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]

end Generic

/-- `φ` commutes with the action map of every level. -/
theorem levelMap_act {φ : M →+ M} (hφ : IsChainEnd A φ) (n : ℕ) (y : A ⊗[ℤ] T A M n) :
    (level A M n).act (tensorMap (AddMonoidHom.id A) (levelMap A φ n) y) =
      levelMap A φ n ((level A M n).act y) := by
  induction n with
  | zero =>
    induction y using TensorProduct.inductionOn with
    | tmul a m => exact (hφ.map_smul a m).symm
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
  | succ n ih => exact stepHom_tensorMap ih y

/-- `φ` acting on the last factor of the term `A ⊗ (A⟦1⟧)^{⊗ n} ⊗ M`. -/
def termMap (φ : M →+ M) (n : ℕ) : Term A M n →+ Term A M n :=
  tensorMap (AddMonoidHom.id A) (levelMap A φ n)

theorem termMap_tmul (φ : M →+ M) (n : ℕ) (a : A) (x : T A M n) :
    termMap φ n (a ⊗ₜ x) = a ⊗ₜ levelMap A φ n x := rfl

theorem termMap_smul (φ : M →+ M) (n : ℕ) (a : A) (y : Term A M n) :
    termMap φ n (a • y) = a • termMap φ n y := by
  induction y using TensorProduct.inductionOn with
  | tmul a' x => rw [smul_tmul', termMap_tmul, termMap_tmul, smul_tmul']
  | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, smul_add]

theorem termMap_mem {φ : M →+ M} (hφ : IsChainEnd A φ) (n : ℕ) {k : ℤ} {y : Term A M n}
    (hy : y ∈ grading k) : termMap φ n y ∈ grading k :=
  tensorMap_mem (AddMonoidHom.id A) (levelMap A φ n) (fun h => h)
    (fun h => levelMap_mem hφ n h) hy

theorem termMap_d {φ : M →+ M} (hφ : IsChainEnd A φ) (n : ℕ) (y : Term A M n) :
    termMap φ n (d y) = d (termMap φ n y) :=
  tensorMap_d (AddMonoidHom.id A) (levelMap A φ n) (fun h => h) (fun _ => rfl)
    (levelMap_d hφ n) y

theorem barComp_termMap {φ : M →+ M} (hφ : IsChainEnd A φ) (n : ℕ) (y : Term A M (n + 1)) :
    barComp n (termMap φ (n + 1) y) = termMap φ n (barComp n y) :=
  calc barComp n (termMap φ (n + 1) y)
      = desusp A (T A M n) ((level A M (n + 1)).act (termMap φ (n + 1) y)) := rfl
    _ = desusp A (T A M n) (tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A φ n)
          ((level A M (n + 1)).act y)) := congrArg (desusp A (T A M n)) (levelMap_act hφ (n + 1) y)
    _ = termMap φ n (desusp A (T A M n) ((level A M (n + 1)).act y)) := desusp_tensorMap _ _
    _ = termMap φ n (barComp n y) := rfl

variable (A M) in
/-- `φ` acting on the last factor of `Bar(A, M)`, componentwise. -/
def barMap (φ : M →+ M) : Bar A M →+ Bar A M :=
  DirectSum.map fun n => termMap φ n

theorem coeff_barMap (φ : M →+ M) (x : Bar A M) (n : ℕ) :
    coeff n (barMap A M φ x) = termMap φ n (coeff n x) :=
  rfl

theorem barMap_smul (φ : M →+ M) (a : A) (x : Bar A M) :
    barMap A M φ (a • x) = a • barMap A M φ x :=
  ext fun n => by rw [coeff_barMap, coeff_smul, coeff_smul, coeff_barMap, termMap_smul]

theorem barMap_mem {φ : M →+ M} (hφ : IsChainEnd A φ) {k : ℤ} {x : Bar A M}
    (hx : x ∈ grading k) : barMap A M φ x ∈ grading k := fun n => by
  change coeff n (barMap A M φ x) ∈ _
  rw [coeff_barMap]
  exact termMap_mem hφ n (hx n)

theorem barMap_d {φ : M →+ M} (hφ : IsChainEnd A φ) (x : Bar A M) :
    barMap A M φ (d x) = d (barMap A M φ x) :=
  ext fun n => by
    rw [coeff_barMap, coeff_d, coeff_d, coeff_barMap, coeff_barMap, map_add, termMap_d hφ,
      barComp_termMap hφ]

section GenericMaps

variable {Y X : Type*} [AddCommGroup Y] [AddCommGroup X]

omit [Ring A] [DGAddCommGroup A] [DGRing A] [AddCommGroup M] [DGAddCommGroup M] [Module A M]
  [DGModule A M] in
theorem tensorMap_id_comp (L L' : X →+ X) :
    tensorMap (AddMonoidHom.id Y) (L.comp L') =
      (tensorMap (AddMonoidHom.id Y) L).comp (tensorMap (AddMonoidHom.id Y) L') := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul y x => rfl
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

omit [Ring A] [DGAddCommGroup A] [DGRing A] [AddCommGroup M] [DGAddCommGroup M] [Module A M]
  [DGModule A M] in
theorem tensorMap_id_id :
    tensorMap (AddMonoidHom.id Y) (AddMonoidHom.id X) = AddMonoidHom.id (Y ⊗[ℤ] X) := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul y x => rfl
  | add z z' hz hz' => rw [map_add, hz, hz', map_add]

omit [Ring A] [DGAddCommGroup A] [DGRing A] [AddCommGroup M] [DGAddCommGroup M] [Module A M]
  [DGModule A M] in
theorem tensorMap_id_add (L L' : X →+ X) :
    tensorMap (AddMonoidHom.id Y) (L + L') =
      tensorMap (AddMonoidHom.id Y) L + tensorMap (AddMonoidHom.id Y) L' := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul y x => exact tmul_add y (L x) (L' x)
  | add z z' hz hz' =>
    rw [map_add, hz, hz', AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      AddMonoidHom.add_apply, map_add, map_add]
    abel

omit [Ring A] [DGAddCommGroup A] [DGRing A] [AddCommGroup M] [DGAddCommGroup M] [Module A M]
  [DGModule A M] in
theorem tensorMap_id_zero :
    tensorMap (AddMonoidHom.id Y) (0 : X →+ X) = 0 := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul y x => exact tmul_zero X y
  | add z z' hz hz' => simp [hz, hz']

end GenericMaps

theorem levelMap_comp (φ ψ : M →+ M) (n : ℕ) :
    levelMap A (φ.comp ψ) n = (levelMap A φ n).comp (levelMap A ψ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A (φ.comp ψ) n) =
      (tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A φ n)).comp
        (tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A ψ n))
    rw [ih, tensorMap_id_comp]

theorem levelMap_id (n : ℕ) : levelMap A (AddMonoidHom.id M) n = AddMonoidHom.id _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A (AddMonoidHom.id M) n) =
      AddMonoidHom.id (Shift 1 A ⊗[ℤ] T A M n)
    rw [ih, tensorMap_id_id]

theorem levelMap_add (φ ψ : M →+ M) (n : ℕ) :
    levelMap A (φ + ψ) n = levelMap A φ n + levelMap A ψ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A (φ + ψ) n) =
      tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A φ n) +
        tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A ψ n)
    rw [ih, tensorMap_id_add]

theorem levelMap_zero_map (n : ℕ) : levelMap A (0 : M →+ M) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorMap (AddMonoidHom.id (Shift 1 A)) (levelMap A (0 : M →+ M) n) =
      (0 : Shift 1 A ⊗[ℤ] T A M n →+ Shift 1 A ⊗[ℤ] T A M n)
    rw [ih, tensorMap_id_zero]

theorem levelMap_comp_apply (φ ψ : M →+ M) (n : ℕ) (x : T A M n) :
    levelMap A (φ.comp ψ) n x = levelMap A φ n (levelMap A ψ n x) := by
  rw [levelMap_comp]; rfl

theorem levelMap_id_apply (n : ℕ) (x : T A M n) : levelMap A (AddMonoidHom.id M) n x = x := by
  rw [levelMap_id]; rfl

theorem levelMap_add_apply (φ ψ : M →+ M) (n : ℕ) (x : T A M n) :
    levelMap A (φ + ψ) n x = levelMap A φ n x + levelMap A ψ n x := by
  rw [levelMap_add]; rfl

theorem levelMap_zero_map_apply (n : ℕ) (x : T A M n) : levelMap A (0 : M →+ M) n x = 0 := by
  rw [levelMap_zero_map]; rfl

theorem termMap_congr {φ ψ : M →+ M} (h : ∀ n (x : T A M n), levelMap A φ n x = levelMap A ψ n x)
    (n : ℕ) (y : Term A M n) : termMap φ n y = termMap ψ n y := by
  induction y using TensorProduct.inductionOn with
  | tmul a x => rw [termMap_tmul, termMap_tmul, h]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy']

theorem barMap_comp_apply (φ ψ : M →+ M) (x : Bar A M) :
    barMap A M (φ.comp ψ) x = barMap A M φ (barMap A M ψ x) :=
  ext fun n => by
    rw [coeff_barMap, coeff_barMap, coeff_barMap]
    induction coeff n x using TensorProduct.inductionOn with
    | tmul a y => rw [termMap_tmul, termMap_tmul, termMap_tmul, levelMap_comp_apply]
    | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']

theorem barMap_id_apply (x : Bar A M) : barMap A M (AddMonoidHom.id M) x = x :=
  ext fun n => by
    rw [coeff_barMap]
    induction coeff n x using TensorProduct.inductionOn with
    | tmul a y => rw [termMap_tmul, levelMap_id_apply]
    | add y y' hy hy' => rw [map_add, hy, hy']

theorem barMap_add_apply (φ ψ : M →+ M) (x : Bar A M) :
    barMap A M (φ + ψ) x = barMap A M φ x + barMap A M ψ x :=
  ext fun n => by
    rw [coeff_barMap, map_add, coeff_barMap, coeff_barMap]
    induction coeff n x using TensorProduct.inductionOn with
    | tmul a y => rw [termMap_tmul, termMap_tmul, termMap_tmul, levelMap_add_apply, tmul_add]
    | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']; abel

theorem barMap_zero_apply (x : Bar A M) : barMap A M (0 : M →+ M) x = 0 :=
  ext fun n => by
    rw [coeff_barMap, map_zero]
    induction coeff n x using TensorProduct.inductionOn with
    | tmul a y => rw [termMap_tmul, levelMap_zero_map_apply, tmul_zero]
    | add y y' hy hy' => rw [map_add, hy, hy', add_zero]

/-- The augmentation commutes with `φ`. -/
theorem augmentation_barMap {φ : M →+ M} (hφ : IsChainEnd A φ) (x : Bar A M) :
    augmentation A M (barMap A M φ x) = φ (augmentation A M x) := by
  rw [augmentation_apply, augmentation_apply, coeff_barMap]
  exact levelMap_act hφ 0 (coeff 0 x)

end Map

/-! ### The right action -/

section Right

open scoped DG.DegreeZero

variable {A : Type u} [Ring A] [DGAddCommGroup A] [DGRing A]
  {M : Type u} [AddCommGroup M] [DGAddCommGroup M] [Module A M]
  {B : Type*} [Ring B] [Module Bᵐᵒᵖ M] [DGBimodule A B M]

omit [DGRing A] in
theorem isChainEnd_op_smul (b : Bᵐᵒᵖ) :
    IsChainEnd A (DistribSMul.toAddMonoidHom M b : M →+ M) where
  map_smul a m := (smul_comm a b m).symm
  map_mem {n m} hm := by
    induction b using MulOpposite.rec' with
    | h b =>
    have h := op_smul_mem_grading (DegreeZero.mem_grading_iff.mpr (Or.inl rfl) : b ∈ grading 0) hm
    rwa [add_zero] at h
  map_d m := by
    induction b using MulOpposite.rec' with
    | h b =>
    induction m using DG.induction_on with
    | h_zero => simp
    | h_add m m' hm hm' => simp only [map_add, hm, hm']
    | @h_homogeneous n m =>
      change op b • d (m : M) = d (op b • (m : M))
      rw [d_op_smul m.2, DegreeZero.d_apply, op_zero, zero_smul, smul_zero, add_zero]

variable (A M B) in
/-- The right action of `B` on `Bar(A, M)`, on the last factor. -/
def rightHom : Bᵐᵒᵖ →+* AddMonoid.End (Bar A M) where
  toFun b := barMap A M (DistribSMul.toAddMonoidHom M b)
  map_one' := AddMonoidHom.ext fun x => (congrArg (fun φ => barMap A M φ x)
    (AddMonoidHom.ext fun m => one_smul Bᵐᵒᵖ m)).trans (barMap_id_apply x)
  map_mul' b b' := AddMonoidHom.ext fun x => (congrArg (fun φ => barMap A M φ x)
    (AddMonoidHom.ext fun m => mul_smul b b' m)).trans (barMap_comp_apply _ _ x)
  map_zero' := AddMonoidHom.ext fun x => (congrArg (fun φ => barMap A M φ x)
    (AddMonoidHom.ext fun m => zero_smul Bᵐᵒᵖ m)).trans (barMap_zero_apply x)
  map_add' b b' := AddMonoidHom.ext fun x => (congrArg (fun φ => barMap A M φ x)
    (AddMonoidHom.ext fun m => add_smul b b' m)).trans (barMap_add_apply _ _ x)

/-- `Bar(A, M)` is a right `B`-module, `B` acting on the last factor. -/
instance instModuleOp : Module Bᵐᵒᵖ (Bar A M) := Module.compHom (Bar A M) (rightHom A M B)

theorem op_smul_def (b : Bᵐᵒᵖ) (x : Bar A M) :
    b • x = barMap A M (DistribSMul.toAddMonoidHom M b) x := rfl

instance instSMulCommClass : SMulCommClass A Bᵐᵒᵖ (Bar A M) where
  smul_comm a b x := by rw [op_smul_def, op_smul_def, barMap_smul]

instance instDGRightModule : DGRightModule B (Bar A M) where
  op_smul_mem' {i j b x} hb hx := by
    rcases DegreeZero.mem_grading_iff.mp hb with rfl | rfl
    · rw [add_zero, op_smul_def]
      exact barMap_mem (isChainEnd_op_smul (op b)) hx
    · rw [op_zero, zero_smul]
      exact zero_mem _
  d_op_smul' {j x} _ b := by
    rw [DegreeZero.d_apply, op_zero, zero_smul, smul_zero, add_zero, op_smul_def, op_smul_def,
      barMap_d (isChainEnd_op_smul (op b))]

/-- **`Bar(A, M)` is a dg `(A, B)`-bimodule**, `A` acting on the first factor and `B` on the
last. -/
instance instDGBimodule : DGBimodule A B (Bar A M) := DGBimodule.mk'

/-- **The augmentation `Bar(A, M) → M` is a map of `(A, B)`-bimodules.** -/
theorem augmentation_op_smul (b : B) (x : Bar A M) :
    augmentation A M (op b • x) = op b • augmentation A M x :=
  augmentation_barMap (isChainEnd_op_smul (op b)) x

end Right

end Categorification.BarBimodule
