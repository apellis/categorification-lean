/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CornerInducedCoinduced
import Categorification.Algebra.RightOrthogonalPullback

/-!
# Base change of a module induced from a corner

Let `φ : A → Ā` and `π : D → D̄` be surjective algebra maps, and `ι : D → A`, `ῑ : D̄ → Ā`
non-unital algebra maps with `φ ∘ ι = ῑ ∘ π`. For a `D̄`-module `V` (a `D`-module through `π`),
consider the induced module `M = A e ⊗_D V`, `e = ι(1)` (`CornerLeftIdeal`). If the kernel of
`φ` kills `M`, then `M` is an `Ā`-module (`moduleOfKerKilled`) and

  `A e ⊗_D V ≅ Ā ē ⊗_{D̄} V`, `z ⊗ v ↦ φ(z) ⊗ v`

(`cornerBaseChangeEquiv`), compatibly with the actions (`cornerBaseChangeMap_smul`). So right
orthogonality of `Ā ē ⊗_{D̄} V` over `Ā` (for instance from the identity (IC′),
`isRightOrthogonal_inducedCorner`) passes to `M` with its `Ā`-structure
(`isRightOrthogonal_of_cornerBaseChange`).

This is the base change step (B-e) of Claim B in the trace half of B. Webster, *Knot invariants
and higher representation theory*, arXiv:1309.3796v3, proof of Lemma 7.19: a layer of the
head-strand filtration is induced over the KLR algebra of the window from a black block on the
left, and the KLR algebra acts on it through Webster's algebra `T̃`; the comparison with the
module induced over `T̃` needs no basis of either side, only that the kernel of `R → T̃` acts by
zero. Webster's proof does not spell this out.

## Main definitions

* `Categorification.moduleOfKerKilled`, `Categorification.submoduleOfKerKilled`,
  `Categorification.layerOfKerKilledEquiv`, `Categorification.cornerBaseChangeMap`,
  `Categorification.cornerBaseChangeEquiv`.

## Main results

* `Categorification.ker_smul_layer`, `Categorification.cornerBaseChangeMap_smul`,
  `Categorification.isRightOrthogonal_of_cornerBaseChange`.
-/

set_option linter.style.haveILetI false

universe u

noncomputable section

namespace Categorification

open MulOpposite

section KerKilled

variable {R Rb : Type u} [Ring R] [Ring Rb] (ρ : R →+* Rb) (hρ : Function.Surjective ρ)

/-- **An `R`-module killed by the kernel of the surjection `ρ` as an `R̄`-module.** -/
abbrev moduleOfKerKilled (P : Type u) [AddCommGroup P] [Module R P]
    (hP : ∀ a, ρ a = 0 → ∀ p : P, a • p = 0) : Module Rb P :=
  Module.compHom P (endOfKerAnnihilates ρ hρ P hP)

theorem moduleOfKerKilled_smul (P : Type u) [AddCommGroup P] [Module R P]
    (hP : ∀ a, ρ a = 0 → ∀ p : P, a • p = 0) (r : R) (p : P) :
    letI := moduleOfKerKilled ρ hρ P hP; ρ r • p = r • p :=
  endOfKerAnnihilates_apply ρ hρ P hP r p

/-- **The kernel of `ρ` kills every layer `F / G` of a module it kills.** -/
theorem ker_smul_layer {E : Type u} [AddCommGroup E] [Module R E] (F G : Submodule R E)
    (hE : ∀ a, ρ a = 0 → ∀ x : E, a • x = 0) (a : R) (ha : ρ a = 0) (y : F.map G.mkQ) :
    a • y = 0 := by
  obtain ⟨_, ⟨x, _, rfl⟩⟩ := y
  apply Subtype.ext
  change a • G.mkQ x = 0
  rw [← map_smul, hE a ha x, map_zero]

variable {E : Type u} [AddCommGroup E] [Module R E]
  (hE : ∀ a, ρ a = 0 → ∀ x : E, a • x = 0)

/-- A submodule of a module killed by the kernel has the same carrier over the quotient. -/
def submoduleOfKerKilled (F : Submodule R E) :
    letI := moduleOfKerKilled ρ hρ E hE
    Submodule Rb E :=
  letI := moduleOfKerKilled ρ hρ E hE
  { F.toAddSubmonoid with
    smul_mem' := fun b x hx => by
      obtain ⟨a, rfl⟩ := hρ b
      rw [moduleOfKerKilled_smul ρ hρ E hE]
      exact F.smul_mem a hx }

/-- Descending the action on the two filtration steps gives the same layer as descending
the action on their quotient. The equivalence keeps the quotient class of each representative. -/
def layerOfKerKilledEquiv (F G : Submodule R E) :
    letI := moduleOfKerKilled ρ hρ E hE
    let F' := submoduleOfKerKilled ρ hρ hE F
    let G' := submoduleOfKerKilled ρ hρ hE G
    letI := moduleOfKerKilled ρ hρ (F.map G.mkQ) (ker_smul_layer ρ F G hE)
    F'.map G'.mkQ ≃ₗ[Rb] F.map G.mkQ := by
  letI := moduleOfKerKilled ρ hρ E hE
  let F' := submoduleOfKerKilled ρ hρ hE F
  let G' := submoduleOfKerKilled ρ hρ hE G
  letI := moduleOfKerKilled ρ hρ (F.map G.mkQ) (ker_smul_layer ρ F G hE)
  change F'.map G'.mkQ ≃ₗ[Rb] F.map G.mkQ
  refine { AddEquiv.refl (F.map G.mkQ) with map_smul' := ?_ }
  intro b x
  obtain ⟨a, rfl⟩ := hρ b
  change (ρ a • x : F'.map G'.mkQ) = (ρ a • (show F.map G.mkQ from x) : F.map G.mkQ)
  rw [moduleOfKerKilled_smul ρ hρ (F.map G.mkQ) (ker_smul_layer ρ F G hE)]
  apply Subtype.ext
  have hq (q : E ⧸ G') :
      (ρ a • q : E ⧸ G') = a • (show E ⧸ G from q) := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective G' q
    exact congrArg (fun y => (Submodule.Quotient.mk y : E ⧸ G))
      (moduleOfKerKilled_smul ρ hρ E hE a z)
  exact hq x.val

end KerKilled

section BaseChange

variable {k : Type u} [CommRing k] {A Ab D Db : Type u} [Ring A] [Algebra k A] [Ring Ab]
  [Algebra k Ab] [Ring D] [Algebra k D] [Ring Db] [Algebra k Db]
  {φ : A →ₐ[k] Ab} {π : D →ₐ[k] Db} {ι : D →ₙₐ[k] A} {ιb : Db →ₙₐ[k] Ab}
  (hcomp : ∀ d, φ (ι d) = ιb (π d))
  (V : Type u) [AddCommGroup V] [Module k V] [Module D V] [Module Db V]
  (hV : ∀ (d : D) (v : V), π d • v = d • v)

set_option hygiene false in
local notation "M" => BalancedTensor k A D (CornerLeftIdeal ι) V
set_option hygiene false in
local notation "Mb" => BalancedTensor k Ab Db (CornerLeftIdeal ιb) V

include hcomp in
theorem map_mem_cornerLeftIdeal (z : CornerLeftIdeal ι) : φ z.1 ∈ CornerLeftIdeal ιb := by
  change φ z.1 * ιb 1 = φ z.1
  rw [← map_one π, ← hcomp, ← map_mul, z.2]

/-- `z ↦ φ(z)`, from `A e` to `Ā ē`. -/
def cornerIdealMap : CornerLeftIdeal ι →ₗ[k] CornerLeftIdeal ιb where
  toFun z := ⟨φ z.1, map_mem_cornerLeftIdeal hcomp z⟩
  map_add' z z' := Subtype.ext (map_add φ z.1 z'.1)
  map_smul' c z := Subtype.ext (by
    change φ (c • z.1) = c • φ z.1
    exact map_smul φ c z.1)

theorem cornerIdealMap_coe (z : CornerLeftIdeal ι) : (cornerIdealMap hcomp z).1 = φ z.1 := rfl

include hV in
theorem cornerIdealMap_balanced (z : CornerLeftIdeal ι) (d : D) (v : V) :
    (BalancedTensor.tmul (cornerIdealMap hcomp (op d • z)) v : Mb) =
      BalancedTensor.tmul (cornerIdealMap hcomp z) (d • v) := by
  have h : cornerIdealMap hcomp (op d • z) = op (π d) • cornerIdealMap hcomp z := Subtype.ext (by
    change φ (z.1 * ι d) = φ z.1 * ιb (π d)
    rw [map_mul, hcomp])
  rw [h, BalancedTensor.op_smul_tmul, hV]

/-- **The base change map** `A e ⊗_D V → Ā ē ⊗_{D̄} V`, `z ⊗ v ↦ φ(z) ⊗ v`. -/
def cornerBaseChangeMap : M →ₗ[k] Mb :=
  BalancedTensor.lift ((BalancedTensor.mkBil k Ab Db (CornerLeftIdeal ιb) V).comp
      (cornerIdealMap hcomp))
    (fun z d v => cornerIdealMap_balanced hcomp V hV z d v)

theorem cornerBaseChangeMap_tmul (z : CornerLeftIdeal ι) (v : V) :
    cornerBaseChangeMap hcomp V hV (BalancedTensor.tmul z v) =
      BalancedTensor.tmul (cornerIdealMap hcomp z) v := rfl

/-- **The base change map is semilinear along `φ`.** -/
theorem cornerBaseChangeMap_smul (a : A) (x : M) :
    cornerBaseChangeMap hcomp V hV (a • x) = φ a • cornerBaseChangeMap hcomp V hV x := by
  induction x using BalancedTensor.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul z v =>
    rw [BalancedTensor.smul_tmul', cornerBaseChangeMap_tmul, cornerBaseChangeMap_tmul,
      BalancedTensor.smul_tmul']
    congr 1
    exact Subtype.ext (map_mul φ a z.1)
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

variable (hφ : Function.Surjective φ) (hπ : Function.Surjective π)
  (hker : ∀ a : A, φ a = 0 → ∀ x : M, a • x = 0)

set_option hygiene false in
local notation "MAb" => moduleOfKerKilled (φ : A →+* Ab) hφ M hker

theorem cornerKer_smul (a : A) (x : M) : letI := MAb; φ a • x = a • x :=
  moduleOfKerKilled_smul (φ : A →+* Ab) hφ M hker a x

/-- The unit `ι(1) ∈ A e`. -/
def cornerIdealUnit : CornerLeftIdeal ι := ⟨ι 1, by
  change ι 1 * ι 1 = ι 1
  rw [← map_mul, one_mul]⟩

theorem op_smul_cornerIdealUnit (d : D) : (op d • cornerIdealUnit (ι := ι)).1 = ι d := by
  change ι 1 * ι d = ι d
  rw [← map_mul, one_mul]

include hcomp hV hπ in
theorem cornerBaseChangeInv_balanced (zb : CornerLeftIdeal ιb) (db : Db) (v : V) :
    letI := MAb
    (op db • zb).1 • (BalancedTensor.tmul cornerIdealUnit v : M) =
      zb.1 • (BalancedTensor.tmul cornerIdealUnit (db • v) : M) := by
  letI := MAb
  obtain ⟨d, rfl⟩ := hπ db
  have h1 : (op (π d) • zb).1 = zb.1 * φ (ι d) := by
    change zb.1 * ιb (π d) = _
    rw [hcomp]
  have h2 : (φ (ι d) • (BalancedTensor.tmul cornerIdealUnit v : M)) =
      BalancedTensor.tmul cornerIdealUnit (π d • v) := by
    rw [cornerKer_smul V hφ hker, BalancedTensor.smul_tmul', hV, ← BalancedTensor.op_smul_tmul]
    congr 1
    apply Subtype.ext
    change ι d * ι 1 = (op d • cornerIdealUnit (ι := ι)).1
    rw [op_smul_cornerIdealUnit, ← map_mul, mul_one]
  rw [h1, mul_smul, h2]

omit [Module Db V] in
/-- The `k`-linearity of `z̄ ↦ z̄ · (ι(1) ⊗ v)` in `z̄`. -/
theorem cornerBaseChangeInv_smul_left (c : k) (zb : CornerLeftIdeal ιb) (v : V) :
    letI := MAb
    (c • zb).1 • (BalancedTensor.tmul cornerIdealUnit v : M) =
      c • (zb.1 • (BalancedTensor.tmul cornerIdealUnit v : M)) := by
  letI := MAb
  change (c • zb.1) • _ = _
  rw [Algebra.smul_def, mul_smul, ← AlgHom.commutes φ c]
  exact (cornerKer_smul V hφ hker _ _).trans (algebraMap_smul A c _)

omit [Module Db V] in
theorem cornerBaseChangeInv_smul_right (c : k) (zb : CornerLeftIdeal ιb) (v : V) :
    letI := MAb
    zb.1 • (BalancedTensor.tmul cornerIdealUnit (c • v) : M) =
      c • (zb.1 • (BalancedTensor.tmul cornerIdealUnit v : M)) := by
  letI := MAb
  rw [BalancedTensor.tmul_smul]
  have e1 : (c • (BalancedTensor.tmul cornerIdealUnit v : M)) =
      φ (algebraMap k A c) • (BalancedTensor.tmul cornerIdealUnit v : M) :=
    ((cornerKer_smul V hφ hker _ _).trans (algebraMap_smul A c _)).symm
  have e2 : (c • (zb.1 • (BalancedTensor.tmul cornerIdealUnit v : M))) =
      φ (algebraMap k A c) • (zb.1 • (BalancedTensor.tmul cornerIdealUnit v : M)) :=
    ((cornerKer_smul V hφ hker _ _).trans (algebraMap_smul A c _)).symm
  rw [e1, e2, ← mul_smul, ← mul_smul, AlgHom.commutes, Algebra.commutes]

/-- **The inverse** `Ā ē ⊗_{D̄} V → A e ⊗_D V`, `z̄ ⊗ v ↦ z̄ · (ι(1) ⊗ v)`. -/
def cornerBaseChangeInv : Mb →ₗ[k] M :=
  letI := MAb
  BalancedTensor.lift
    (LinearMap.mk₂ k (fun (zb : CornerLeftIdeal ιb) (v : V) =>
        zb.1 • (BalancedTensor.tmul cornerIdealUnit v : M))
      (fun z z' v => by rw [Submodule.coe_add, add_smul])
      (fun c z v => cornerBaseChangeInv_smul_left V hφ hker c z v)
      (fun z v v' => by rw [BalancedTensor.tmul_add, smul_add])
      (fun c z v => cornerBaseChangeInv_smul_right V hφ hker c z v))
    (fun z d v => cornerBaseChangeInv_balanced hcomp V hV hφ hπ hker z d v)

theorem cornerBaseChangeInv_tmul (zb : CornerLeftIdeal ιb) (v : V) :
    letI := MAb
    cornerBaseChangeInv hcomp V hV hφ hπ hker (BalancedTensor.tmul zb v) =
      zb.1 • (BalancedTensor.tmul cornerIdealUnit v : M) := rfl

/-- **Base change of the induced module**: `A e ⊗_D V ≅ Ā ē ⊗_{D̄} V` when the kernel of `φ`
kills `A e ⊗_D V`. -/
def cornerBaseChangeEquiv : M ≃ₗ[k] Mb :=
  LinearEquiv.ofLinearMap (cornerBaseChangeMap hcomp V hV)
    (cornerBaseChangeInv hcomp V hV hφ hπ hker)
    (by
      apply BalancedTensor.ext
      intro zb v
      rw [LinearMap.comp_apply, cornerBaseChangeInv_tmul, LinearMap.id_apply]
      obtain ⟨a, ha⟩ := hφ zb.1
      rw [← ha, cornerKer_smul V hφ hker, cornerBaseChangeMap_smul, cornerBaseChangeMap_tmul,
        BalancedTensor.smul_tmul']
      congr 1
      apply Subtype.ext
      change φ a * φ (ι 1) = zb.1
      rw [hcomp, map_one, ha]
      exact zb.2)
    (by
      apply BalancedTensor.ext
      intro z v
      rw [LinearMap.comp_apply, cornerBaseChangeMap_tmul, cornerBaseChangeInv_tmul,
        LinearMap.id_apply]
      rw [cornerIdealMap_coe, cornerKer_smul V hφ hker, BalancedTensor.smul_tmul']
      congr 1
      exact Subtype.ext z.2)

theorem cornerBaseChangeEquiv_apply (x : M) :
    cornerBaseChangeEquiv hcomp V hV hφ hπ hker x = cornerBaseChangeMap hcomp V hV x := rfl

/-- **The base change equivalence is `Ā`-linear**, for the `Ā`-structure of `A e ⊗_D V`. -/
def cornerBaseChangeEquivAb : letI := MAb; M ≃ₗ[Ab] Mb :=
  letI := MAb
  { cornerBaseChangeEquiv hcomp V hV hφ hπ hker with
    map_smul' := fun ab x => by
      obtain ⟨a, rfl⟩ := hφ ab
      change cornerBaseChangeMap hcomp V hV (φ a • x) = φ a • cornerBaseChangeMap hcomp V hV x
      rw [cornerKer_smul V hφ hker, cornerBaseChangeMap_smul] }

include hcomp hV hπ in
/-- **Right orthogonality of the induced module from that of its base change**: for an
`Ā`-module `L`, if `Ā ē ⊗_{D̄} V` is right orthogonal to `L` over `Ā`, so is `A e ⊗_D V` with
the `Ā`-structure through which `A` acts on it. -/
theorem isRightOrthogonal_of_cornerBaseChange {L : Type u} [AddCommGroup L] [Module Ab L]
    (h : IsRightOrthogonal Ab L Mb) : letI := MAb; IsRightOrthogonal Ab L M := by
  letI := MAb
  exact h.of_linearEquiv (cornerBaseChangeEquivAb hcomp V hV hφ hπ hker).symm

end BaseChange

end Categorification
