/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlockKernelDerivedOrdinary
import Categorification.WeightedKLR.RedStrands.AdjacentBlockSlide
import Categorification.WeightedKLR.RedStrands.BraidedStandardDerived
import DG.Module.TensorProductOverExact
import Categorification.Algebra.DerivedTensorLayerFiltration

set_option backward.isDefEq.respectTransparency false

/-!
# The ordinary braid of a partial standard

Part of the proof of Webster, arXiv:1309.3796v2, §6.1, Proposition 6.9 (v3: Proposition 6.10).
Let `t` be a loading of red order `κ₁ = L ++ b :: a :: M` and let `κ₀ = L ++ a :: b :: M` be the
order with `a` and `b` exchanged. The partial standard of Lemma 6.8 is the loading projective
`e(t) T` modulo the loadings of order `κ₁` whose retained root is strictly higher than that of
`t`. Its ordinary tensor with the braid bimodule `B(κ₁, κ₀)` is the cut `e(t) B(κ₁, κ₀)` modulo
the diagrams through loadings of order `κ₀` with strictly higher retained root.

The forward map multiplies. It is well defined because a diagram of the crossing bimodule
factors through a higher loading of the top order exactly when it factors through one of the
bottom order (`mem_blockUpperIdeal_iff`). The inverse inserts `e(t)` in the tensor.

The higher-cut submodule is the idempotent trace on the first braid column. A column
filtration with an annihilated prefix and a generated tail gives a filtration of this
submodule (`braidCutUpper_hasFiltration`).

For the double-braid presentation in the trace half of Webster v3, Lemma 7.19, tensoring
this first column quotient with the return braid gives a canonical surjection. Its kernel is
the image of the tensor of the higher retained-boundary submodule (`returnBraidCutMk_exact`).
-/

noncomputable section

namespace Categorification.Stendhal.BraidedStendhalAlgebra

open CategoryTheory KLR MulOpposite DG DG.DegreeZero CornerEndomorphism
open scoped DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance 1200] Ring.toIntAlgebra

variable {I : Type} [DecidableEq I] {k : Type*} [CommRing k] {ℓ : ℕ} {ν : Multiset I}
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
    (t : KLR.Seq (stendhalWeight ℓ ν)) (a b : Fin ℓ) (κ : List (Fin ℓ))

local notation "V" => ViolQuotient k Q Λ ν
local notation "mk" => violMk k Q Λ ν
local notation "pt" => mk (ofKLR k Q Λ ν (KLRAlgebra.e t))
local notation:max "E" κ:arg => mk (redProj k Q Λ ν κ)
local notation "T" => IsIdempotentElem.Corner (isIdempotentElem_violMk_redProj k Q Λ ν (redWord t))
local notation "U" => IsIdempotentElem.Corner (isIdempotentElem_violMk_redProj k Q Λ ν κ)
local notation "Braid" => OpBimodule T (braidingBimodule k Q Λ ν (redWord t) κ)
local notation "P" => rIdeal (orderedLoadingIdem Q Λ t)
local notation "K" => blockLoadingKernel Q Λ t a b
local notation "J" => blockUpperIdeal k Q Λ ν a b (adjacentBlockRoot a b t)

/-- The diagrams of `e(t) V e_κ` that factor through a loading of order `κ` whose retained root
is strictly higher than that of `t`. -/
def braidCutUpper : Submodule Uᵐᵒᵖ (violCorner k Q Λ ν t κ) where
  carrier := {y | y.1 ∈ J κ}
  zero_mem' := (J κ).zero_mem
  add_mem' {x y} hx hy := (J κ).add_mem (x := x.1) (y := y.1) hx hy
  smul_mem' u y hy := by
    change y.1 * u.unop.1 ∈ J κ
    exact TwoSidedIdeal.mul_mem_right _ _ _ hy

section HigherCutTrace

local notation "Column" => violCorner k Q Λ ν t κ
local notation:max "load" u:arg => mk (ofKLR k Q Λ ν (KLRAlgebra.e u))

/-- The target-order idempotents at strictly higher retained roots of the first braid column. -/
def braidCutHigherIdempotents : Set Uᵐᵒᵖ :=
  {e | ∃ (u : Seq (stendhalWeight ℓ ν)) (hu : redWord u = κ),
    adjacentBlockRoot a b t < adjacentBlockRoot a b u ∧
      e = op (orderedLoadingIdemAt Q Λ κ u hu)}

private theorem braidCutHigherIdempotent (e : Uᵐᵒᵖ)
    (he : e ∈ braidCutHigherIdempotents Q Λ t a b κ) : IsIdempotentElem e := by
  obtain ⟨u, hu, _, rfl⟩ := he
  change op (orderedLoadingIdemAt Q Λ κ u hu * orderedLoadingIdemAt Q Λ κ u hu) =
    op (orderedLoadingIdemAt Q Λ κ u hu)
  congr 1
  apply Subtype.ext
  change load u * load u = load u
  rw [← map_mul, ← map_mul, KLRAlgebra.e_mul_self]

/-- Webster v3, proof of Lemma 7.19, trace half, using the retained-order ideal of
Lemma 6.9. The higher cut of a braid column is the trace of the higher target-order
loading idempotents on the column. -/
theorem braidCutUpper_eq_idempotentTrace :
    braidCutUpper Q Λ t a b κ = ModuleFiltration.idempotentTrace
      (braidCutHigherIdempotents Q Λ t a b κ) (ModuleCat.of Uᵐᵒᵖ Column) := by
  let G := ModuleFiltration.idempotentTrace
    (braidCutHigherIdempotents Q Λ t a b κ) (ModuleCat.of Uᵐᵒᵖ Column)
  change braidCutUpper Q Λ t a b κ = G
  have hleft : pt * pt = pt := by rw [← map_mul, ← map_mul, KLRAlgebra.e_mul_self]
  have hright : E κ * E κ = E κ := (isIdempotentElem_violMk_redProj k Q Λ ν κ).eq
  let cut : V →+ Column :=
    { toFun := fun z => ⟨pt * z * E κ, mem_violCorner_iff.2 ⟨by
        rw [← mul_assoc, ← mul_assoc, hleft], by rw [mul_assoc, hright]⟩⟩
      map_zero' := Subtype.ext (show pt * 0 * E κ = 0 by rw [mul_zero, zero_mul])
      map_add' := fun x y => Subtype.ext
        (show pt * (x + y) * E κ = pt * x * E κ + pt * y * E κ by rw [mul_add, add_mul]) }
  apply le_antisymm
  · intro x hx
    change x.1 ∈ J κ at hx
    have step (v : V) (hv : v ∈ J κ) : ∀ z w, cut (z * v * w) ∈ G := by
      induction hv using TwoSidedIdeal.span_induction with
      | mem v hv =>
        obtain ⟨u, hu, hgt, rfl⟩ := hv
        intro z w
        let d : U := ⟨E κ * w * E κ, w, rfl⟩
        let e : Uᵐᵒᵖ := op (orderedLoadingIdemAt Q Λ κ u hu)
        have hel : E κ * load u = load u := by
          rw [← map_mul, redProj_mul_e, ite_eq_left hu]
        have her : load u * E κ = load u := by
          rw [← map_mul, e_mul_redProj, ite_eq_left hu]
        have he : e ∈ braidCutHigherIdempotents Q Λ t a b κ := ⟨u, hu, hgt, rfl⟩
        have hcut : cut (z * load u * w) = op d • (e • cut z) := by
          apply Subtype.ext
          change pt * (z * load u * w) * E κ = (pt * z * E κ * load u) * (E κ * w * E κ)
          calc
            _ = ((pt * z) * load u) * (w * E κ) := by simp only [mul_assoc]
            _ = (((pt * z) * (E κ * load u)) * E κ) * (w * E κ) := by
              rw [hel, mul_assoc (pt * z) (load u) (E κ), her]
            _ = _ := by simp only [mul_assoc]
        change cut (z * load u * w) ∈ G
        exact hcut.symm ▸ G.smul_mem _ (Submodule.subset_span ⟨e, he, cut z, rfl⟩)
      | zero => intro z w; simpa only [mul_zero, zero_mul, map_zero] using G.zero_mem
      | add x y _ _ hx hy =>
        intro z w
        rw [mul_add, add_mul, map_add]
        exact G.add_mem (hx z w) (hy z w)
      | neg x _ hx =>
        intro z w
        rw [mul_neg, neg_mul, map_neg]
        exact G.neg_mem (hx z w)
      | left_absorb z x _ hx =>
        intro u w
        simpa only [mul_assoc] using hx (u * z) w
      | right_absorb z x _ hx =>
        intro u w
        simpa only [mul_assoc] using hx u (z * w)
    have hcut : cut x.1 = x := Subtype.ext (by
      change pt * x.1 * E κ = x.1
      rw [(mem_violCorner_iff.1 x.2).1, (mem_violCorner_iff.1 x.2).2])
    have hh : cut x.1 ∈ G := by simpa only [one_mul, mul_one] using step x.1 hx 1 1
    exact hcut ▸ hh
  · apply Submodule.span_le.2
    rintro _ ⟨_, ⟨u, hu, hgt, rfl⟩, x, rfl⟩
    change x.1 * load u ∈ J κ
    exact (J κ).mul_mem_left _ _ (TwoSidedIdeal.subset_span ⟨u, hu, hgt, rfl⟩)

/-- The higher-cut submodule inherits the tail of a braid-column filtration when
the selected idempotents kill the prefix and generate every tail layer. The separation
of the column filtration is the route input for the trace half of Webster v3, Lemma 7.19. -/
theorem braidCutUpper_hasFiltration {ι : Type*} {L : ι → ModuleCat Uᵐᵒᵖ} {m n : List ι}
    (h : ModuleFiltration.HasFiltration L (m ++ n) (ModuleCat.of Uᵐᵒᵖ Column))
    (hkill : ∀ c ∈ m, ∀ e ∈ braidCutHigherIdempotents Q Λ t a b κ, ∀ x : L c, e • x = 0)
    (hgen : ∀ c ∈ n, ModuleFiltration.idempotentTrace (braidCutHigherIdempotents Q Λ t a b κ) (L c) = ⊤) :
    ModuleFiltration.HasFiltration L n (ModuleCat.of Uᵐᵒᵖ (braidCutUpper Q Λ t a b κ)) := by
  have htrace := h.idempotentTrace (braidCutHigherIdempotents Q Λ t a b κ)
    (braidCutHigherIdempotent Q Λ t a b κ) hkill hgen
  exact htrace.of_equiv (LinearEquiv.ofEq _ _ (braidCutUpper_eq_idempotentTrace Q Λ t a b κ).symm)

private theorem braidCutHigherStandard_trace_eq_top {u : Seq (stendhalWeight ℓ ν)}
    (hu : redWord u = κ) (hgt : adjacentBlockRoot a b t < adjacentBlockRoot a b u) :
    ModuleFiltration.idempotentTrace (braidCutHigherIdempotents Q Λ t a b κ)
      (ModuleCat.of Uᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u κ)) = ⊤ := by
  let e := orderedLoadingIdemAt Q Λ κ u hu
  let f := (violStandardUpper (k := k) (Q := Q) (Λ := Λ) u κ).mkQ
  have hleft : load u * load u = load u := by rw [← map_mul, ← map_mul, KLRAlgebra.e_mul_self]
  have hright : load u * E κ = load u := by rw [← map_mul, e_mul_redProj, ite_eq_left hu]
  let g : violCorner k Q Λ ν u κ := ⟨load u, mem_violCorner_iff.2 ⟨hleft, hright⟩⟩
  have hfix : op e • g = g := Subtype.ext hleft
  refine top_unique fun z _ => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (violStandardUpper (k := k) (Q := Q) (Λ := Λ) u κ) z
  have hx := mem_violCorner_iff.1 x.2
  let d : U := ⟨x.1, (Subsemigroup.mem_corner_iff (isIdempotentElem_violMk_redProj k Q Λ ν κ)).2
    ⟨by rw [← hx.1, ← mul_assoc, ← map_mul, redProj_mul_e, ite_eq_left hu], hx.2⟩⟩
  have hd : op d • g = x := Subtype.ext hx.1
  have hf : f x = op d • f g := (congrArg f hd.symm).trans (f.map_smul _ _)
  have he : op e ∈ braidCutHigherIdempotents Q Λ t a b κ := ⟨u, hu, hgt, rfl⟩
  have hg : f g = op e • f g := (congrArg f hfix.symm).trans (f.map_smul _ _)
  exact hf.symm ▸ Submodule.smul_mem _ (op d) (Submodule.subset_span ⟨op e, he, f g, hg⟩)

/-- In a column filtration by loading standards, a tail labelled by strictly higher retained
roots is generated by the selected idempotents. The remaining route input is that those
idempotents annihilate the preceding layers. -/
theorem braidCutUpper_hasStandardFiltration
    {m n : List {u : Seq (stendhalWeight ℓ ν) // redWord u = κ}}
    (h : ModuleFiltration.HasFiltration
      (fun u => ModuleCat.of Uᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ))
      (m ++ n) (ModuleCat.of Uᵐᵒᵖ Column))
    (hkill : ∀ u ∈ m, ∀ e ∈ braidCutHigherIdempotents Q Λ t a b κ,
      ∀ x : ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ, e • x = 0)
    (hgt : ∀ u ∈ n, adjacentBlockRoot a b t < adjacentBlockRoot a b u.1) :
    ModuleFiltration.HasFiltration
      (fun u => ModuleCat.of Uᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ))
      n (ModuleCat.of Uᵐᵒᵖ (braidCutUpper Q Λ t a b κ)) :=
  braidCutUpper_hasFiltration Q Λ t a b κ h hkill
    (fun u hu => braidCutHigherStandard_trace_eq_top Q Λ t a b κ u.2 (hgt u hu))

end HigherCutTrace

/-- The cut `e(t) V e_κ` modulo the diagrams through higher loadings of order `κ`. -/
def BraidCutQuotient : Type _ := violCorner k Q Λ ν t κ ⧸ braidCutUpper Q Λ t a b κ

instance : AddCommGroup (BraidCutQuotient Q Λ t a b κ) :=
  Submodule.Quotient.addCommGroup (braidCutUpper Q Λ t a b κ)

instance : Module Uᵐᵒᵖ (BraidCutQuotient Q Λ t a b κ) :=
  Submodule.Quotient.module (braidCutUpper Q Λ t a b κ)

/-- The first braid cut modulo its higher retained-root diagrams inherits the annihilated
prefix of the column filtration in Webster v3, proof of Lemma 7.19. -/
theorem braidCutQuotient_hasStandardFiltration
    {m n : List {u : Seq (stendhalWeight ℓ ν) // redWord u = κ}}
    (h : ModuleFiltration.HasFiltration
      (fun u => ModuleCat.of Uᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ))
      (m ++ n) (ModuleCat.of Uᵐᵒᵖ (violCorner k Q Λ ν t κ)))
    (hkill : ∀ u ∈ m, ∀ e ∈ braidCutHigherIdempotents Q Λ t a b κ,
      ∀ x : ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ, e • x = 0)
    (hgt : ∀ u ∈ n, adjacentBlockRoot a b t < adjacentBlockRoot a b u.1) :
    ModuleFiltration.HasFiltration
      (fun u => ModuleCat.of Uᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ))
      m (ModuleCat.of Uᵐᵒᵖ (BraidCutQuotient Q Λ t a b κ)) := by
  have hquot := h.quotientIdempotentTrace (braidCutHigherIdempotents Q Λ t a b κ)
    (braidCutHigherIdempotent Q Λ t a b κ) hkill
    (fun u hu => braidCutHigherStandard_trace_eq_top Q Λ t a b κ u.2 (hgt u hu))
  exact hquot.of_equiv
    (Submodule.quotEquivOfEq _ _ (braidCutUpper_eq_idempotentTrace Q Λ t a b κ).symm)

/-- The quotient map onto `BraidCutQuotient`. -/
def braidCutMk : violCorner k Q Λ ν t κ →ₗ[Uᵐᵒᵖ] BraidCutQuotient Q Λ t a b κ :=
  (braidCutUpper Q Λ t a b κ).mkQ

theorem braidCutMk_surjective : Function.Surjective (braidCutMk Q Λ t a b κ) :=
  Submodule.mkQ_surjective _

section ReturnBraid

local notation "Rev" => OpBimodule U (braidingBimodule k Q Λ ν κ (redWord t))
local notation "Column" => violCorner k Q Λ ν t κ
local notation "Upper" => braidCutUpper Q Λ t a b κ
local notation "CutQuot" => BraidCutQuotient Q Λ t a b κ
local notation "RT" X:max => TensorProductOver Uᵐᵒᵖ Rev X

private def returnTensorMap {X Y : Type*} [AddCommGroup X] [Module Uᵐᵒᵖ X]
    [AddCommGroup Y] [Module Uᵐᵒᵖ Y] (g : X →ₗ[Uᵐᵒᵖ] Y) : RT X →ₗ[Tᵐᵒᵖ] RT Y where
  __ := TensorProductOver.map LinearMap.id g
  map_smul' c x := by
    have h : (TensorProductOver.map LinearMap.id g).comp (DistribSMul.toAddMonoidHom (RT X) c) =
        (DistribSMul.toAddMonoidHom (RT Y) c).comp (TensorProductOver.map LinearMap.id g) :=
      TensorProductOver.addHom_ext fun _ _ => rfl
    exact DFunLike.congr_fun h x

private theorem returnTensorMap_exact
    {X Y Z : Type*} [AddCommGroup X] [Module Uᵐᵒᵖ X]
    [AddCommGroup Y] [Module Uᵐᵒᵖ Y] [AddCommGroup Z] [Module Uᵐᵒᵖ Z]
    (f : X →ₗ[Uᵐᵒᵖ] Y) (g : Y →ₗ[Uᵐᵒᵖ] Z) (h : Function.Exact f g)
    (hg : Function.Surjective g) :
    Function.Exact (returnTensorMap Q Λ t κ f) (returnTensorMap Q Λ t κ g) :=
  TensorProductOver.exact_map_id_of_surjective (M := Rev) f g h hg

/-- Apply the ordinary return braid to the retained-boundary quotient of the first
braid column. Webster v3, §7.3, proof of Lemma 7.19, trace half, double-braid presentation. -/
def returnBraidCutMk : RT Column →ₗ[Tᵐᵒᵖ] RT CutQuot :=
  returnTensorMap Q Λ t κ (braidCutMk Q Λ t a b κ)

/-- Apply the ordinary return braid to the inclusion of the higher retained-boundary
diagrams of the first braid column. -/
def returnBraidCutHigherMap : RT (↥Upper) →ₗ[Tᵐᵒᵖ] RT Column :=
  returnTensorMap Q Λ t κ (Upper).subtype

theorem returnBraidCutMk_surjective : Function.Surjective (returnBraidCutMk Q Λ t a b κ) := by
  intro z
  induction z using TensorProductOver.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul p z =>
    obtain ⟨x, rfl⟩ := braidCutMk_surjective Q Λ t a b κ z
    exact ⟨TensorProductOver.tmul Uᵐᵒᵖ p x, rfl⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

/-- The kernel of the return-braid quotient is the image of the higher-cut tensor.
This is the ordinary tensor sequence at the return crossing in the double-braid
presentation of Webster v3, Lemma 7.19. -/
theorem returnBraidCutMk_exact :
    Function.Exact (returnBraidCutHigherMap Q Λ t a b κ) (returnBraidCutMk Q Λ t a b κ) := by
  simpa only [returnBraidCutHigherMap, returnBraidCutMk] using
    returnTensorMap_exact Q Λ t κ (X := ↥Upper) (Y := Column) (Z := CutQuot)
      (Upper).subtype (braidCutMk Q Λ t a b κ)
      (LinearMap.exact_subtype_mkQ Upper) (braidCutMk_surjective Q Λ t a b κ)

/-- The ordinary return braid on a module at the intermediate order. -/
def returnBraidTensorModule (X : ModuleCat Uᵐᵒᵖ) : ModuleCat Tᵐᵒᵖ :=
  ModuleCat.of Tᵐᵒᵖ (RT X)

/-- The kernel of the ordinary return-braid quotient map as a module at the returning order. -/
def returnBraidCutKernelModule : ModuleCat Tᵐᵒᵖ :=
  ModuleCat.of Tᵐᵒᵖ (LinearMap.ker (returnBraidCutMk Q Λ t a b κ))

universe w

/-- If the return braid has no `Tor₁` on the retained-boundary quotient or on the
higher-cut layers, the kernel of the actual return-braid quotient map is filtered by the
ordinary return braids of those layers. This is the image kernel in the trace half of
Webster v3, Lemma 7.19. -/
theorem returnBraidCutMk_ker_hasFiltration
    [HasDerivedCategory.{w} Uᵐᵒᵖ] [HasDerivedCategory.{w} Tᵐᵒᵖ]
    {ι : Type*} {L : ι → ModuleCat Uᵐᵒᵖ} {n : List ι}
    (h : ModuleFiltration.HasFiltration L n (ModuleCat.of Uᵐᵒᵖ (↥Upper)))
    (hL : ∀ c ∈ n, CategoryTheory.Limits.IsZero ((DG.DerivedCategory.homologyFunctor (A := Tᵐᵒᵖ) ℤ (-1)).obj
      ((derivedTensor.{w} Tᵐᵒᵖ Uᵐᵒᵖ Rev).obj (DG.DerivedCategory.Q.obj
        ((degreeZeroModuleFunctor Uᵐᵒᵖ).obj (L c))))))
    (hQuot : CategoryTheory.Limits.IsZero ((DG.DerivedCategory.homologyFunctor (A := Tᵐᵒᵖ) ℤ (-1)).obj
      ((derivedTensor.{w} Tᵐᵒᵖ Uᵐᵒᵖ Rev).obj (DG.DerivedCategory.Q.obj
        ((degreeZeroModuleFunctor Uᵐᵒᵖ).obj (ModuleCat.of Uᵐᵒᵖ CutQuot)))))) :
    ModuleFiltration.HasFiltration (fun c => returnBraidTensorModule Q Λ t κ (L c)) n
      (returnBraidCutKernelModule Q Λ t a b κ) :=
  h.ordinaryTensorKer (A := Tᵐᵒᵖ) (B := Uᵐᵒᵖ) (M := Rev)
    (Y := ModuleCat.of Uᵐᵒᵖ Column) (Z := ModuleCat.of Uᵐᵒᵖ CutQuot)
    (Upper).subtype (braidCutMk Q Λ t a b κ)
    Subtype.val_injective (LinearMap.exact_subtype_mkQ Upper)
    (braidCutMk_surjective Q Λ t a b κ) hL hQuot

end ReturnBraid

instance : AddCommGroup P := Submodule.addCommGroup P
instance : Module Tᵐᵒᵖ P := Submodule.module P

/-- The partial standard `e(t) T / K` of Lemma 6.8. -/
def PartialStandardQuotient : Type _ := P ⧸ K

instance : AddCommGroup (PartialStandardQuotient Q Λ t a b) := Submodule.Quotient.addCommGroup K

instance : Module Tᵐᵒᵖ (PartialStandardQuotient Q Λ t a b) := Submodule.Quotient.module K

/-- The quotient map onto the partial standard. -/
def partialStandardMk : P →ₗ[Tᵐᵒᵖ] PartialStandardQuotient Q Λ t a b := (K).mkQ

theorem partialStandardMk_surjective : Function.Surjective (partialStandardMk Q Λ t a b) :=
  Submodule.mkQ_surjective _

theorem partialStandardMk_eq_zero {x : P} (hx : x ∈ K) : partialStandardMk Q Λ t a b x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 hx

variable {Q Λ t a b} in
/-- Additive maps out of the partial standard. -/
def partialStandardLift {G : Type*} [AddCommGroup G] (f : P →+ G) (hf : ∀ x ∈ K, f x = 0) :
    PartialStandardQuotient Q Λ t a b →+ G :=
  QuotientAddGroup.lift (K).toAddSubgroup f fun x hx => hf x hx

theorem partialStandardLift_mk {G : Type*} [AddCommGroup G] (f : P →+ G)
    (hf : ∀ x ∈ K, f x = 0) (x : P) :
    partialStandardLift f hf (partialStandardMk Q Λ t a b x) = f x :=
  rfl

variable {Q Λ t a b κ} in
/-- Additive maps out of `BraidCutQuotient`. -/
def braidCutLift {G : Type*} [AddCommGroup G] (f : violCorner k Q Λ ν t κ →+ G)
    (hf : ∀ y ∈ braidCutUpper Q Λ t a b κ, f y = 0) : BraidCutQuotient Q Λ t a b κ →+ G :=
  QuotientAddGroup.lift (braidCutUpper Q Λ t a b κ).toAddSubgroup f fun y hy => hf y hy

theorem braidCutLift_mk {G : Type*} [AddCommGroup G] (f : violCorner k Q Λ ν t κ →+ G)
    (hf : ∀ y ∈ braidCutUpper Q Λ t a b κ, f y = 0) (y : violCorner k Q Λ ν t κ) :
    braidCutLift f hf (braidCutMk Q Λ t a b κ y) = f y :=
  rfl

local notation "Y" => BraidCutQuotient Q Λ t a b κ
local notation "Xq" => PartialStandardQuotient Q Λ t a b
local notation "TP" => TensorProductOver Tᵐᵒᵖ (InDegreeZero Braid) (InDegreeZero Xq)

private theorem pt_mul_pt : pt * pt = pt :=
  congrArg Subtype.val (orderedLoadingIdem_idem Q Λ t).eq

variable {Q Λ t} in
private theorem rIdeal_val_left (x : P) : pt * x.1.1 = x.1.1 := congrArg Subtype.val x.2

/-- Multiplication `e(t) T × B(κ₁, κ) → e(t) V e_κ`. -/
private def cutMul : P →+ Braid →+ violCorner k Q Λ ν t κ where
  toFun x :=
    { toFun := fun β => ⟨x.1.1 * (β : braidingBimodule k Q Λ ν (redWord t) κ).1,
        mem_violCorner_iff.2 ⟨by rw [← mul_assoc, rIdeal_val_left],
          by rw [mul_assoc, (mem_cornerBimodule.1
            (β : braidingBimodule k Q Λ ν (redWord t) κ).2).2]⟩⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun β β' => Subtype.ext (mul_add x.1.1 _ _) }
  map_zero' := AddMonoidHom.ext fun β => Subtype.ext (zero_mul _)
  map_add' x x' := AddMonoidHom.ext fun β => Subtype.ext (add_mul x.1.1 x'.1.1 _)

variable {L M : List (Fin ℓ)}

variable {Q Λ t a b κ} in
/-- A diagram `e(t) x` of the crossing bimodule, with `x` through a higher loading of the top
order, factors through a higher loading of the bottom order. -/
private theorem cutMul_mem (ht : redWord t = L ++ b :: a :: M) (hκ : κ = L ++ a :: b :: M)
    (x : P) (hx : x ∈ K) (β : Braid) :
    (cutMul Q Λ t κ x β).1 ∈ J κ := by
  subst hκ
  let β' : braidingBimodule k Q Λ ν (redWord t) (L ++ a :: b :: M) := β
  have hβ := mem_cornerBimodule.1 β'.2
  have hz : x.1.1 * β'.1 ∈ J (redWord t) := TwoSidedIdeal.mul_mem_right _ _ _ hx
  refine (mem_blockUpperIdeal_iff ?_ ?_).2 (by rw [← ht]; exact hz)
  · change E (L ++ b :: a :: M) * (x.1.1 * β'.1) = x.1.1 * β'.1
    rw [← ht, ← mul_assoc,
      corner_mul_left (isIdempotentElem_violMk_redProj k Q Λ ν (redWord t)) x.1]
  · change x.1.1 * β'.1 * E (L ++ a :: b :: M) = x.1.1 * β'.1
    rw [mul_assoc, hβ.2]

/-- Multiplication into the cut, modulo higher loadings of the bottom order. -/
private def cutMulQ : P →+ Braid →+ Y where
  toFun x := (braidCutMk Q Λ t a b κ).toAddMonoidHom.comp (cutMul Q Λ t κ x)
  map_zero' := by ext β; simp
  map_add' x x' := by ext β; simp

variable {Q Λ t a b κ} in
private def cutMulX (ht : redWord t = L ++ b :: a :: M) (hκ : κ = L ++ a :: b :: M) :
    Xq →+ Braid →+ Y :=
  partialStandardLift (cutMulQ Q Λ t a b κ) fun x hx => by
    ext β
    exact (Submodule.Quotient.mk_eq_zero _).2 (cutMul_mem ht hκ x hx β)

variable {Q Λ t a b κ} in
/-- The multiplication map `B(κ₁, κ) ⊗ (e(t) T / K) → e(t) V e_κ / (higher)`. -/
def partialStandardTensorMul (ht : redWord t = L ++ b :: a :: M) (hκ : κ = L ++ a :: b :: M) :
    TP →+ Y :=
  TensorProductOver.lift (cutMulX ht hκ).flip fun c β n => by
    obtain ⟨x, rfl⟩ := partialStandardMk_surjective Q Λ t a b n
    change braidCutMk Q Λ t a b κ (cutMul Q Λ t κ x (c.unop • β)) =
      braidCutMk Q Λ t a b κ (cutMul Q Λ t κ (c • x) β)
    congr 1
    exact Subtype.ext (mul_assoc _ _ _).symm

/-- The cut `e_{κ₁} v e_κ` of an element of `V`, as an element of the braid bimodule. -/
private def braidCut : V →+ Braid where
  toFun v := (⟨E (redWord t) * v * E κ, mem_cornerBimodule.2
    ⟨by rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_violMk_redProj k Q Λ ν _).eq],
      by rw [mul_assoc, (isIdempotentElem_violMk_redProj k Q Λ ν _).eq]⟩⟩ :
    braidingBimodule k Q Λ ν (redWord t) κ)
  map_zero' := Subtype.ext (by
    change E (redWord t) * 0 * E κ = 0
    rw [mul_zero, zero_mul])
  map_add' v v' := Subtype.ext (by
    change E (redWord t) * (v + v') * E κ = E (redWord t) * v * E κ + E (redWord t) * v' * E κ
    rw [mul_add, add_mul])

/-- The generator `e(t)` of the partial standard. -/
private def partialStandardGen : Xq :=
  partialStandardMk Q Λ t a b ⟨orderedLoadingIdem Q Λ t, (orderedLoadingIdem_idem Q Λ t).eq⟩

/-- `v ↦ e_{κ₁} v e_κ ⊗ e(t)`. -/
private def braidTmul : V →+ TP :=
  ((TensorProductOver.tmulAddHom Tᵐᵒᵖ (InDegreeZero Braid) (InDegreeZero Xq)).flip
    (partialStandardGen Q Λ t a b)).comp (braidCut Q Λ t κ)

/-- `e(t) y` as an element of `e(t) T`. -/
private def loadingMul (y : T) : P :=
  ⟨⟨pt * y.1, (Subsemigroup.mem_corner_iff
    (isIdempotentElem_violMk_redProj k Q Λ ν (redWord t))).2
      ⟨by
        have h : E (redWord t) * pt = pt := corner_mul_left _ (orderedLoadingIdem Q Λ t)
        rw [← mul_assoc, h],
        by rw [mul_assoc, corner_mul_right _ y]⟩⟩,
    Subtype.ext (by
      change pt * (pt * y.1) = pt * y.1
      rw [← mul_assoc, pt_mul_pt])⟩

private theorem op_smul_partialStandardGen (y : T) :
    (op y • partialStandardGen Q Λ t a b : Xq) =
      partialStandardMk Q Λ t a b (loadingMul Q Λ t y) :=
  (map_smul (partialStandardMk Q Λ t a b) (op y) _).symm

/-- Diagrams through higher loadings of the top order vanish in the tensor. -/
private theorem braidTmul_eq_zero {v : V} (hv : v ∈ J (redWord t)) :
    braidTmul Q Λ t a b κ v = 0 := by
  rw [blockUpperIdeal, TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure] at hv
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨c, -, _, ⟨s, hs, hlt, rfl⟩, rfl⟩, d, -, rfl⟩ := hx
    have hsE : mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) * E (redWord t) =
        mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) := by
      rw [← map_mul, e_mul_redProj, ite_eq_left hs]
    let y : T := ⟨E (redWord t) * c * mk (ofKLR k Q Λ ν (KLRAlgebra.e s)),
      (Subsemigroup.mem_corner_iff (isIdempotentElem_violMk_redProj k Q Λ ν (redWord t))).2
        ⟨by rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_violMk_redProj k Q Λ ν _).eq],
          by rw [mul_assoc, hsE]⟩⟩
    have hcut : braidCut Q Λ t κ (c * mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) * d) =
        (op (op y) • braidCut Q Λ t κ d : Braid) := by
      apply Subtype.ext
      change E (redWord t) * (c * mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) * d) * E κ =
        E (redWord t) * c * mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) * (E (redWord t) * d * E κ)
      calc E (redWord t) * (c * mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) * d) * E κ
          = E (redWord t) * c * (mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) * E (redWord t)) * d *
              E κ := by rw [hsE]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    have hK : loadingMul Q Λ t y ∈ K := by
      change pt * (E (redWord t) * c * mk (ofKLR k Q Λ ν (KLRAlgebra.e s))) ∈ J (redWord t)
      rw [← mul_assoc, ← mul_assoc]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ⟨s, hs, hlt, rfl⟩)
    change TensorProductOver.tmul Tᵐᵒᵖ
      (braidCut Q Λ t κ (c * mk (ofKLR k Q Λ ν (KLRAlgebra.e s)) * d) : InDegreeZero Braid)
        (partialStandardGen Q Λ t a b) = 0
    rw [hcut, TensorProductOver.op_smul_tmul, op_smul_partialStandardGen,
      partialStandardMk_eq_zero Q Λ t a b hK, TensorProductOver.tmul_zero]
  | zero => exact map_zero _
  | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | neg _ _ hu => rw [map_neg, hu, neg_zero]

variable {Q Λ t a b κ} in
/-- The inverse map `e(t) V e_κ / (higher) → B(κ₁, κ) ⊗ (e(t) T / K)`, `y ↦ y ⊗ e(t)`. -/
private def partialStandardTensorInv (ht : redWord t = L ++ b :: a :: M)
    (hκ : κ = L ++ a :: b :: M) : Y →+ TP :=
  braidCutLift ((braidTmul Q Λ t a b κ).comp (violCorner k Q Λ ν t κ).subtype.toAddMonoidHom)
    fun y hy => by
      subst hκ
      have hy' := mem_violCorner_iff.1 y.2
      apply braidTmul_eq_zero
      have h1 : E (L ++ b :: a :: M) * y.1 = y.1 := by
        rw [← ht, ← hy'.1, ← mul_assoc, ← map_mul, redProj_mul_e, ite_eq_left rfl]
      have := (mem_blockUpperIdeal_iff h1 hy'.2).1 hy
      rw [ht]
      exact this

variable {Q Λ t a b κ} in
/-- **The ordinary braid of a partial standard** (part of the proof of Webster,
arXiv:1309.3796v2, Proposition 6.9). For a loading `t` of red order `L ++ b :: a :: M`, the
tensor of the braid bimodule `B(κ₁, κ₀)` with the partial standard `e(t) T / K` is the cut
`e(t) V e_{κ₀}` modulo the diagrams through loadings of order `κ₀ = L ++ a :: b :: M` with
strictly higher retained root. -/
def partialStandardTensorEquiv (ht : redWord t = L ++ b :: a :: M)
    (hκ : κ = L ++ a :: b :: M) : TP ≃ₗ[Uᵐᵒᵖ] Y := by
  refine { partialStandardTensorMul ht hκ with
    invFun := partialStandardTensorInv ht hκ
    left_inv := ?_
    right_inv := ?_
    map_smul' := ?_ }
  · intro u z
    have h : (partialStandardTensorMul ht hκ).comp (DistribSMul.toAddMonoidHom TP u) =
        (DistribSMul.toAddMonoidHom Y u).comp (partialStandardTensorMul ht hκ) := by
      apply TensorProductOver.addHom_ext
      intro β n
      obtain ⟨x, rfl⟩ := partialStandardMk_surjective Q Λ t a b n
      change braidCutMk Q Λ t a b κ (cutMul Q Λ t κ x (u • β)) =
        u • braidCutMk Q Λ t a b κ (cutMul Q Λ t κ x β)
      rw [← map_smul]
      congr 1
      exact Subtype.ext (mul_assoc _ _ _).symm
    exact DFunLike.congr_fun h z
  · have h : (partialStandardTensorInv ht hκ).comp (partialStandardTensorMul ht hκ) =
        AddMonoidHom.id TP := by
      apply TensorProductOver.addHom_ext
      intro β n
      obtain ⟨x, rfl⟩ := partialStandardMk_surjective Q Λ t a b n
      have hβ := mem_cornerBimodule.1 (β : braidingBimodule k Q Λ ν (redWord t) κ).2
      have hcut : braidCut Q Λ t κ (x.1.1 * (β : braidingBimodule k Q Λ ν (redWord t) κ).1) =
          (op (op x.1) • β : Braid) := by
        apply Subtype.ext
        change E (redWord t) * (x.1.1 * _) * E κ = x.1.1 * _
        rw [← mul_assoc, corner_mul_left _ x.1, mul_assoc, hβ.2]
      have hx : loadingMul Q Λ t x.1 = x := Subtype.ext (Subtype.ext (rIdeal_val_left x))
      change TensorProductOver.tmul Tᵐᵒᵖ
          (braidCut Q Λ t κ (x.1.1 * (β : braidingBimodule k Q Λ ν (redWord t) κ).1) :
            InDegreeZero Braid) (partialStandardGen Q Λ t a b) =
        TensorProductOver.tmul Tᵐᵒᵖ β (partialStandardMk Q Λ t a b x)
      rw [hcut, TensorProductOver.op_smul_tmul, op_smul_partialStandardGen, hx]
    exact DFunLike.congr_fun h
  · intro z
    obtain ⟨y, rfl⟩ := braidCutMk_surjective Q Λ t a b κ z
    have hy := mem_violCorner_iff.1 y.2
    change braidCutMk Q Λ t a b κ (cutMul Q Λ t κ _ (braidCut Q Λ t κ y.1)) =
      braidCutMk Q Λ t a b κ y
    congr 1
    apply Subtype.ext
    change pt * (E (redWord t) * y.1 * E κ) = y.1
    rw [← mul_assoc, ← mul_assoc, ← map_mul, e_mul_redProj, ite_eq_left rfl, hy.1, hy.2]

universe w

variable {Q Λ t a b κ} in
/-- **The braid of a partial standard** (Webster, arXiv:1309.3796v2, Lemma 6.8 with the
tensor computed, as used in the proof of Proposition 6.9). For a loading `t` of red order
`L ++ b :: a :: M`, the derived braid to `κ₀ = L ++ a :: b :: M` of the partial standard at
`t` is, in degree zero, the cut `e(t) V e_{κ₀}` modulo higher loadings of order `κ₀`.

The hypotheses `hfilt` and `hinj` are those of `blockPartialStandard_braidIsoOrdinary`. -/
def blockPartialStandard_braidIso
    [HasDerivedCategory.{w} Tᵐᵒᵖ] [HasDerivedCategory.{w} Uᵐᵒᵖ]
    (ht : redWord t = L ++ b :: a :: M) (hκ : κ = L ++ a :: b :: M)
    (hfilt : ∀ (s : Seq (stendhalWeight ℓ ν)) (hs : redWord s = redWord t),
      ∃ m : List {u : Seq (stendhalWeight ℓ ν) // redWord u = redWord t},
      (∀ u ∈ m, adjacentBlockRoot a b s < adjacentBlockRoot a b u.1) ∧
      ModuleFiltration.HasFiltration
        (fun u => blockPartialStandardAt Q Λ u.1 a b (redWord t) u.2) m
        (blockLoadingKernelObjAt Q Λ a b (redWord t) s hs))
    (hinj : ∀ s : Seq (stendhalWeight ℓ ν), redWord s = redWord t →
      Function.Injective (blockKernelTensorInclusion Q Λ s a b κ)) :
    (braidingFunctor.{w} k Q Λ ν (redWord t) κ).obj
        (DG.DerivedCategory.Q.obj ((degreeZeroModuleFunctor Tᵐᵒᵖ).obj
          (blockLoadingShortComplex Q Λ t a b).X₃)) ≅
      DG.DerivedCategory.Q.obj (DGModuleCat.of Uᵐᵒᵖ (InDegreeZero Y)) :=
  blockPartialStandard_braidIsoOrdinary Q Λ t a b κ hfilt hinj ≪≫
    DG.DerivedCategory.Q.mapIso (DGModuleCat.isoOfDGModuleEquiv (DGModuleEquiv.ofDegreeZero
      (show TP ≃ₗ[Uᵐᵒᵖ] InDegreeZero Y from partialStandardTensorEquiv ht hκ)
      (fun hx hn => TensorProductOver.eq_zero_of_mem_grading_inDegreeZero hn hx)
      TensorProductOver.d_inDegreeZero InDegreeZero.mem_grading_zero (InDegreeZero.d_apply _)))

end Categorification.Stendhal.BraidedStendhalAlgebra
