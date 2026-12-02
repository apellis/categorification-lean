/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedTensorRingEquiv
import Categorification.WeightedKLR.RedStrands.BraidedStandardDerived
import Categorification.WeightedKLR.RedStrands.BraidedStandardTor
import Categorification.WeightedKLR.RedStrands.BlockPartialStandardTensor
import Categorification.WeightedKLR.RedStrands.StandardPartialKernel

/-!
# Braiding functors on standardly filtered modules

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v2, §6.1,
proof of Lemma 6.11, step `f_n → s_n`: if the braid bimodule `B(κ', κ)` has a filtration by
right standards, then the braiding functor `- ⊗ᴸ B(κ, κ')` sends every module with a filtration
by right standards to a complex with homology only in degree `0`.

Through the corner flip, `- ⊗ᴸ B(κ, κ')` becomes a derived tensor over the corner itself,
whose coefficient is `B(κ', κ)` with its right action and whose module is the reflection of
the given one. Both carry filtrations by standards and reflected standards, and each pair of
layers has Tor concentrated in degree `0` (`isZero_derivedTensorHomology_loadingStandard`).

## Main results

* `isZero_braidingFunctor_homology_of_standardFiltration`: step `s_n`.
* `isZero_doubleBraidingFunctor_loadingProjective_homology`: the domain of the
  double-braid presentation in the trace half of Lemma 7.19 is concentrated in degree zero
  when the single-braid column and bimodule have standard filtrations.
* `braidCutUpper_hasRetainedRootFiltration`: the higher-cut submodule inherits the
  strictly higher tail of a column filtration separated by retained roots.
* `returnBraidCutMk_ker_hasRetainedRootFiltration`: its return-braid image inherits the
  tensor filtration using the quotient filtration from the same ordered column.
* `isZero_derivedTensorHomology_braidingBimodule`: the `Tor` part of step `p_{n+1}`.
-/

noncomputable section

namespace Categorification.Stendhal.BraidedStendhalAlgebra

open CategoryTheory CategoryTheory.Limits KLR Equiv MulOpposite CornerEndomorphism
  ModuleFiltration DG DG.DerivedCategory

open scoped DG.DegreeZero

universe w
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {I k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {ν : Multiset I}
  {ρ : Perm (Fin (Multiset.card (stendhalWeight ℓ ν))) → List ℕ}
  (hρ : TypeA.IsReducedChoice ρ) (hQ : KLRSymm Q)

set_option quotPrecheck false in
local notation "C" κ:arg => ViolOrderCorner (k := k) (Q := Q) (Λ := Λ) (ν := ν) κ
set_option quotPrecheck false in
local notation "B" κ':arg κ:arg => ↥(braidingBimodule k Q Λ ν κ' κ)
local notation "μ" => stendhalWeight ℓ ν

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance 1200] Ring.toIntAlgebra

/-- The coefficient `B(κ, κ')` of `- ⊗ᴸ B(κ, κ')`, transported along the corner flip at `κ`, is
`B(κ', κ)` with its right action. -/
def braidingCoefficientFlipEquiv (κ κ' : List (Fin ℓ)) :
    ringEquivCoefficient (cornerFlipEquiv (Q := Q) (Λ := Λ) ν κ)
        (OpBimodule (C κ) (B κ κ')) ≃ₗ[(C κ)ᵐᵒᵖ] ModuleCat.of (C κ)ᵐᵒᵖ (B κ' κ) :=
  { braidingBimoduleFlip κ κ' with
    map_smul' := fun a x =>
      (braidingBimoduleFlip_smul_left κ κ' (cornerFlip a.unop) x).trans
        (by rw [cornerFlip_cornerFlip]; rfl) }

variable (σ : Perm (Fin ℓ))

local notation "κ" => List.map σ (List.finRange ℓ)

omit [DecidableEq I] in
/-- A non-violated loading of red order `σ ∘ (1, …, ℓ)` is the relabelling of a red-ordered
loading. -/
theorem exists_redPerm_of_redWord {s : Seq μ} (hs : redWord s = κ) :
    ∃ t : Seq μ, IsRedOrdered t ∧ Seq.redPerm σ t = s := by
  refine ⟨Seq.redPerm σ⁻¹ s, ?_, ?_⟩
  · rw [← redWord_eq_finRange_iff, redWord_redPerm, hs, List.map_map]
    simp
  · rw [Seq.redPerm_redPerm, mul_inv_cancel, Seq.redPerm_one]

include hρ hQ in
/-- A positive braid with the standardly filtered reflected coefficient of Lemma 6.12
has no higher Tor on an individual loading standard. -/
theorem isZero_braidingFunctor_homology_loadingStandard
    [HasDerivedCategory.{w, 0} (C κ)] [HasDerivedCategory.{w, 0} ℤ]
    [HasDerivedCategory.{w, 0} (C κ)ᵐᵒᵖ] {κ' : List (Fin ℓ)}
    [HasDerivedCategory.{w, 0} (C κ')ᵐᵒᵖ]
    (D : ModuleFiltration.OrderedStandardCovers
      (fun s : {s : Seq μ // IsRedOrdered s} => ModuleCat.of (TensorProductAlgebra k Q (Λ ∘ σ) ν)
        (leftStandard Q (Λ ∘ σ) s.1 s.2))
      (fun s => seqIdem Q (Λ ∘ σ) s.1 s.2) (fun s t => StendhalLT s.1 t.1))
    {m : List {s : Seq μ // redWord s = κ ∧ ¬ IsViolated s}}
    (hf : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) m
      (ModuleCat.of (C κ)ᵐᵒᵖ (B κ' κ)))
    {s : Seq μ} (hs : redWord s = κ) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor (A := (C κ')ᵐᵒᵖ) ℤ n).obj
      ((braidingFunctor.{w} k Q Λ ν κ κ').obj
        (DG.DerivedCategory.Q.obj ((degreeZeroModuleFunctor (C κ)ᵐᵒᵖ).obj
          (ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s κ)))))) := by
  let φ := cornerFlipEquiv (Q := Q) (Λ := Λ) ν κ
  let X := ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s κ)
  have hX : HasFiltration (fun _ : Unit => X) [()] X :=
    HasFiltration.single (LinearEquiv.refl _ _)
  refine isZero_derivedTensorHomology_of_ringEquiv φ (OpBimodule (C κ) (B κ κ')) X n ?_
  refine isZero_derivedTensorHomology_of_filtrations
    (hf.of_equiv (braidingCoefficientFlipEquiv κ κ').symm)
    (hX.restrictScalars φ.symm.toRingHom) n fun c _ _ _ => ?_
  obtain ⟨t₀, ht₀, htc⟩ := exists_redPerm_of_redWord σ c.2.1
  obtain ⟨s₀, hs₀, hss⟩ := exists_redPerm_of_redWord σ hs
  have hh := isZero_derivedTensorHomology_loadingStandard hρ hQ σ D hs₀ ht₀ n hn
  rw [htc, hss] at hh
  exact hh

include hρ hQ in
/-- **Braiding standardly filtered modules** (Webster, arXiv:1309.3796v2, proof of Lemma 6.11,
step `f_n → s_n`): if `B(κ', κ)` has a filtration by the right standards of the corner at
`κ = σ ∘ (1, …, ℓ)`, then `- ⊗ᴸ B(κ, κ')` sends every module with a filtration by these
standards to a complex with homology only in degree `0`. -/
theorem isZero_braidingFunctor_homology_of_standardFiltration
    [HasDerivedCategory.{w, 0} (C κ)] [HasDerivedCategory.{w, 0} ℤ]
    [HasDerivedCategory.{w, 0} (C κ)ᵐᵒᵖ] {κ' : List (Fin ℓ)}
    [HasDerivedCategory.{w, 0} (C κ')ᵐᵒᵖ]
    (D : ModuleFiltration.OrderedStandardCovers
      (fun s : {s : Seq μ // IsRedOrdered s} => ModuleCat.of (TensorProductAlgebra k Q (Λ ∘ σ) ν)
        (leftStandard Q (Λ ∘ σ) s.1 s.2))
      (fun s => seqIdem Q (Λ ∘ σ) s.1 s.2) (fun s t => StendhalLT s.1 t.1))
    {m : List {s : Seq μ // redWord s = κ ∧ ¬ IsViolated s}}
    (hf : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) m
      (ModuleCat.of (C κ)ᵐᵒᵖ (B κ' κ)))
    {m' : List {s : Seq μ // redWord s = κ ∧ ¬ IsViolated s}} {X : ModuleCat.{0} (C κ)ᵐᵒᵖ}
    (hX : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) m'
      X)
    (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor (A := (C κ')ᵐᵒᵖ) ℤ n).obj
      ((braidingFunctor.{w} k Q Λ ν κ κ').obj
        (DG.DerivedCategory.Q.obj ((degreeZeroModuleFunctor (C κ)ᵐᵒᵖ).obj X)))) := by
  let : (braidingFunctor.{w} k Q Λ ν κ κ').Additive := by
    unfold braidingFunctor derivedRightTensor
    infer_instance
  exact hX.isZero_derivedHomology (braidingFunctor.{w} k Q Λ ν κ κ') n fun d _ =>
    isZero_braidingFunctor_homology_loadingStandard hρ hQ σ D hf d.2.1 n hn

include hρ hQ in
/-- Webster v3, §7.3, proof of Lemma 7.19, trace half. Two positive braids through the
intermediate order `κ`, starting from an ambient loading projective, give an object with
homology in degree zero. For an adjacent transposition these are the two braids in the
domain of Webster's proposed presentation. The single-braid column and return bimodule
standard filtrations are inputs supplied by the argument of Lemma 6.12. -/
theorem isZero_doubleBraidingFunctor_loadingProjective_homology
    [HasDerivedCategory.{w, 0} (C κ)] [HasDerivedCategory.{w, 0} ℤ]
    [HasDerivedCategory.{w, 0} (C κ)ᵐᵒᵖ] [HasDerivedCategory.{w, 0} (C (List.finRange ℓ))ᵐᵒᵖ]
    (D : ModuleFiltration.OrderedStandardCovers
      (fun s : {s : Seq μ // IsRedOrdered s} => ModuleCat.of (TensorProductAlgebra k Q (Λ ∘ σ) ν)
        (leftStandard Q (Λ ∘ σ) s.1 s.2))
      (fun s => seqIdem Q (Λ ∘ σ) s.1 s.2) (fun s t => StendhalLT s.1 t.1))
    {s : Seq μ} (hs : redWord s = List.finRange ℓ)
    {m m' : List {t : Seq μ // redWord t = κ ∧ ¬ IsViolated t}}
    (hf : HasFiltration
      (fun t => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) t.val κ)) m
      (ModuleCat.of (C κ)ᵐᵒᵖ (B (List.finRange ℓ) κ)))
    (hX : HasFiltration
      (fun t => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) t.val κ)) m'
      (ModuleCat.of (C κ)ᵐᵒᵖ (violCorner k Q Λ ν s κ)))
    (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor (A := (C (List.finRange ℓ))ᵐᵒᵖ) ℤ n).obj
      ((braidingFunctor.{w} k Q Λ ν (List.finRange ℓ) κ ⋙
        braidingFunctor.{w} k Q Λ ν κ (List.finRange ℓ)).obj
        (DG.DerivedCategory.Q.obj (DGModuleCat.of (C (List.finRange ℓ))ᵐᵒᵖ
          (InDegreeZero ↥(rIdeal (violLoadingIdem (k := k) (Q := Q) (Λ := Λ) hs))))))) := by
  let F := braidingFunctor.{w} k Q Λ ν κ (List.finRange ℓ)
  let e := braidingFunctorObjLoadingProjectiveIso (k := k) (Q := Q) (Λ := Λ) (κ := κ) hs
  have hz := isZero_braidingFunctor_homology_of_standardFiltration hρ hQ σ D hf hX n hn
  exact hz.of_iso ((homologyFunctor (A := (C (List.finRange ℓ))ᵐᵒᵖ) ℤ n).mapIso (F.mapIso e))

include hρ hQ in
private theorem braidCutHigher_kills_loadingStandard (t : Seq μ) (a b : Fin ℓ)
    {left right : List (Fin ℓ)} (hκ : κ = left ++ a :: b :: right)
    {c : Seq μ} (hc : redWord c = κ)
    (hclow : ¬ adjacentBlockRoot a b t < adjacentBlockRoot a b c) :
    ∀ e ∈ braidCutHigherIdempotents Q Λ t a b κ,
      ∀ x : ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) c κ, e • x = 0 := by
  rintro _ ⟨u, hu, hgt, rfl⟩ x
  obtain ⟨c₀, hc₀, ec⟩ := exists_redPerm_of_redWord σ hc
  obtain ⟨u₀, hu₀, eu⟩ := exists_redPerm_of_redWord σ hu
  subst c
  subst u
  have hcount (s : Seq μ) (r : Fin ℓ) (i : I) :
      blackCount (Seq.redPerm σ s) (σ r) i = blackCount s r i := by
    have hl (d : Fin (Multiset.card μ)) : (Seq.redPerm σ s).lbl d = .inl i ↔ s.lbl d = .inl i := by
      cases hd : s.lbl d <;> simp [hd]
    have hr (d : Fin (Multiset.card μ)) : (Seq.redPerm σ s).lbl d = .inr (σ r) ↔ s.lbl d = .inr r := by
      cases hd : s.lbl d <;> simp [hd, σ.injective.eq_iff]
    simp only [blackCount, hl, hr]
  have hle : ¬ StendhalLE u₀ c₀ := by
    intro hc₀u₀
    have htgt : StendhalLE (Seq.redPerm σ u₀) (Seq.redPerm σ c₀) := by
      intro r i
      obtain ⟨r, rfl⟩ := σ.surjective r
      simpa only [hcount] using hc₀u₀ r i
    exact hclow (hgt.trans_le (adjacentBlockRoot_mono (hu.trans hκ) (hc.trans hκ) htgt))
  exact violLoadingIdem_smul_violLoadingStandard_eq_zero_of_not_le hρ hQ σ hc₀ hu₀ hle x

include hρ hQ in
/-- Webster v3, Lemma 7.19, trace half, using the retained-root order of Lemma 6.9.
If the labels of a loading-standard filtration of the first braid column are separated at
the retained root of `t`, the higher-cut submodule inherits the strictly higher tail.
The route input is the existence of a column filtration with this ordering of its labels. -/
theorem braidCutUpper_hasRetainedRootFiltration (t : Seq μ) (a b : Fin ℓ)
    {left right : List (Fin ℓ)} (hκ : κ = left ++ a :: b :: right)
    {m n : List {u : Seq μ // redWord u = κ}}
    (h : HasFiltration
      (fun u => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ))
      (m ++ n) (ModuleCat.of (C κ)ᵐᵒᵖ (violCorner k Q Λ ν t κ)))
    (hm : ∀ u ∈ m, ¬ adjacentBlockRoot a b t < adjacentBlockRoot a b u.1)
    (hn : ∀ u ∈ n, adjacentBlockRoot a b t < adjacentBlockRoot a b u.1) :
    HasFiltration
      (fun u => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ)) n
      (ModuleCat.of (C κ)ᵐᵒᵖ (braidCutUpper Q Λ t a b κ)) :=
  braidCutUpper_hasStandardFiltration Q Λ t a b κ h
    (fun u hu => braidCutHigher_kills_loadingStandard hρ hQ σ t a b hκ u.2 (hm u hu)) hn

include hρ hQ in
/-- The positive return braid preserves the upper standard layers in the image kernel of
Webster v3, Lemma 7.19. Vanishing on the retained-boundary quotient is the extra input
for the inclusion of the tensor of the higher-cut submodule. -/
theorem returnBraidCutMk_ker_hasStandardFiltration
    [HasDerivedCategory.{w, 0} (C κ)] [HasDerivedCategory.{w, 0} ℤ]
    [HasDerivedCategory.{w, 0} (C κ)ᵐᵒᵖ]
    {t : Seq μ} [HasDerivedCategory.{w, 0} (C (redWord t))ᵐᵒᵖ] (a b : Fin ℓ)
    (D : ModuleFiltration.OrderedStandardCovers
      (fun s : {s : Seq μ // IsRedOrdered s} => ModuleCat.of (TensorProductAlgebra k Q (Λ ∘ σ) ν)
        (leftStandard Q (Λ ∘ σ) s.1 s.2))
      (fun s => seqIdem Q (Λ ∘ σ) s.1 s.2) (fun s t => StendhalLT s.1 t.1))
    {m : List {s : Seq μ // redWord s = κ ∧ ¬ IsViolated s}}
    (hf : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) m
      (ModuleCat.of (C κ)ᵐᵒᵖ (B (redWord t) κ)))
    {n : List {s : Seq μ // redWord s = κ}}
    (h : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) n
      (ModuleCat.of (C κ)ᵐᵒᵖ (braidCutUpper Q Λ t a b κ)))
    (hQuot : IsZero ((homologyFunctor ℤ (-1)).obj ((braidingFunctor.{w} k Q Λ ν κ (redWord t)).obj
      (DG.DerivedCategory.Q.obj ((degreeZeroModuleFunctor (C κ)ᵐᵒᵖ).obj
        (ModuleCat.of (C κ)ᵐᵒᵖ (BraidCutQuotient Q Λ t a b κ))))))) :
    HasFiltration (fun s => ModuleCat.of (C (redWord t))ᵐᵒᵖ
      (TensorProductOver (C κ)ᵐᵒᵖ (OpBimodule (C κ) (B κ (redWord t)))
        (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ))) n
      (ModuleCat.of (C (redWord t))ᵐᵒᵖ (LinearMap.ker (returnBraidCutMk Q Λ t a b κ))) :=
  returnBraidCutMk_ker_hasFiltration Q Λ t a b κ h
    (fun s _ => isZero_braidingFunctor_homology_loadingStandard hρ hQ σ D hf s.2 (-1) (by decide))
    hQuot

include hρ hQ in
/-- For the retained-root ordering in Webster v3, proof of Lemma 7.19, both the higher-cut
layers and the quotient are acyclic for the return braid in degree `-1`. The kernel of the
ordinary return-braid quotient map therefore has the filtration by the return braids of
the strictly higher loading standards. -/
theorem returnBraidCutMk_ker_hasRetainedRootFiltration
    [HasDerivedCategory.{w, 0} (C κ)] [HasDerivedCategory.{w, 0} ℤ]
    [HasDerivedCategory.{w, 0} (C κ)ᵐᵒᵖ]
    {t : Seq μ} [HasDerivedCategory.{w, 0} (C (redWord t))ᵐᵒᵖ] (a b : Fin ℓ)
    {left right : List (Fin ℓ)} (hκ : κ = left ++ a :: b :: right)
    (D : ModuleFiltration.OrderedStandardCovers
      (fun s : {s : Seq μ // IsRedOrdered s} => ModuleCat.of (TensorProductAlgebra k Q (Λ ∘ σ) ν)
        (leftStandard Q (Λ ∘ σ) s.1 s.2))
      (fun s => seqIdem Q (Λ ∘ σ) s.1 s.2) (fun s t => StendhalLT s.1 t.1))
    {r : List {s : Seq μ // redWord s = κ ∧ ¬ IsViolated s}}
    (hf : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) r
      (ModuleCat.of (C κ)ᵐᵒᵖ (B (redWord t) κ)))
    {m n : List {u : Seq μ // redWord u = κ}}
    (h : HasFiltration
      (fun u => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) u.1 κ))
      (m ++ n) (ModuleCat.of (C κ)ᵐᵒᵖ (violCorner k Q Λ ν t κ)))
    (hm : ∀ u ∈ m, ¬ adjacentBlockRoot a b t < adjacentBlockRoot a b u.1)
    (hn : ∀ u ∈ n, adjacentBlockRoot a b t < adjacentBlockRoot a b u.1) :
    HasFiltration (fun s => ModuleCat.of (C (redWord t))ᵐᵒᵖ
      (TensorProductOver (C κ)ᵐᵒᵖ (OpBimodule (C κ) (B κ (redWord t)))
        (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ))) n
      (ModuleCat.of (C (redWord t))ᵐᵒᵖ (LinearMap.ker (returnBraidCutMk Q Λ t a b κ))) := by
  have hUpper := braidCutUpper_hasRetainedRootFiltration hρ hQ σ t a b hκ h hm hn
  have hQuot := braidCutQuotient_hasStandardFiltration Q Λ t a b κ h
    (fun u hu => braidCutHigher_kills_loadingStandard hρ hQ σ t a b hκ u.2 (hm u hu)) hn
  let F := braidingFunctor.{w} k Q Λ ν κ (redWord t)
  let : F.Additive := by
    unfold F braidingFunctor derivedRightTensor
    infer_instance
  exact returnBraidCutMk_ker_hasStandardFiltration hρ hQ σ a b D hf hUpper
    (hQuot.isZero_derivedHomology F (-1) fun u _ =>
      isZero_braidingFunctor_homology_loadingStandard hρ hQ σ D hf u.2 (-1) (by decide))

include hρ hQ in
/-- **Composites of braid bimodules have no higher `Tor`** (Webster, arXiv:1309.3796v2, proof of
Lemma 6.11, step `s_n + f_n → p_{n+1}`): if `B(κ₂, κ₁)` and `B(κ₀, κ₁)` have filtrations by the
right standards of the corner at `κ₁ = σ ∘ (1, …, ℓ)`, then `B(κ₂, κ₁) ⊗ᴸ B(κ₁, κ₀)` has homology
only in degree `0`. Its degree-zero homology is the balanced tensor product, which is
`B(κ₂, κ₀)` when the lengths add (Lemma 6.5, `violMk_mult_injective`, `violMk_mult_surjective`). -/
theorem isZero_derivedTensorHomology_braidingBimodule
    [HasDerivedCategory.{w, 0} (C κ)] [HasDerivedCategory.{w, 0} ℤ]
    (D : ModuleFiltration.OrderedStandardCovers
      (fun s : {s : Seq μ // IsRedOrdered s} => ModuleCat.of (TensorProductAlgebra k Q (Λ ∘ σ) ν)
        (leftStandard Q (Λ ∘ σ) s.1 s.2))
      (fun s => seqIdem Q (Λ ∘ σ) s.1 s.2) (fun s t => StendhalLT s.1 t.1))
    {κ₂ κ₀ : List (Fin ℓ)} {m m' : List {s : Seq μ // redWord s = κ ∧ ¬ IsViolated s}}
    (h₂ : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) m
      (ModuleCat.of (C κ)ᵐᵒᵖ (B κ₂ κ)))
    (h₀ : HasFiltration
      (fun s => ModuleCat.of (C κ)ᵐᵒᵖ (ViolLoadingStandard (k := k) (Q := Q) (Λ := Λ) s.val κ)) m'
      (ModuleCat.of (C κ)ᵐᵒᵖ (B κ₀ κ)))
    (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor (A := ℤ) ℤ n).obj
      ((derivedTensor.{w} ℤ (C κ) (ModuleCat.of (C κ)ᵐᵒᵖ (B κ₂ κ))).obj
        (DG.DerivedCategory.Q.obj ((degreeZeroModuleFunctor (C κ)).obj
          (ModuleCat.of (C κ) (B κ κ₀)))))) := by
  refine isZero_derivedTensorHomology_of_filtrations h₂
    (hasReflectedStandardFiltration_braidingBimodule κ κ₀ h₀) n fun c _ d _ => ?_
  obtain ⟨t, ht, htc⟩ := exists_redPerm_of_redWord σ c.2.1
  obtain ⟨s, hs, hsd⟩ := exists_redPerm_of_redWord σ d.2.1
  have := isZero_derivedTensorHomology_loadingStandard hρ hQ σ D hs ht n hn
  rw [htc, hsd] at this
  exact this

end Categorification.Stendhal.BraidedStendhalAlgebra
