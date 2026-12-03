/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.BlocksStandardIterUnit
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutSuffixSupport
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonAction
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonCorner

/-!
# The two halves of (T_w) characterized by the layer maps

Used for Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the
`W`-linearity of (T)).

The corner equivalence `cutLoadingIndLayerEquiv` of an ordered loading sends `y` to the class
of the unique `u` in the corner of the induced layer with `cutMackeyLayerMap u = y`
(`cutLoadingIndLayerEquiv_coe_of_map`, `cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv`).
Through this, the plus half `windowCommonPlusEquiv` of (T_w) is characterized by the common span
map `Φ⋆` (`windowCommonSpanMap_windowCommonPlusEquiv`), and the cut half
`cutWindowSpanCornerEquiv` by `Ξ_{q₁}` (`cutMackeyLayerMap_cutWindowSpanCornerEquiv`). The
window `ι_s(g)` acts on the layers of `𝕊(S_+ X)` as `ι_s(g)` in the affine KLR algebra
(`windowLayerAct_eq_cutLayerAct`), and `Ξ_{q₁}` carries the window conjugate of a general `g`
to `Ind(g)` (`indMackeyLeftMap_cutWindowConj_general`).

For a suffix word with a block-compatible inverse cut loading, the plus inverse loading adds
the chosen window factor between the head and tail. The loaded plus word is unchanged when its
input is first projected to the inverse cut loading (`windowCommon_suffixWord_unit_eq_cutProjection`).
The block-compatible loading is an intermediate input to this calculation.

## Main definitions

* `Stendhal.cutLayerIndexCast`.

## Main results

* `Stendhal.cutLoadingIndLayerEquiv_coe_of_map`,
  `Stendhal.cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv`,
* `Stendhal.CupCap.windowLayerAct_eq_cutLayerAct`,
  `Stendhal.CupCap.windowCommonSpanMap_windowCommonPlusEquiv`,
  `Stendhal.CupCap.cutMackeyLayerMap_cutWindowSpanCornerEquiv`,
  `Stendhal.CupCap.indMackeyLeftMap_cutWindowConj_general`,
  `Stendhal.CupCap.windowCommon_suffixWord_unit_eq_cutProjection`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra TypeA

section Generic

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
  {N : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ

variable (Q Λ θ β N) in
/-- The layers of `𝕊(N)` at two equal cuts. -/
def cutLayerIndexCast {n n' : ℕ} (h : n = n') (c : ℕ) :
    SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c) ≃ₗ[k]
      SubLayer (cutMackeyFilt Q Λ θ β N n' c) (cutMackeyFiltLower Q Λ θ β N n' c) := by
  subst h
  exact LinearEquiv.refl k _

theorem cutLayerCornerCast_coe {n n' : ℕ} (h : n = n') (l : Seq (α + δ)) (c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c)) :
    (cutLayerCornerCast (Λ := Λ) (N := N) hQ h l c y : SubLayer _ _) =
      cutLayerIndexCast Q Λ θ β N h c (y : SubLayer _ _) := by
  subst h
  rfl

theorem cutLayerMapCornerCast_coe {n n' : ℕ} (h : n = n')
    (g : N →ₗ[cutFactorAlgebra Q Λ θ β] N) (l : Seq (α + δ)) (c : ℕ)
    (y : (LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c)).map (cutStandardLayerMap g n c)) :
    (cutLayerMapCornerCast (Λ := Λ) (N := N) hQ h g l c y : SubLayer _ _) =
      cutLayerIndexCast Q Λ θ β N h c (y : SubLayer _ _) := by
  subst h
  rfl

theorem cutLayerIndexCast_act {n n' : ℕ} (h : n = n') {z : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (hz' : PreservesMackeyFilt n' (Multiset.card α) z) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerIndexCast Q Λ θ β N h c (cutLayerAct hQ hz c y) =
      cutLayerAct hQ hz' c (cutLayerIndexCast Q Λ θ β N h c y) := by
  subst h
  rfl

theorem cutLayerIndexCast_layerMap {n n' : ℕ} (h : n = n')
    (g : N →ₗ[cutFactorAlgebra Q Λ θ β] N) (c : ℕ)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerIndexCast Q Λ θ β N h c (cutStandardLayerMap g n c y) =
      cutStandardLayerMap g n' c (cutLayerIndexCast Q Λ θ β N h c y) := by
  subst h
  rfl

private theorem indLayerCastEquiv_symm_apply_eq (n c : ℕ)
    (y : IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c) :
    (indLayerCastEquiv Q Λ θ β N n c).symm y = y := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

/-- **`cutLoadingIndLayerEquiv` by the layer map**: it sends `y` to the class of any `u` in the
corner of the induced layer with `cutMackeyLayerMap u = y`. -/
theorem cutLoadingIndLayerEquiv_coe_of_map (l : Seq (α + δ))
    (hl : l ∈ cutOrderedLoadings (a := a) (r := r) θ β) (n c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c))
    (u : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c))
    (hu : u ∈ LinearMap.range (indLayerAct (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c))
    (hmap : cutMackeyLayerMap Q Λ θ β N n c u = y) :
    (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c y :
        IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c) =
      indLayerCastEquiv Q Λ θ β N n c u := by
  have hy : cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c ⟨u, hu⟩ = y :=
    Subtype.ext ((cutLoadingLayerEquiv_apply (Λ := Λ) (N := N) hQ l hl n c ⟨u, hu⟩).trans hmap)
  have h := cutLoadingIndLayerEquiv_apply_cutLoadingLayerEquiv (Λ := Λ) (N := N) n c hQ l hl
    ⟨u, hu⟩
  exact (congrArg (fun t => (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c t :
    IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c)) hy).symm.trans h

/-- **The layer map inverts `cutLoadingIndLayerEquiv`**: a class `v` of the induced layer equal
to the image of `y` maps to `y` under `cutMackeyLayerMap`. -/
theorem cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv (l : Seq (α + δ))
    (hl : l ∈ cutOrderedLoadings (a := a) (r := r) θ β) (n c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c))
    (v : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c))
    (hv : indLayerCastEquiv Q Λ θ β N n c v =
      (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c y :
        IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c)) :
    cutMackeyLayerMap Q Λ θ β N n c v = y := by
  have h0 := cutLoadingIndLayerEquiv_apply_cutLoadingLayerEquiv (Λ := Λ) (N := N) n c hQ l hl
    ((cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c).symm y)
  have h1 := (congrArg (fun t => (cutLoadingIndLayerEquiv (Λ := Λ) (N := N) hQ l hl n c t :
    IndMackeyLayer S α δ (CutInput Q Λ θ β N) n c))
      (LinearEquiv.apply_symm_apply _ y)).symm.trans h0
  have hv' : v = ((cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c).symm y : SubLayer _ _) :=
    (indLayerCastEquiv Q Λ θ β N n c).injective (hv.trans h1)
  rw [hv']
  exact (cutLoadingLayerEquiv_apply (Λ := Λ) (N := N) hQ l hl n c _).symm.trans
    (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ y))

/-- Every element of the corner of `e(l)` in a layer of `𝕊(N)` comes from the corner of `e(l)`
in the induced layer. -/
theorem exists_cutMackeyLayerMap_eq (l : Seq (α + δ))
    (hl : l ∈ cutOrderedLoadings (a := a) (r := r) θ β) (n c : ℕ)
    (y : LinearMap.range (cutLayerAct hQ (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c)) :
    ∃ u ∈ LinearMap.range (indLayerAct (N := N) (preservesMackeyFilt_e (Q := S) (n := n)
        (n'' := Multiset.card α) l) c), cutMackeyLayerMap Q Λ θ β N n c u = y :=
  ⟨_, ((cutLoadingLayerEquiv (Λ := Λ) (N := N) hQ l hl n c).symm y).2,
    (cutLoadingLayerEquiv_apply (Λ := Λ) (N := N) hQ l hl n c _).symm.trans
      (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ y))⟩

end Generic

namespace CupCap

open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Sc" => stendhalQ Q (cutLabels j hj Λ)
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δP" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (2 + (ℓ - j)) (ν₀ + γ))
set_option hygiene false in
local notation "αC" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j)))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "δC" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd j))
  (stendhalWeight (ℓ - j) γ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Yc" => CutInput Q (cutLabels j hj Λ) θ γ (PlusRes j hj Q Λ Λc θ γ ν₀ X)
set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ
set_option hygiene false in
local notation "Nₒ" => CutInput Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
set_option hygiene false in
local notation "Rx" => PlusRes j hj Q Λ Λc θ γ ν₀ X

section CoefficientProjection

/-- In a fixed window, the outer loading projection on the nested plus unit
already includes the head and tail projections of the cut coefficient. -/
theorem windowCommon_innerUnit_projection
    (a : Seq (stendhalWeight j θ)) (w : Seq (stendhalWeight 2 ν₀))
    (d : Seq (stendhalWeight (ℓ - j) γ)) (x : X) :
    let lC := (Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) a).append
      (Seq.map (Sum.map (id : I → I) (Fin.natAdd j)) d)
    let m := Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) w
    let t := Seq.map (Sum.map (id : I → I) (Fin.natAdd 2)) d
    let lP := (Seq.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j)))) a).append
      (Seq.map (Sum.map (id : I → I) (Fin.natAdd j))
        (Seq.cast (cutInputWeights_add (a := 2) (r := ℓ - j)
          (I := I) ν₀ γ) (m.append t)))
    let U := fun n : X => (show Nₒ from cutStandardUnit Q
      (blocksTailLabels (plusBlockLabels Λ Λc j hj)) ν₀ γ
      (BlocksInner Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
        (PlusInput Q Λ Λc j hj θ ν₀ γ X)) (show _ from n))
    concatIdem (Q := Sp) lP • U x =
      concatIdem (Q := Sp) lP • U
        (show X from (concatIdem (Q := Sc) lC • (show Yc from x))) := by
  intro lC m t lP U
  let Λp := plusBlockLabels Λ Λc j hj
  let H := tensorOfKLR Q (Λ ∘ Fin.castLE hj) θ (e a)
  let W := tensorOfKLR Q Λc ν₀ (e w)
  let T := tensorOfKLR Q (plusTailLabels Λ j hj) γ (e d)
  have htail {b r : ℕ} (L : Fin (b + r) → I →₀ ℕ) (μ : Multiset I)
      (z : Seq (stendhalWeight r μ)) :
      cutSuffixProjection (a := b) (r := r) Q L μ
        (e (Seq.map (Sum.map (id : I → I) (Fin.natAdd b)) z)) =
        tensorOfKLR Q (L ∘ Fin.natAdd b) μ (e z) := by
    have he : (e (Seq.map (Sum.map (id : I → I) (Fin.natAdd b)) z) :
        KLRAlgebra k (stendhalQ Q L) _) =
        relabelHom (redSubfamilyRelabel Q L (Fin.natAdd b) (Fin.natAdd_injective r b) μ)
          (e z) := by
      rw [relabelHom_e]
      rfl
    rw [he, redSubfamilyProjection_relabel_apply]
  let xC : X := (show X from (concatIdem (Q := Sc) lC • (show Yc from x)))
  have hC : xC =
      ((H ⊗ₜ ((1 : TensorProductAlgebra k Q Λc ν₀) ⊗ₜ T)) :
        PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) • x := by
    dsimp only [xC, lC]
    rw [concatIdem_append]
    change (plusOuterIncl j hj Q Λ Λc θ γ ν₀
      (cutInputMap Q (cutLabels j hj Λ) θ γ (_ ⊗ₜ _)) • x : X) = _
    rw [cutInputMap, Algebra.TensorProduct.map_tmul, cutPrefixProjection_e_map, htail]
    exact congrArg (fun z : PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ => z • x)
      (plusOuterIncl_tmul j hj Q Λ Λc θ γ ν₀ H T)
  have hcast :
      Seq.cast (cutInputWeights_add (a := 2) (r := ℓ - j) (I := I) ν₀ γ).symm
        (Seq.cast (cutInputWeights_add (a := 2) (r := ℓ - j) (I := I) ν₀ γ)
          (m.append t)) = m.append t := by
    apply Subtype.ext
    funext z
    rw [Seq.cast_apply, Seq.cast_apply]
    exact congrArg (m.append t).1 (Fin.ext rfl)
  have hP (n : X) : concatIdem (Q := Sp) lP • U n =
      U (((H ⊗ₜ (W ⊗ₜ T)) : PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) • n) := by
    dsimp only [lP]
    rw [concatIdem_append]
    change cutInputMap Q Λp θ (ν₀ + γ) (_ ⊗ₜ _) • (show Bp from U n) = _
    rw [cutInputMap, Algebra.TensorProduct.map_tmul, cutPrefixProjection_e_map,
      cutSuffixProjection_e_map, hcast, ← concat_e_tmul_e]
    let Hp : blocksHeadAlgebra Q Λp θ := tensorOfKLR Q (Λp ∘ Fin.castAdd (2 + (ℓ - j))) θ (e a)
    refine (blocksMid_tmul_affine_concat_unit Λp θ ν₀ γ hQ Hp (e m ⊗ₜ e t)
      (show PlusInput Q Λ Λc j hj θ ν₀ γ X from n)).trans ?_
    change U ((plusFactorEquiv Q Λ Λc j hj θ ν₀ γ
      (Hp ⊗ₜ cutInputMap Q (blocksTailLabels Λp) ν₀ γ (e m ⊗ₜ e t))) • n) = _
    apply congrArg U
    dsimp only [Hp]
    rw [cutInputMap, Algebra.TensorProduct.map_tmul,
      show cutPrefixProjection Q (blocksTailLabels Λp) ν₀ (e m) =
        tensorOfKLR Q (blocksTailLabels Λp ∘ Fin.castAdd (ℓ - j)) ν₀ (e w)
        from cutPrefixProjection_e_map _ _ _ w,
      show cutSuffixProjection Q (blocksTailLabels Λp) γ (e t) =
        tensorOfKLR Q (blocksTailLabels Λp ∘ Fin.natAdd 2) γ (e d)
        from htail _ _ d]
    simp only [plusFactorEquiv, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom]
    exact congrArg (fun z : PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ => z • n)
      (congrArg₂ (fun b c => b ⊗ₜ[k] c)
        (relabelTensorProductAlgebra_tensorOfKLR_e Q (plusBlockLabels_head Λ Λc j hj) θ a)
        (congrArg₂ (fun b c => b ⊗ₜ[k] c)
          (relabelTensorProductAlgebra_tensorOfKLR_e Q (plusBlockLabels_cup Λ Λc j hj) ν₀ w)
          (relabelTensorProductAlgebra_tensorOfKLR_e Q (plusBlockLabels_tail Λ Λc j hj) γ d)))
  have hH : H * H = H := by simp only [H, ← map_mul, e_mul_self]
  have hT : T * T = T := by simp only [T, ← map_mul, e_mul_self]
  change concatIdem (Q := Sp) lP • U x = concatIdem (Q := Sp) lP • U xC
  rw [hP x, hP xC, hC, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, hH, hT, mul_one]

/-- A fixed-window loaded plus word gives the same result on the raw coefficient
and on its inverse-cut loading component when both inverse loadings have the
displayed head and tail, with the chosen window inserted on the plus side. -/
private theorem windowCommon_loadedWord_unit_eq_cutProjection
    (lC : Seq (αC + δC)) (lP : Seq (αP + δP)) (w : Seq (stendhalWeight 2 ν₀))
    (a : Seq (stendhalWeight j θ)) (d : Seq (stendhalWeight (ℓ - j) γ))
    (ρC ρP : List ℕ) (x : X)
    (hC : (wordProd (αC + δC).card ρC)⁻¹ • lC =
      (Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) a).append
        (Seq.map (Sum.map (id : I → I) (Fin.natAdd j)) d))
    (hP : (wordProd (αP + δP).card ρP)⁻¹ • lP =
      (Seq.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j)))) a).append
        (Seq.map (Sum.map (id : I → I) (Fin.natAdd j))
          (Seq.cast (cutInputWeights_add (a := 2) (r := ℓ - j) (I := I) ν₀ γ)
            ((Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) w).append
              (Seq.map (Sum.map (id : I → I) (Fin.natAdd 2)) d))))) :
    let Λp := plusBlockLabels Λ Λc j hj
    let n := (show X from (concatIdem (Q := Sc)
      ((wordProd (αC + δC).card ρC)⁻¹ • lC) • (show Yc from x)))
    let U := fun z : X => (show Bp from cutStandardUnit Q
      (blocksTailLabels Λp) ν₀ γ
      (BlocksInner Q Λp θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X)) (show _ from z))
    let z := affineToTensor Q Λp θ (ν₀ + γ)
      (e lP * ψw ρP)
    cutStandardAction Q Λp θ (ν₀ + γ) Bp hQ z
      (cutStandardUnit Q Λp θ (ν₀ + γ) Bp (U x)) =
    cutStandardAction Q Λp θ (ν₀ + γ) Bp hQ z
      (cutStandardUnit Q Λp θ (ν₀ + γ) Bp (U n)) := by
  intro Λp n U z
  refine cutStandardAction_loadedWord_unit_eq_of_projection hQ lP ρP (U x) (U n) ?_
  dsimp only [n]
  rw [hC, hP]
  exact windowCommon_innerUnit_projection X hQ a w d x

end CoefficientProjection

/-! ### The window as an affine element -/

section Window

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

/-- **`ι_s(g)` is the action of `windowAffine s g`** on `S_+(X)`, read as the partial
standardization of the three blocks of `λ⁺`, for every `g`. -/
theorem windowEndAt_eq_cutStandardAction (g : Rw) :
    windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s g =
      cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
        (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
          (windowAffine j hj Q Λ Λc θ γ ν₀ s g)) := by
  have h0 := castLabels_affineToTensor_windowAffine j hj Q Λ Λc θ γ ν₀ s g
  have he := AlgEquiv.symm_apply_apply (castLabelsTensorProductAlgebra Q (plusBlock_card j hj)
    (plusLabels Λ Λc j hj) (θ + (ν₀ + γ))) (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ
      (ν₀ + γ) (windowAffine j hj Q Λ Λc θ γ ν₀ s g))
  exact (congrArg (plusStandardAction Q Λ Λc j hj θ ν₀ γ X hQ) h0.symm).trans
    (congrArg (blocksStandardAction Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ _ hQ) he)

/-- **The window on the layers is the action of `windowAffine s g`.** -/
theorem windowLayerAct_eq_cutLayerAct (g : Rw) (c : ℕ) :
    windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s g c =
      cutLayerAct (Λ := plusBlockLabels Λ Λc j hj) hQ (N := Bp)
        (preservesMackeyFilt_windowAffine j hj Q Λ Λc θ γ ν₀ s g (Multiset.card αP)) c :=
  subLayerAct_congr (windowEndAt_eq_cutStandardAction X hQ s g) _ _ _ _

end Window

/-! ### The plus half of (T_w) -/

section Plus

variable (s : Seq (stendhalWeight ℓ (θ + γ)))
  (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

set_option hygiene false in
local notation "nP" => Multiset.card (windowPrefixWt j hj ν₀ s)
set_option hygiene false in
local notation "cN" => Multiset.card (stendhalWeight 2 ν₀)


set_option hygiene false in
local notation "qC" => (cutLeadingQuad j hj θ γ s h).1
set_option hygiene false in
local notation "qP" => (windowCommonQuad j hj θ γ ν₀ s h).1

/-- The common leading span map takes a pure cut tensor to the corresponding
pure affine Mackey representative on the plus side. -/
theorem windowCommonSpanMap_topOne_tmul (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (b : IndBimod Sc (qC).γ (qC).δ) (n : botCorner Sc qC Yc) :
    let hγ := windowCommonQuad_γ (ν₀ := ν₀) s h
    let hδ := windowCommonQuad_δ (ν₀ := ν₀) s h
    let bP := relabelIndBimod (cutPlusRelabel j hj Q Λ Λc hγ)
      (cutPlusRelabel j hj Q Λ Λc hδ)
      (cutPlusRelabel j hj Q Λ Λc (map_add_eq_of_map_eq j hj hγ hδ))
      (cutPlusRelabel_append j hj Q Λ Λc hγ hδ _) b
    let xP := (plusBotCornerEquivOf X hQ qP rfl qC (windowCommonQuad_mem X hQ s hs h)).symm n
    windowCommonSpanMap X hQ s hs h hsc hsp
        (topOneCornerEquiv qC Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
          (BalancedTensor.tmul b n)) =
      indMackeyLeftMap (Q := Sp) (windowPrefixWt_add_windowSuffixWt s) Nₒ
        qP (windowCommonQuad j hj θ γ ν₀ s h).2
        (((1 : KLRAlgebra k Sp (windowPrefixWt j hj ν₀ s)) ⊗ₜ
          castAlg Sp (qP).h₂ (bP : KLRAlgebra k Sp ((qP).γ + (qP).δ))) •
          BalancedTensor.tmul (mackeyTopOne qP)
            (BalancedTensor.tmul (mackeyBotOne Sp qP) (xP : Nₒ))) := by
  intro hγ hδ bP xP
  rw [windowCommonSpanMap, leadingSpanLayerMapOf_apply, leadingTopOneOf,
    leadingTopOneGen_tmul, topOneCornerEquiv_tmul]

/-- The common leading span map sends the cut identity-shuffle unit to the
plus identity-shuffle tensor on the corresponding bottom coefficient. -/
theorem windowCommonSpanMap_topOneUnit (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (n : botCorner Sc qC Yc) :
    let xP := (plusBotCornerEquivOf X hQ qP rfl qC (windowCommonQuad_mem X hQ s hs h)).symm n
    windowCommonSpanMap X hQ s hs h hsc hsp
        (topOneCornerEquiv qC Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
          (BalancedTensor.tmul oneConcatSubBimod n)) =
      indMackeyLeftMap (Q := Sp) (windowPrefixWt_add_windowSuffixWt s) Nₒ
        qP (windowCommonQuad j hj θ γ ν₀ s h).2
        (BalancedTensor.tmul (mackeyTopOne qP) (BalancedTensor.tmul (mackeyBotOne Sp qP) (xP : Nₒ))) := by
  intro xP
  let hγ := windowCommonQuad_γ (ν₀ := ν₀) s h
  let hδ := windowCommonQuad_δ (ν₀ := ν₀) s h
  have hB : relabelIndBimod (cutPlusRelabel j hj Q Λ Λc hγ)
      (cutPlusRelabel j hj Q Λ Λc hδ)
      (cutPlusRelabel j hj Q Λ Λc (map_add_eq_of_map_eq j hj hγ hδ))
      (cutPlusRelabel_append j hj Q Λ Λc hγ hδ _)
      (oneConcatSubBimod : IndBimod Sc (qC).γ (qC).δ) = oneConcatSubBimod := by
    apply Subtype.ext
    exact relabelHom_oneConcat _ _ _ _
  rw [windowCommonSpanMap_topOne_tmul]
  dsimp only
  rw [hB, ← topOneCornerEquiv_tmul qP Nₒ (stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ)
    oneConcatSubBimod xP, topOneCornerEquiv_unit]


/-- At a full prefix one pure identity-shuffle element represents the ordinary
standardization unit in both layers. Its coefficient is the same element of (X)
on the cut and nested plus sides. -/
theorem windowCommonSpanMap_fullPrefix_unit (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (hfull : midPos j s = αC.card) (x : X) :
    let nC := Multiset.card (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
      (midPos_le_card_cut s))
    let hc := (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm
    let uc := cutStandardUnit Q (cutLabels j hj Λ) θ γ Rx (show Rx from x)
    let up := plusStandardUnit (N := X) hQ x
    ∃ (y : mackeyTopOneSpan (Q := Sc) qC Yc)
      (hp : up ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN)
      (hk : uc ∈ cutMackeyFilt Q (cutLabels j hj Λ) θ γ Rx nC 0),
      cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
        ((indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN).symm
          (windowCommonSpanMap X hQ s hs h hsc hsp y)) = Submodule.Quotient.mk ⟨up, hp⟩ ∧
      cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0
        ((indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0).symm
          (indMackeyLeftMap (Q := Sc) hc Yc qC (cutLeadingQuad j hj θ γ s h).2 y.1)) =
        Submodule.Quotient.mk ⟨uc, hk⟩ := by
  intro nC hc uc up
  have hγC : (qC).γ = 0 := fullPrefix_gamma_eq_zero qC rfl (by
    rw [Seq.card_prefixWt, Nat.add_zero, hfull])
  have hγP : (qP).γ = 0 := by
    rw [← windowCommonQuad_γ (ν₀ := ν₀) s h, hγC, Multiset.map_zero]
  let n : botCorner Sc qC Yc := ⟨show Yc from x, (mem_botCorner qC Yc).2
    (by rw [quadBot_one_eq_one_of_zero qC rfl hγC, one_smul])⟩
  let n' := (plusBotCornerEquivOf X hQ qP rfl qC (windowCommonQuad_mem X hQ s hs h)).symm n
  let y := topOneCornerEquiv qC Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
    (BalancedTensor.tmul oneConcatSubBimod n)
  obtain ⟨hp, hP⟩ := cutMackeyLayerMap_topOneUnit_no_outgoing
    (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ (windowPrefixWt_add_windowSuffixWt s)
    qP hγP (windowCommonQuad j hj θ γ ν₀ s h).2 n'
  obtain ⟨hk, hC⟩ := cutMackeyLayerMap_topOneUnit_no_outgoing
    (Λ := cutLabels j hj Λ) (N := Rx) hQ hc qC hγC (cutLeadingQuad j hj θ γ s h).2 n
  have hu : cutStandardUnit Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (show Bp from (n' : Nₒ)) = up := by
    rw [show (n' : Nₒ) = _ from
      plusBotCornerEquivOf_symm_apply X hQ qP rfl qC (windowCommonQuad_mem X hQ s hs h) n]
    exact blocksIterUnit_eq_blocksStandardUnit (plusBlockLabels Λ Λc j hj) θ ν₀ γ hQ
      (show PlusInput Q Λ Λc j hj θ ν₀ γ X from x)
  refine ⟨y, hu ▸ hp, hk, ?_, ?_⟩
  · rw [show windowCommonSpanMap X hQ s hs h hsc hsp y = _ from
      windowCommonSpanMap_topOneUnit X hQ s hs h hsc hsp n, indLayerCastEquiv_symm_apply_eq]
    refine hP.trans ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext hu)
  · rw [show y.1 = _ from topOneCornerEquiv_unit qC Yc
      (stendhalQ_symm Q (cutLabels j hj Λ) hQ) n, indLayerCastEquiv_symm_apply_eq]
    exact hC


/-- The pieces of the actual window loading, read at the common top weights,
concatenate back to that loading. -/
theorem windowCommonLoading_eq_append (w : Seq (stendhalWeight 2 ν₀)) :
    let l := windowLoading j hj θ γ ν₀ s w
    let hp := midPos_add_le_card (ν₀ := ν₀) (hj := hj) s
    let i := seqCast (windowPrefixWt_eq (hj := hj) s w).symm
      (Seq.prefixSeq l (midPos j s + cN) hp)
    let j' := seqCast (windowSuffixWt_eq (hj := hj) s w).symm
      (Seq.suffixSeq l (midPos j s + cN) hp)
    seqCast (windowPrefixWt_add_windowSuffixWt (ν₀ := ν₀) (hj := hj) s).symm
      (i.append j') = l := by
  intro l hp i j'
  have hcast {L : Type*} {μ μ' ν ν' ω : Multiset L}
      (h₁ : μ = ν) (h₂ : μ' = ν') (h₃ : μ + μ' = ω) (h₄ : ν + ν' = ω)
      (a : Seq ν) (b : Seq ν') :
      seqCast h₃ ((seqCast h₁.symm a).append (seqCast h₂.symm b)) =
        seqCast h₄ (a.append b) := by
    cases h₁
    cases h₂
    rfl
  exact (hcast (windowPrefixWt_eq (hj := hj) s w) (windowSuffixWt_eq (hj := hj) s w) _
    (Seq.prefixWt_add_suffixWt l (midPos j s + cN) hp) _ _).trans
    (Seq.seqCast_append_prefixSeq_suffixSeq l (midPos j s + cN) hp)

/-- For a fixed window, an inverse cut loading with zero window weight
produces the inverse plus loading by retaining the head, moving the outgoing
strands across the window, and inserting the chosen window loading. -/
theorem windowCommon_inverse_suffix_loading (w : Seq (stendhalWeight 2 ν₀))
    (ρ : List ℕ) (hρ : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s)
      (midPos j s + 0) (midPos_le_card_cut s)).card ρ)
    (a : Seq (qC).α) (b : Seq (qC).β) (g : Seq (qC).γ) (d : Seq (qC).δ)
    (hinv : (wordProd (αC + δC).card (shiftWord (midPos j s) ρ))⁻¹ • cutLoading j hj θ γ s =
      (seqCast (qC).h₃ (a.append g)).append (seqCast (qC).h₄ (b.append d))) :
    let f := cutToPlusColour (I := I) j hj
    let hα := leadingQuad_α_eq_map_of_eq s w hs (windowPrefixWt_eq s w)
      (windowSuffixWt_eq s w) qP (windowCommonQuad_β s h) qC (cutLeadingQuad_β s h)
    let hβ := (windowWeight_eq_map j hj ν₀).symm.trans (windowCommonQuad_β s h).symm
    let hγ := windowCommonQuad_γ (ν₀ := ν₀) s h
    let hδ := windowCommonQuad_δ (ν₀ := ν₀) s h
    let ap := seqCast hα (Seq.map f a)
    let bp := seqCast hβ (Seq.map (Sum.map (id : I → I) (Fin.natAdd j))
      (Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) w))
    let gp := seqCast hγ (Seq.map f g)
    let dp := seqCast hδ (Seq.map f d)
    (wordProd (αP + δP).card
      (shiftWord nP ρ ++ blockPassWord (qP).α.card (qP).γ.card (qP).β.card))⁻¹ •
      windowLoading j hj θ γ ν₀ s w =
      (seqCast (qP).h₃ (ap.append gp)).append (seqCast (qP).h₄ (bp.append dp)) := by
  intro f hα hβ hγ hδ ap bp gp dp
  let lC := cutLoading j hj θ γ s
  let lP := windowLoading j hj θ γ ν₀ s w
  let p := midPos j s
  let iC := Seq.prefixSeq lC (p + 0) (midPos_le_card_cut s)
  let jC := Seq.suffixSeq lC (p + 0) (midPos_le_card_cut s)
  let iP := seqCast (windowPrefixWt_eq (hj := hj) s w).symm
    (Seq.prefixSeq lP (p + cN) (midPos_add_le_card (hj := hj) s))
  let jP := seqCast (windowSuffixWt_eq (hj := hj) s w).symm
    (Seq.suffixSeq lP (p + cN) (midPos_add_le_card (hj := hj) s))
  let hC := (Seq.prefixWt_add_suffixWt lC (p + 0) (midPos_le_card_cut s)).symm
  have hloadC : seqCast hC.symm (iC.append jC) = lC :=
    Seq.seqCast_append_prefixSeq_suffixSeq lC (p + 0) (midPos_le_card_cut s)
  have hp : (Seq.prefixWt lC (p + 0) (midPos_le_card_cut s)).card = p := by
    rw [Seq.card_prefixWt, Nat.add_zero]
  obtain ⟨hiC, hjC⟩ := suffixShuffle_top_pieces_of_inverse_loading hC qC
    (cutLeadingQuad_β s h) a b g d ρ hρ iC jC (by rw [hloadC, hp]; exact hinv)
  let hαC := leadingQuad'_α_eq s qC (cutLeadingQuad_β s h)
  have hnil {μ ξ : Multiset (I ⊕ Fin (j + (ℓ - j)))} (hξ : ξ = 0)
      (hμ : μ + ξ = μ) (v : Seq μ) (z : Seq ξ) : seqCast hμ (v.append z) = v := by
    subst ξ
    rw [seqCast_eq_cast]
    exact Seq.append_nil v z
  have ha : seqCast hαC iC = a := by
    rw [hiC, seqCast_seqCast_eq (qC).h₁ hαC ((qC).h₁.trans hαC)]
    exact hnil (cutLeadingQuad_β s h) ((qC).h₁.trans hαC) a b
  have hiP : iP = seqCast (qP).h₁ (ap.append bp) := by
    have he := seqCast_append_map_prefixSeq_cutLoading s w hαC hα hβ
      ((qP).h₁.trans (windowPrefixWt_eq s w))
    change seqCast _ ((seqCast hα (Seq.map f (seqCast hαC iC))).append bp) = _ at he
    rw [ha] at he
    change seqCast _ (ap.append bp) = _ at he
    unfold iP
    rw [← he, seqCast_seqCast_eq ((qP).h₁.trans (windowPrefixWt_eq s w))
      (windowPrefixWt_eq s w).symm (qP).h₁]
  let hγδ := map_add_eq_of_map_eq j hj hγ hδ
  have hcards : ((qC).γ + (qC).δ).card = ((qP).γ + (qP).δ).card :=
    (Multiset.card_map f _).symm.trans (congrArg Multiset.card hγδ)
  have hrs : (Seq.suffixWt lC (p + 0) (midPos_le_card_cut s)).card =
      (windowSuffixWt j hj s).card :=
    ((congrArg Multiset.card (qC).h₂).symm.trans hcards).trans (congrArg Multiset.card (qP).h₂)
  have hjP : jP = wordProd (windowSuffixWt j hj s).card ρ • seqCast (qP).h₂ (gp.append dp) := by
    have he := seqCast_map_suffixSeq_cutLoading s w (qC).h₂.symm hγδ
      ((qP).h₂.trans (windowSuffixWt_eq s w))
    change seqCast _ (seqCast hγδ (Seq.map f (seqCast (qC).h₂.symm jC))) = _ at he
    rw [hjC, seqCast_wordProd_smul, seqCast_seqCast_eq (qC).h₂ (qC).h₂.symm rfl,
      show seqCast rfl (g.append d) = g.append d from rfl,
      seqCast_map_wordProd_smul, Seq.seqCast_map_append hγ hδ hγδ] at he
    change seqCast _ (wordProd _ ρ • (gp.append dp)) = _ at he
    unfold jP
    rw [← he, seqCast_seqCast_eq ((qP).h₂.trans (windowSuffixWt_eq s w))
      (windowSuffixWt_eq s w).symm (qP).h₂, seqCast_wordProd_smul]
  exact wordProd_suffix_blockPass_inv_smul (windowPrefixWt_add_windowSuffixWt s)
    qP ap bp gp dp ρ (hrs ▸ hρ) iP jP lP (windowCommonLoading_eq_append s w) hiP hjP

/-- Compare double relabellings of the same sequence in a common weight. -/
private theorem seqCast_map_map_of_comp {A B C D : Type*} {μ : Multiset A} {ω : Multiset D}
    {f : B → D} {g : A → B} {f' : C → D} {g' : A → C} (h : f ∘ g = f' ∘ g')
    (h₁ : (μ.map g).map f = ω) (h₂ : (μ.map g').map f' = ω) (z : Seq μ) :
    seqCast h₁ (Seq.map f (Seq.map g z)) = seqCast h₂ (Seq.map f' (Seq.map g' z)) := by
  apply Subtype.ext
  funext x
  rw [seqCast_apply, seqCast_apply]
  exact congrFun h _

/-- Insert the selected window into the inverse cut loading. The two full
head and tail pieces follow the same colours as the cut loading. -/
theorem windowCommon_inverse_suffix_loading_blocks
    (w : Seq (stendhalWeight 2 ν₀)) (ρ : List ℕ)
    (hρ : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s)
      (midPos j s + 0) (midPos_le_card_cut s)).card ρ)
    (a : Seq (qC).α) (b : Seq (qC).β) (g : Seq (qC).γ) (d : Seq (qC).δ)
    (a₀ : Seq (stendhalWeight j θ)) (d₀ : Seq (stendhalWeight (ℓ - j) γ))
    (hinv : (wordProd (αC + δC).card (shiftWord (midPos j s) ρ))⁻¹ • cutLoading j hj θ γ s =
      (seqCast (qC).h₃ (a.append g)).append (seqCast (qC).h₄ (b.append d)))
    (ha₀ : seqCast (qC).h₃ (a.append g) =
      Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) a₀)
    (hd₀ : seqCast (qC).h₄ (b.append d) =
      Seq.map (Sum.map (id : I → I) (Fin.natAdd j)) d₀) :
    (wordProd (αP + δP).card
      (shiftWord nP ρ ++ blockPassWord (qP).α.card (qP).γ.card (qP).β.card))⁻¹ •
      windowLoading j hj θ γ ν₀ s w =
      (Seq.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j)))) a₀).append
        (Seq.map (Sum.map (id : I → I) (Fin.natAdd j))
          (Seq.cast (cutInputWeights_add (a := 2) (r := ℓ - j) (I := I) ν₀ γ)
            ((Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) w).append
              (Seq.map (Sum.map (id : I → I) (Fin.natAdd 2)) d₀)))) := by
  let f := cutToPlusColour (I := I) j hj
  let hα := leadingQuad_α_eq_map_of_eq s w hs (windowPrefixWt_eq s w)
    (windowSuffixWt_eq s w) qP (windowCommonQuad_β s h) qC (cutLeadingQuad_β s h)
  let hβ := (windowWeight_eq_map j hj ν₀).symm.trans (windowCommonQuad_β s h).symm
  let hγ := windowCommonQuad_γ (ν₀ := ν₀) s h
  let hδ := windowCommonQuad_δ (ν₀ := ν₀) s h
  let ap := seqCast hα (Seq.map f a)
  let wp := Seq.map (Sum.map (id : I → I) (Fin.castAdd (ℓ - j))) w
  let tp := Seq.map (Sum.map (id : I → I) (Fin.natAdd 2)) d₀
  let F := Sum.map (id : I → I) (Fin.natAdd j : Fin (2 + (ℓ - j)) → _)
  let bp := seqCast hβ (Seq.map F wp)
  let gp := seqCast hγ (Seq.map f g)
  let dp := seqCast hδ (Seq.map f d)
  have he := windowCommon_inverse_suffix_loading s hs h w ρ hρ a b g d hinv
  change _ = (seqCast (qP).h₃ (ap.append gp)).append (seqCast (qP).h₄ (bp.append dp)) at he
  rw [he]
  congr 1
  · let hA : Multiset.map f αC = αP := by
      rw [Multiset.map_map, cutToPlusColour_comp_castAdd j hj]
    let hsum := map_add_eq_of_map_eq j hj hα hγ
    have hm : seqCast hsum (Seq.map f (a.append g)) = ap.append gp :=
      Seq.seqCast_map_append hα hγ hsum a g
    let hhead := (congrArg (Multiset.map f) (qC).h₃).trans hA
    rw [← hm, seqCast_seqCast_eq hsum (qP).h₃ hhead,
      ← seqCast_map_seqCast_eq f (qC).h₃ hA hhead]
    rw [ha₀]
    apply Subtype.ext
    funext x
    rw [seqCast_apply]
    exact congrFun (cutToPlusColour_comp_castAdd (I := I) j hj) _
  · have hnil {μ ξ χ : Multiset (I ⊕ Fin (j + (ℓ - j)))} (hμ : μ = 0)
        (hχ : μ + ξ = χ) (v : Seq μ) (z : Seq ξ) :
        seqCast hχ (v.append z) =
          seqCast ((zero_add ξ).symm.trans ((congrArg (· + ξ) hμ).symm.trans hχ)) z := by
      subst μ
      rw [← seqCast_seqCast_eq (zero_add ξ) _ hχ, seqCast_eq_cast (zero_add ξ), Seq.nil_append]
    let hβC := cutLeadingQuad_β s h
    let hDC : (qC).δ = δC :=
      (zero_add (qC).δ).symm.trans ((congrArg (· + (qC).δ) hβC).symm.trans (qC).h₄)
    have hD : seqCast hDC d = Seq.map (Sum.map (id : I → I) (Fin.natAdd j)) d₀ :=
      (hnil hβC (qC).h₄ b d).symm.trans hd₀
    let hDP : ((stendhalWeight (ℓ - j) γ).map
      (Sum.map (id : I → I) (Fin.natAdd 2))).map F = (qP).δ := by
      rw [← hδ, hDC, Multiset.map_map, Multiset.map_map]
      exact congrArg (fun z => (stendhalWeight (ℓ - j) γ).map z)
        (cutToPlusColour_comp_natAdd (I := I) j hj).symm
    have hdp : dp = seqCast hDP (Seq.map F tp) := by
      change seqCast hδ (Seq.map f d) = _
      rw [← seqCast_map_seqCast_eq f hDC
        ((congrArg (Multiset.map f) hDC).symm.trans hδ) hδ, hD]
      exact seqCast_map_map_of_comp (cutToPlusColour_comp_natAdd (I := I) j hj) _ hDP d₀
    let hi := cutInputWeights_add (a := 2) (r := ℓ - j) (I := I) ν₀ γ
    let hsum := (Multiset.map_add F _ _).trans (congrArg₂ (· + ·) hβ hDP)
    have hm : seqCast hsum (Seq.map F (wp.append tp)) = bp.append (seqCast hDP (Seq.map F tp)) :=
      Seq.seqCast_map_append hβ hDP hsum wp tp
    let htail := congrArg (Multiset.map F) hi
    rw [hdp, ← hm, seqCast_seqCast_eq hsum (qP).h₄ htail,
      ← seqCast_map_seqCast_eq F hi rfl htail, seqCast_eq_cast hi]
    rfl

/-- For the suffix and the rectangular passage of the leading Mackey datum,
taking the inverse cut loading component before applying the plus word leaves
the plus representative unchanged. This is an intermediate calculation for
Webster v3, §7.3, Lemma 7.19. It assumes a block-compatible inverse cut loading. -/
theorem windowCommon_suffixWord_unit_eq_cutProjection
    (w : Seq (stendhalWeight 2 ν₀)) (ρ : List ℕ)
    (hρ : ValidWord (Seq.suffixWt (cutLoading j hj θ γ s)
      (midPos j s + 0) (midPos_le_card_cut s)).card ρ)
    (a : Seq (qC).α) (b : Seq (qC).β) (g : Seq (qC).γ) (d : Seq (qC).δ)
    (hinv : (wordProd (αC + δC).card (shiftWord (midPos j s) ρ))⁻¹ • cutLoading j hj θ γ s =
      (seqCast (qC).h₃ (a.append g)).append (seqCast (qC).h₄ (b.append d)))
    (x : X) :
    let Λp := plusBlockLabels Λ Λc j hj
    let ρP := shiftWord nP ρ ++ blockPassWord (qP).α.card (qP).γ.card (qP).β.card
    let n := (show X from (concatIdem (Q := Sc)
      ((wordProd (αC + δC).card (shiftWord (midPos j s) ρ))⁻¹ • cutLoading j hj θ γ s) • (show Yc from x)))
    let z := affineToTensor Q Λp θ (ν₀ + γ) (e (windowLoading j hj θ γ ν₀ s w) * ψw ρP)
    cutStandardAction Q Λp θ (ν₀ + γ) Bp hQ z (plusStandardUnit (N := X) hQ x) =
      cutStandardAction Q Λp θ (ν₀ + γ) Bp hQ z (plusStandardUnit (N := X) hQ n) := by
  intro Λp ρP n z
  obtain ⟨a₀, ha₀⟩ := (Seq.map_bijective
    (Sum.map_injective.2 ⟨Function.injective_id, Fin.castAdd_injective j (ℓ - j)⟩)
    (stendhalWeight j θ)).surjective (seqCast (qC).h₃ (a.append g))
  obtain ⟨d₀, hd₀⟩ := (Seq.map_bijective
    (Sum.map_injective.2 ⟨Function.injective_id, Fin.natAdd_injective (ℓ - j) j⟩)
    (stendhalWeight (ℓ - j) γ)).surjective (seqCast (qC).h₄ (b.append d))
  have hC := hinv.trans (congrArg₂ Seq.append ha₀.symm hd₀.symm)
  have hP := windowCommon_inverse_suffix_loading_blocks s hs h w ρ hρ a b g d a₀ d₀ hinv
    ha₀.symm hd₀.symm
  have he := windowCommon_loadedWord_unit_eq_cutProjection X hQ
    (cutLoading j hj θ γ s) (windowLoading j hj θ γ ν₀ s w) w a₀ d₀
    (shiftWord (midPos j s) ρ) ρP x hC hP
  change cutStandardAction Q Λp θ (ν₀ + γ) Bp hQ z
      (blocksStandardUnit Q Λp θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ x) =
    cutStandardAction Q Λp θ (ν₀ + γ) Bp hQ z
      (blocksStandardUnit Q Λp θ ν₀ γ (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ n)
  rw [← blocksIterUnit_eq_blocksStandardUnit Λp θ ν₀ γ hQ
    (show PlusInput Q Λ Λc j hj θ ν₀ γ X from x),
    ← blocksIterUnit_eq_blocksStandardUnit Λp θ ν₀ γ hQ
      (show PlusInput Q Λ Λc j hj θ ν₀ γ X from n)]
  exact he

/-- On the window component of a cut suffix tensor, the common span map has
the actual loaded top tensor on the plus side. The bottom coefficient is
transported by the bottom-corner equivalence. -/
theorem windowCommonSpanMap_cutWindowSpanEnd_suffix (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (w : Seq (stendhalWeight 2 ν₀))
    (i : Seq (windowPrefixWt j hj ν₀ s)) (j' : Seq (windowSuffixWt j hj s))
    (hl : seqCast (windowPrefixWt_add_windowSuffixWt (ν₀ := ν₀) (hj := hj) s).symm
        (i.append j') = windowLoading j hj θ γ ν₀ s w)
    (ρ : List ℕ) (n : botCorner Sc qC Yc) :
    let y := topOneCornerEquiv qC Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
      (BalancedTensor.tmul (topSecondProj (q := qC) (ψw ρ)) n)
    let xP := (plusBotCornerEquivOf X hQ qP rfl qC (windowCommonQuad_mem X hQ s hs h)).symm n
    windowCommonSpanMap X hQ s hs h hsc hsp
        (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h) rfl y) =
      indMackeyLeftMap (Q := Sp) (windowPrefixWt_add_windowSuffixWt s) Nₒ qP
        (windowCommonQuad j hj θ γ ν₀ s h).2 (mackeySuffixTensor qP i j' ρ xP.1) := by
  intro y xP
  let hγ := windowCommonQuad_γ (ν₀ := ν₀) s h
  let hδ := windowCommonQuad_δ (ν₀ := ν₀) s h
  let rγ := cutPlusRelabel j hj Q Λ Λc hγ
  let rδ := cutPlusRelabel j hj Q Λ Λc hδ
  let rγδ := cutPlusRelabel j hj Q Λ Λc (map_add_eq_of_map_eq j hj hγ hδ)
  let hr := cutPlusRelabel_append j hj Q Λ Λc hγ hδ _
  have hw (σ : List ℕ) : relabelHom rγδ (ψw σ) = ψw σ := by
    induction σ with
    | nil => rw [ψw_nil, map_one]
    | cons b σ ih => rw [ψw_cons, map_mul, relabelHom_ψ, ih, ψw_cons]
  have hb : relabelIndBimod rγ rδ rγδ hr (topSecondProj (q := qC) (ψw ρ)) =
      topSecondProj (q := qP) (ψw ρ) := by
    apply Subtype.ext
    rw [coe_relabelIndBimod, coe_topSecondProj, coe_topSecondProj, castAlg_ψw, castAlg_ψw,
      map_mul, hw, relabelHom_oneConcat rγ rδ rγδ hr]
  have hY : windowCommonSpanMap X hQ s hs h hsc hsp y =
      indMackeyLeftMap (Q := Sp) (windowPrefixWt_add_windowSuffixWt s) Nₒ qP
        (windowCommonQuad j hj θ γ ν₀ s h).2
        (topOneCornerEquiv qP Nₒ (stendhalQ_symm Q (plusBlockLabels Λ Λc j hj) hQ)
          (BalancedTensor.tmul (topSecondProj (q := qP) (ψw ρ)) xP) : MackeyLeftInd Sp Nₒ qP) := by
    dsimp only [y]
    rw [windowCommonSpanMap_topOne_tmul]
    dsimp only
    rw [hb, topOneCornerEquiv_tmul]
  let y' := cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h) rfl y
  have hact := windowCommonSpanMap_window_smul X hQ s hs h hsc hsp (e w) y y' (by
    rw [windowBlockElement_e]
    exact cutWindowSpanEnd_coe X hQ s w (cutLeadingQuad j hj θ γ s h) rfl y)
  have he := indMackeyLayerAct_congr Nₒ cN
    ((windowAffine_e (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc)
      (θ := θ) (γ := γ) (ν₀ := ν₀) s w).trans (congrArg e hl.symm))
    (windowAffine_mem_mackeyFilt_common s (e w)) (fun _ _ hy => e_mul_mem_mackeyFilt _ hy)
  change windowCommonSpanMap X hQ s hs h hsc hsp y' = _
  rw [hact, he, hY, indMackeyLayerAct_e_append, ← indMackeyLeftMap_smul,
    ← mackeySuffixTensor_eq_loaded_topOne]


/-- In one fixed window component, the projected plus layer of the cut suffix
tensor is the loaded suffix and rectangular passage on the same coefficient
in the nested plus standardization. -/
theorem windowCommonSpanMap_cutWindowSpanEnd_suffix_unit (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (w : Seq (stendhalWeight 2 ν₀))
    (i : Seq (windowPrefixWt j hj ν₀ s)) (j' : Seq (windowSuffixWt j hj s))
    (hl : seqCast (windowPrefixWt_add_windowSuffixWt (ν₀ := ν₀) (hj := hj) s).symm
        (i.append j') = windowLoading j hj θ γ ν₀ s w)
    (ρ : List ℕ) (hρ : ValidWord (windowSuffixWt j hj s).card ρ) (n : botCorner Sc qC Yc) :
    let p := midPos j s
    let d := (qC).γ.card
    let y := topOneCornerEquiv qC Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
      (BalancedTensor.tmul (topSecondProj (q := qC) (ψw ρ)) n)
    let z := cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w (cutLeadingQuad j hj θ γ s h) rfl y
    let u := cutStandardAction Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp hQ
      (affineToTensor Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ)
        (e (windowLoading j hj θ γ ν₀ s w) * ψw (shiftWord (p + cN) ρ) *
          ψw (blockPassWord p d cN)))
      (plusStandardUnit (N := X) hQ (show X from n.1))
    ∃ hu : u ∈ cutMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN,
      cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN
        ((indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN).symm
          (windowCommonSpanMap X hQ s hs h hsc hsp z)) = Submodule.Quotient.mk ⟨u, hu⟩ := by
  intro p d y z u
  let xP := (plusBotCornerEquivOf X hQ qP rfl qC (windowCommonQuad_mem X hQ s hs h)).symm n
  have hc := (windowCommonQuad j hj θ γ ν₀ s h).2
  have hp := card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s
  have hα : (qP).α.card = p := by
    have hα' := congrArg Multiset.card (qP).h₁
    rw [Multiset.card_add, hc, ← hp] at hα'
    omega
  have hγ : (qP).γ.card = d := by
    rw [← windowCommonQuad_γ (ν₀ := ν₀) s h, Multiset.card_map]
  have hunit : cutStandardUnit Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
      (show Bp from xP.1) = plusStandardUnit (N := X) hQ (show X from n.1) := by
    rw [show xP.1 = _ from
      plusBotCornerEquivOf_symm_apply X hQ qP rfl qC (windowCommonQuad_mem X hQ s hs h) n]
    exact blocksIterUnit_eq_blocksStandardUnit (plusBlockLabels Λ Λc j hj) θ ν₀ γ hQ
      (show PlusInput Q Λ Λc j hj θ ν₀ γ X from n.1)
  have hword : (e (seqCast (windowPrefixWt_add_windowSuffixWt (ν₀ := ν₀) (hj := hj) s).symm
      (i.append j')) : KLRAlgebra k Sp (αP + δP)) * ψw (shiftWord nP ρ) *
      ψw (blockPassWord (qP).α.card (qP).γ.card (qP).β.card) =
      e (windowLoading j hj θ γ ν₀ s w) * ψw (shiftWord (p + cN) ρ) *
        ψw (blockPassWord p d cN) := by
    rw [hl, ← hp, hα, hγ, hc]
  have hrep := cutMackeyLayerMap_suffixShuffle_blockPass_unit
    (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ (windowPrefixWt_add_windowSuffixWt s)
    qP hc i j' ρ hρ xP
  rw [hword, hunit] at hrep
  obtain ⟨hu, hread⟩ := hrep
  refine ⟨hu, ?_⟩
  rw [show windowCommonSpanMap X hQ s hs h hsc hsp z = _ from
    windowCommonSpanMap_cutWindowSpanEnd_suffix X hQ s hs h hsc hsp w i j' hl ρ n,
    indLayerCastEquiv_symm_apply_eq]
  exact hread

/-- **The plus half of (T_w) by the layer map** (Webster v3, Lemma 7.19, trace half, step L5):
`Φ⋆(windowCommonPlusEquiv x)` is the class of any `u` in the corner of `e(l⁺_w)` in the induced
layer at the cut `|windowPrefixWt s|` with `cutMackeyLayerMap u = x`. -/
theorem windowCommonSpanMap_windowCommonPlusEquiv (hsc : KLRSymm Sc) (hsp : KLRSymm Sp)
    (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s) (hwr : IsRedOrdered w)
    (x : LinearMap.range (windowLayerAct j hj Q Λ Λc θ γ ν₀ X hQ s (e w) cN))
    (u : SubLayer (indMackeyFilt Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN)
      (indMackeyFiltLower Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN))
    (hu : u ∈ LinearMap.range (indLayerAct (N := Bp) (preservesMackeyFilt_e (Q := Sp) (n := nP)
        (n'' := Multiset.card αP) (windowLoading j hj θ γ ν₀ s w)) cN))
    (hmap : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN u =
      cutLayerIndexCast Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp
        (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) cN (x : SubLayer _ _)) :
    windowCommonSpanMap (ν₀ := ν₀) X hQ s hs h hsc hsp
        (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x : mackeyTopOneSpan (Q := Sc)
          (cutLeadingQuad j hj θ γ s h).1 Yc) =
      indLayerCastEquiv Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN u := by
  have e1 := windowCommonCornerSpanEquiv_apply X hQ s hs h hsc hsp w
    (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x)
  have e2 : (windowCommonCornerSpanEquiv X hQ s hs h hsc hsp w
      (windowCommonPlusEquiv X hQ s hs h hsc hsp w hsr hwr x) :
        IndMackeyLayer Sp αP δP Nₒ nP cN) =
      (cutLoadingIndLayerEquiv (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
        (windowLoading j hj θ γ ν₀ s w) (windowLoading_mem_cutOrderedLoadings hsr hwr) nP cN
        (cutLayerCornerCast (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
          (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
          (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
            (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
              (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x)) : IndMackeyLayer Sp αP δP Nₒ nP cN) :=
    congrArg Subtype.val (LinearEquiv.apply_symm_apply
      (windowCommonCornerSpanEquiv X hQ s hs h hsc hsp w) _)
  have hmap' : cutMackeyLayerMap Q (plusBlockLabels Λ Λc j hj) θ (ν₀ + γ) Bp nP cN u =
      (cutLayerCornerCast (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
          (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
          (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
            (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
              (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x) : SubLayer _ _) :=
    have hc := cutLayerCornerCast_coe (Λ := plusBlockLabels Λ Λc j hj) (N := Bp) hQ
      (card_windowPrefixWt (ν₀ := ν₀) (hj := hj) s) (windowLoading j hj θ γ ν₀ s w) cN
      (LinearEquiv.ofEq _ _ (congrArg LinearMap.range
        (windowLayerAct_e (j := j) (hj := hj) (Λ := Λ) (Λc := Λc)
          (θ := θ) (γ := γ) (ν₀ := ν₀) X hQ s w cN)) x)
    hmap.trans hc.symm
  exact e1.symm.trans (e2.trans
    (cutLoadingIndLayerEquiv_coe_of_map hQ _ _ nP cN _ u hu hmap'))

end Plus

/-! ### The cut half of (T_w) -/

section Cut

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "nC" => Multiset.card (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s))
set_option hygiene false in
local notation "hC" => Seq.card_prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
  (midPos_le_card_cut s)
set_option hygiene false in
local notation "Ξc" => indMackeyLeftMap (Q := Sc)
  (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm Yc

/-- **`Ξ_{q₁}` intertwines the window conjugate of `g̃` with `Ind(g)` on the layer**, for every
`g` in the affine KLR algebra of `(μ, μ*)` and `g̃` its middle-block reading. -/
theorem indMackeyLeftMap_cutWindowConj_general
    (q₁ : {q : MackeyQuad (Seq.prefixWt (cutLoading j hj θ γ s) (midPos j s + 0)
          (midPos_le_card_cut s))
          (Seq.suffixWt (cutLoading j hj θ γ s) (midPos j s + 0) (midPos_le_card_cut s))
          αC (Multiset.map (Sum.map (id : I → I) (Fin.natAdd j)) (stendhalWeight (ℓ - j) γ)) //
            Multiset.card q.β = 0}) (g : Rw) (y : mackeyTopOneSpan (Q := Sc) q₁.1 Yc) :
    Ξc q₁.1 q₁.2
      ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).conj
        ((BalancedTensor.mapRight (plusWindowEnd X s q₁.1
          (windowBlockElement j hj Q Λ Λc ν₀ g))).restrictScalars k) y :
        MackeyLeftInd Sc Yc q₁.1) =
      indMackeyLayerMap (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
          (plusMidEnd X (tensorOfKLR Q Λc ν₀ g))) nC 0
        (Ξc q₁.1 q₁.2 (y : MackeyLeftInd Sc Yc q₁.1)) := by
  have hc := linearEquiv_conj_coe_apply
    (topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
    ((BalancedTensor.mapRight (plusWindowEnd X s q₁.1
      (windowBlockElement j hj Q Λ Λc ν₀ g))).restrictScalars k) y
  have e1 := plusWindowEnd_windowBlockElement (Λ := Λ) (Λc := Λc) X s q₁.1 g
  have e2 := topOneCornerEquiv_mapRight_botCornerEnd q₁.1 Yc
    (stendhalQ_symm Q (cutLabels j hj Λ) hQ)
    (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
      (plusMidEnd X (tensorOfKLR Q Λc ν₀ g)))
    ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)
  have hm : ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
      (((BalancedTensor.mapRight (plusWindowEnd X s q₁.1
        (windowBlockElement j hj Q Λ Λc ν₀ g))).restrictScalars k)
        ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
        MackeyLeftInd Sc Yc q₁.1) =
      ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
        (BalancedTensor.mapRight (botCornerEnd q₁.1 Yc
          (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
            (plusMidEnd X (tensorOfKLR Q Λc ν₀ g))))
        ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
        MackeyLeftInd Sc Yc q₁.1) :=
    congrArg (fun f => ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ))
        (BalancedTensor.mapRight f
        ((topOneCornerEquiv q₁.1 Yc (stendhalQ_symm Q (cutLabels j hj Λ) hQ)).symm y)) :
        MackeyLeftInd Sc Yc q₁.1)) e1
  have h1 := hc.trans (hm.trans (e2.trans (congrArg
    (fun v : mackeyTopOneSpan (Q := Sc) q₁.1 Yc =>
      BalancedTensor.mapRight (BalancedTensor.mapRight (cutInputHom (a := j) (r := ℓ - j) Q
        (cutLabels j hj Λ) θ γ (plusMidEnd X (tensorOfKLR Q Λc ν₀ g))))
        (v : MackeyLeftInd Sc Yc q₁.1))
    (LinearEquiv.apply_symm_apply _ y))))
  exact (congrArg (Ξc q₁.1 q₁.2) h1).trans
    (indMackeyLeftMap_mapRight (Q := Sc) (N := Yc) (N' := Yc)
      (Seq.prefixWt_add_suffixWt (cutLoading j hj θ γ s) _ (midPos_le_card_cut s)).symm
      (cutInputHom (a := j) (r := ℓ - j) Q (cutLabels j hj Λ) θ γ
        (plusMidEnd X (tensorOfKLR Q Λc ν₀ g)))
      q₁.1 q₁.2 (y : MackeyLeftInd Sc Yc q₁.1))

variable (hs : ∀ a : Fin (Multiset.card (stendhalWeight ℓ (θ + γ))), a.val < midPos j s →
      ∀ u : Fin ℓ, s.lbl a = .inr u → u.val < j)
  (h : PrefixInFirstBlock j hj θ s)

/-- **The cut half of (T_w) by the layer map** (Webster v3, Lemma 7.19, trace half, step L5):
a class `v` of the induced layer `0` of `S_cut(Res X)` with `v = Ξ_{q₁} y` maps under
`cutMackeyLayerMap` to `cutWindowSpanCornerEquiv y`. -/
theorem cutMackeyLayerMap_cutWindowSpanCornerEquiv (hsc : KLRSymm Sc)
    (w : Seq (stendhalWeight 2 ν₀)) (hsr : IsRedOrdered s)
    (y : LinearMap.range (cutWindowSpanEnd (Λ := Λ) (Λc := Λc) X hQ s w
        (cutLeadingQuad j hj θ γ s h) rfl))
    (v : SubLayer (indMackeyFilt Q (cutLabels j hj Λ) θ γ Rx nC 0)
      (indMackeyFiltLower Q (cutLabels j hj Λ) θ γ Rx nC 0))
    (hv : indLayerCastEquiv Q (cutLabels j hj Λ) θ γ Rx nC 0 v =
      Ξc (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2
        ((y : mackeyTopOneSpan (Q := Sc) (cutLeadingQuad j hj θ γ s h).1 Yc) :
          MackeyLeftInd Sc Yc (cutLeadingQuad j hj θ γ s h).1)) :
    cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0
        (cutMackeyLayerMap Q (cutLabels j hj Λ) θ γ Rx nC 0 v) =
      (cutWindowSpanCornerEquiv X hQ s hs h hsc w hsr y : SubLayer _ _) := by
  have ht := LinearEquiv.apply_symm_apply (cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr))
    (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y))
  have hval : (cutLoadingIndLayerEquiv (Λ := cutLabels j hj Λ) (N := Rx) hQ
      (cutLoading j hj θ γ s) (cutLoading_mem_cutOrderedLoadings hsr) nC 0
      ⟨(((cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr)).symm
      (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y))) : SubLayer _ _),
        map_range_le_range_of_comm _ _
          (cutStandardLayerMap_act (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj)
            (θ := θ) (γ := γ) X w) 0 hQ _) ((cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr)).symm
      (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y))).2⟩ :
      IndMackeyLayer Sc αC _ Yc nC 0) =
      Ξc (cutLeadingQuad j hj θ γ s h).1 (cutLeadingQuad j hj θ γ s h).2
        ((y : mackeyTopOneSpan (Q := Sc) (cutLeadingQuad j hj θ γ s h).1 Yc) :
          MackeyLeftInd Sc Yc (cutLeadingQuad j hj θ γ s h).1) :=
    congrArg Subtype.val ht
  have hz := cutMackeyLayerMap_eq_of_cutLoadingIndLayerEquiv (Λ := cutLabels j hj Λ) (N := Rx)
    hQ (cutLoading j hj θ γ s) (cutLoading_mem_cutOrderedLoadings hsr) nC 0 _ v
    (hv.trans hval.symm)
  have hcast := cutLayerMapCornerCast_coe (Λ := cutLabels j hj Λ) (N := Rx) hQ hC
    (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w)
    (cutLoading j hj θ γ s) 0 ((cutLoadingIndLayerMapEquiv (Λ := cutLabels j hj Λ)
      (cutWindowResEnd Λ Λc (Q := Q) (j := j) (hj := hj) (θ := θ) (γ := γ) X w) nC 0 hQ
      (cutWindowResEnd_idem X w) (cutLoading j hj θ γ s)
      (cutLoading_mem_cutOrderedLoadings hsr)).symm
      (LinearEquiv.ofEq _ _ (cutWindowLayer_eq_map_range X hQ s w hsc hs
      (cutLeadingQuad j hj θ γ s h) rfl)
      (cutWindowLayerEquiv (Λ := Λ) (Λc := Λc) X hQ s w hsc (cutLeadingQuad j hj θ γ s h) rfl
        y)))
  exact (congrArg (cutLayerIndexCast Q (cutLabels j hj Λ) θ γ Rx hC 0) hz).trans hcast.symm

end Cut

end CupCap

end Categorification.Stendhal
