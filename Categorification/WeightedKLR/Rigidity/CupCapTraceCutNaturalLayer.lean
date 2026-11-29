/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowCommonSpec

/-!
# Module maps between different modules on the layers of a partial standardization

Used for Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, trace half, step L5 (the
naturality of (T) in the module).

`CutLoadingLayerMap` lets an endomorphism `g : N → N` act on the layers of `Ind N` and `𝕊(N)`.
Here the same is done for a module map `g : N → N'` between two modules over the factor algebras
of a cut (`cutShuffleLayerHom`, `cutStandardLayerHom`), with the naturality of the layer map
`Ind → 𝕊`, of `indLayerCastEquiv`, of the actions of the elements preserving the filtration and
of `cutLayerIndexCast`. On the Mackey side, a map `g : N → N'` of `R(ν'') ⊗ R(ν''')`-modules
restricts to the bottom corners (`KLR.KLRAlgebra.botCornerMap`), `topOneCornerEquiv` is natural
for it (`topOneCornerEquiv_mapRight_botCornerMap`), and so `(1 ⊗ (1 ⊗ g))` restricts to the
identity-shuffle spans (`topOneSpanMap`, `coe_topOneSpanMap`). No new hypothesis.

## Main definitions

* `Categorification.subLayerMap`, `KLR.KLRAlgebra.botCornerMap`, `KLR.KLRAlgebra.topOneSpanMap`,
  `Stendhal.cutShuffleLayerHom`, `Stendhal.cutStandardLayerHom`.

## Main results

* `KLR.KLRAlgebra.topOneCornerEquiv_mapRight_botCornerMap`, `KLR.KLRAlgebra.coe_topOneSpanMap`,
* `Stendhal.cutMackeyLayerMap_cutShuffleLayerHom`,
  `Stendhal.indLayerCastEquiv_cutShuffleLayerHom`, `Stendhal.cutShuffleLayerHom_act`,
  `Stendhal.cutStandardLayerHom_act`, `Stendhal.cutLayerIndexCast_layerHom`.
-/

noncomputable section

namespace Categorification

section SubLayer

variable {k V V' : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup V']
  [Module k V'] (z : V →ₗ[k] V') {G F : Submodule k V} {G' F' : Submodule k V'}

/-- The map between the layers `G / F` and `G' / F'` of a linear map sending `G` into `G'` and
`F` into `F'`. -/
def subLayerMap (hG : ∀ v ∈ G, z v ∈ G') (hF : ∀ v ∈ F, z v ∈ F') :
    SubLayer G F →ₗ[k] SubLayer G' F' :=
  Submodule.mapQ _ _ ((z.comp G.subtype).codRestrict G' fun v => hG v v.2) fun _ hv => hF _ hv

theorem subLayerMap_mk (hG : ∀ v ∈ G, z v ∈ G') (hF : ∀ v ∈ F, z v ∈ F') (v : G) :
    subLayerMap z hG hF (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨z v, hG v v.2⟩ :=
  rfl

end SubLayer

namespace KLR.KLRAlgebra

open TypeA
open scoped TensorProduct

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν ν' ν'' ν''' : Multiset I}
  (q : MackeyQuad ν ν' ν'' ν''')
  {N N' : Type*} [AddCommGroup N] [Module k N] [Module (TensorKLR Q ν'' ν''') N]
  [IsScalarTower k (TensorKLR Q ν'' ν''') N]
  [AddCommGroup N'] [Module k N'] [Module (TensorKLR Q ν'' ν''') N']
  [IsScalarTower k (TensorKLR Q ν'' ν''') N'] (hsym : KLRSymm Q)

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower

/-- **A module map on the bottom corners**: an `R(ν'') ⊗ R(ν''')`-linear map `N → N'`
restricts to an `R(γ) ⊗ R(δ)`-linear map `E N → E N'`. -/
def botCornerMap (g : N →ₗ[TensorKLR Q ν'' ν'''] N') :
    botCorner Q q N →ₗ[TensorKLR Q q.γ q.δ] botCorner Q q N' where
  toFun n := ⟨g n, by
    rw [mem_botCorner, ← g.map_smul]
    exact congrArg g n.2⟩
  map_add' n n' := Subtype.ext (g.map_add _ _)
  map_smul' c n := Subtype.ext (g.map_smul (quadBot q ((1 : TensorKLR Q q.α q.β) ⊗ₜ c)) _)

theorem coe_botCornerMap (g : N →ₗ[TensorKLR Q ν'' ν'''] N') (n : botCorner Q q N) :
    (botCornerMap q g n : N') = g n := rfl

/-- **`T'` is natural for module maps** `N → N'`: `T' ∘ Ind (E g) = (1 ⊗ (1 ⊗ g)) ∘ T'`. -/
theorem topOneCornerEquiv_mapRight_botCornerMap (g : N →ₗ[TensorKLR Q ν'' ν'''] N')
    (x : Ind Q q.γ q.δ (botCorner Q q N)) :
    (topOneCornerEquiv q N' hsym (BalancedTensor.mapRight (botCornerMap q g) x) :
        MackeyLeftInd Q N' q) =
      BalancedTensor.mapRight (BalancedTensor.mapRight g)
        (topOneCornerEquiv q N hsym x : MackeyLeftInd Q N q) := by
  induction x using BalancedTensor.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul b n =>
    rw [BalancedTensor.mapRight_tmul, topOneCornerEquiv_tmul, topOneCornerEquiv_tmul, map_smul,
      BalancedTensor.mapRight_tmul, BalancedTensor.mapRight_tmul]
    rfl
  | add x x' hx hx' => simp only [map_add, Submodule.coe_add, hx, hx']

/-- **`1 ⊗ (1 ⊗ g)` on the identity-shuffle spans**, through `T'`. -/
def topOneSpanMap (g : N →ₗ[TensorKLR Q ν'' ν'''] N') :
    mackeyTopOneSpan (Q := Q) q N →ₗ[k] mackeyTopOneSpan (Q := Q) q N' :=
  (topOneCornerEquiv q N' hsym).toLinearMap ∘ₗ
    ((BalancedTensor.mapRight (botCornerMap q g)).restrictScalars k) ∘ₗ
      (topOneCornerEquiv q N hsym).symm.toLinearMap

/-- `topOneSpanMap` is the restriction of `1 ⊗ (1 ⊗ g)`. -/
theorem coe_topOneSpanMap (g : N →ₗ[TensorKLR Q ν'' ν'''] N')
    (y : mackeyTopOneSpan (Q := Q) q N) :
    (topOneSpanMap q hsym g y : MackeyLeftInd Q N' q) =
      BalancedTensor.mapRight (BalancedTensor.mapRight g) (y : MackeyLeftInd Q N q) :=
  (topOneCornerEquiv_mapRight_botCornerMap q hsym g _).trans
    (congrArg (fun t : mackeyTopOneSpan (Q := Q) q N =>
      BalancedTensor.mapRight (BalancedTensor.mapRight g) (t : MackeyLeftInd Q N q))
      (LinearEquiv.apply_symm_apply _ y))

end KLR.KLRAlgebra

namespace Stendhal

open KLR KLRAlgebra TypeA

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin (a + r) → I →₀ ℕ} {θ β : Multiset I}
  {N N' : Type*} [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]
  [AddCommGroup N'] [Module k N'] [Module (cutFactorAlgebra Q Λ θ β) N']
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N']

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ

variable (g : N →ₗ[cutFactorAlgebra Q Λ θ β] N')

theorem cutShuffleMap_mem_indMackeyFilt_hom {n c : ℕ} {y : CutShuffle Q Λ θ β N}
    (hy : y ∈ indMackeyFilt Q Λ θ β N n c) :
    cutShuffleMap Q Λ θ β g y ∈ indMackeyFilt Q Λ θ β N' n c :=
  mapRight_mem_indMackeyStep (cutInputHom Q Λ θ β g) hy

theorem cutShuffleMap_mem_indMackeyFiltLower_hom {n c : ℕ} {y : CutShuffle Q Λ θ β N}
    (hy : y ∈ indMackeyFiltLower Q Λ θ β N n c) :
    cutShuffleMap Q Λ θ β g y ∈ indMackeyFiltLower Q Λ θ β N' n c := by
  cases c with
  | zero =>
    change y ∈ (⊥ : Submodule k _) at hy
    rw [Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _
  | succ c => exact cutShuffleMap_mem_indMackeyFilt_hom g hy

theorem cutStandardMap_mem_cutMackeyFiltLower_hom {n c : ℕ} {v : CutStandard Q Λ θ β N}
    (hv : v ∈ cutMackeyFiltLower Q Λ θ β N n c) :
    cutStandardMap Q Λ θ β g v ∈ cutMackeyFiltLower Q Λ θ β N' n c := by
  obtain ⟨y, hy, rfl⟩ := hv
  exact ⟨cutShuffleMap Q Λ θ β g y, cutShuffleMap_mem_indMackeyFiltLower_hom g hy, rfl⟩

variable (n c : ℕ)

/-- **A module map `g : N → N'` on the layers** `F_c / F_{c-1}` of `Ind N` and `Ind N'`. -/
def cutShuffleLayerHom :
    SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c) →ₗ[k]
      SubLayer (indMackeyFilt Q Λ θ β N' n c) (indMackeyFiltLower Q Λ θ β N' n c) :=
  subLayerMap ((cutShuffleMap Q Λ θ β g).restrictScalars k)
    (fun _ hy => cutShuffleMap_mem_indMackeyFilt_hom g hy)
    (fun _ hy => cutShuffleMap_mem_indMackeyFiltLower_hom g hy)

/-- **A module map `g : N → N'` on the layers** `F_c(𝕊) / F_{c-1}(𝕊)` of `𝕊(N)` and `𝕊(N')`. -/
def cutStandardLayerHom :
    SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c) →ₗ[k]
      SubLayer (cutMackeyFilt Q Λ θ β N' n c) (cutMackeyFiltLower Q Λ θ β N' n c) :=
  subLayerMap (cutStandardMap Q Λ θ β g)
    (fun _ hv => cutStandardMap_mem_cutMackeyFilt g hv)
    (fun _ hv => cutStandardMap_mem_cutMackeyFiltLower_hom g hv)

/-- The layer map `Ind → 𝕊` is natural. -/
theorem cutMackeyLayerMap_cutShuffleLayerHom
    (y : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c)) :
    cutMackeyLayerMap Q Λ θ β N' n c (cutShuffleLayerHom g n c y) =
      cutStandardLayerHom g n c (cutMackeyLayerMap Q Λ θ β N n c y) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

/-- `indLayerCastEquiv` carries `cutShuffleLayerHom g` to `KLRAlgebra.indMackeyLayerMap`. -/
theorem indLayerCastEquiv_cutShuffleLayerHom
    (y : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c)) :
    indLayerCastEquiv Q Λ θ β N' n c (cutShuffleLayerHom g n c y) =
      indMackeyLayerMap (cutInputHom Q Λ θ β g) n c (indLayerCastEquiv Q Λ θ β N n c y) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

variable {n} in
/-- `cutShuffleLayerHom g` commutes with the elements preserving the filtration. -/
theorem cutShuffleLayerHom_act {z : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (y : SubLayer (indMackeyFilt Q Λ θ β N n c) (indMackeyFiltLower Q Λ θ β N n c)) :
    cutShuffleLayerHom g n c (indLayerAct hz c y) =
      indLayerAct hz c (cutShuffleLayerHom g n c y) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact (cutShuffleMap Q Λ θ β g).map_smul z (v : CutShuffle Q Λ θ β N)

variable (hQ : KLRSymm Q)

variable {n} in
/-- `cutStandardLayerHom g` commutes with the elements preserving the filtration. -/
theorem cutStandardLayerHom_act {z : KLRAlgebra k S (α + δ)}
    (hz : PreservesMackeyFilt n (Multiset.card α) z)
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutStandardLayerHom g n c (cutLayerAct hQ hz c y) =
      cutLayerAct hQ hz c (cutStandardLayerHom g n c y) := by
  induction y using Submodule.Quotient.induction_on with
  | H v =>
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact cutStandardMap_action Q Λ θ β hQ g (affineToTensor Q Λ θ β z) (v : CutStandard Q Λ θ β N)

/-- `cutLayerIndexCast` is natural. -/
theorem cutLayerIndexCast_layerHom {n n' : ℕ} (h : n = n')
    (y : SubLayer (cutMackeyFilt Q Λ θ β N n c) (cutMackeyFiltLower Q Λ θ β N n c)) :
    cutLayerIndexCast Q Λ θ β N' h c (cutStandardLayerHom g n c y) =
      cutStandardLayerHom g n' c (cutLayerIndexCast Q Λ θ β N h c y) := by
  subst h
  rfl

end Stendhal

end Categorification
