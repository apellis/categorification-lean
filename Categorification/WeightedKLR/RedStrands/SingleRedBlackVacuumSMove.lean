/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedBlackVacuumWords
import Categorification.WeightedKLR.Rigidity.SMoveCoproductRouteModuleCat

set_option backward.isDefEq.respectTransparency false

/-!
# Proposition 7.22 (b) under coproduct preservation, one red strand

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b), for one red strand, on the unbounded derived category.

The argument has two halves.

1. **Uniqueness on `R^λ-pmod`** ("any choice of isomorphism induces isomorphisms between
   functors"). A strongly equivariant endofunctor `σ` of the derived action `blackPresCL`
   (here: the S-move `T ∘ K`, an explicit input) with `σ(C₀) ≅ C₀`, acting on the block `ν` by
   `S'`, gives `φ : S'(T^λ_ν) ≅ T^λ_ν` (`blackVacuumRegularIso`, from `W`); if the dots and
   crossings act on the `F_𝐢 C₀` as the left multiplications (`hgen`), `φ` commutes with all
   left multiplications of `T^λ_ν` (`blackVacuumRegularIso_comm`).
2. **Extension to `D(T^λ_ν)`**: `S'` is the transport of `K₁ ⋙ T₂` (`cS`), with
   `K_i = N_i ⊗ᴸ -` derived tensor products with dg bimodules and `T₂` right adjoint to `K₂`.
   For a resolution `M → N₂` by a dg bimodule K-projective over the target, `K₁ ⋙ T₂` is the
   derived tensor product with the Hom bimodule `HOM(M, N₁)` under the route hypothesis
   `SMove.PreservesCoproductsSMove K₁ T₂`, and then `S' ≅ 𝟭` (`SMove.sMoveIsoIdModuleCat`).

## Main definitions

* `Categorification.regularIsoOfIdempotents`, `regularIsoOfIdempotents_comm` (generic).
* `SingleRed.blackVacuumRegularIso`, `SingleRed.blackVacuumRegularIso_comm`.
* `SingleRed.blackVacuumSMoveIsoId`, `SingleRed.blackRegularVacuumSMoveIsoId` (vacuum `T^λ_∅`).
* `SingleRed.blackVacuumSMoveIsoIdOfField`, `SingleRed.blackRegularVacuumSMoveIsoIdOfField`: the
  same for `U` an algebra over the ground field and `N₂` concentrated in degree `0`, with the bar
  resolution of `N₂` and the shift structure of `T₂` induced by the adjunction; no resolution or
  shift data is an input.

The inputs `σ, eσ, hσ` (the S-move as a strong transformation, built elsewhere) and `hgen` (the
crossing half of which is built elsewhere) are hypotheses, as is the route hypothesis `hS`;
`hΛ₀` is the route hypothesis of `blackRouqFamily`. The resolution `π` is data.
-/

open CategoryTheory CategoryTheory.Limits MulOpposite

noncomputable section

namespace Categorification

section Generic

variable {T : Type} [Ring T] [HasDerivedCategory.{0} (ModuleCat.{0} T)]
  {ι : Type} [Fintype ι] (e : ι → T) (he : ∀ a, IsIdempotentElem (e a))
  (horth : ∀ a b, a ≠ b → e a * e b = 0) (hsum : ∑ a, e a = 1)

set_option hygiene false in
local notation "𝕊" => (DerivedCategory.singleFunctor (ModuleCat.{0} T) 0)

/-- **The isomorphism `S'(T) ≅ T` induced on the regular module**: for an additive endofunctor
`S'` of `D(Mod T)` and `Φ` with `Φ ⋙ S' ≅ Φ` and `Φ(pₐ) ≅ T eₐ` for a complete family of
orthogonal idempotents. -/
def regularIsoOfIdempotents (S' : DerivedCategory (ModuleCat.{0} T) ⥤
      DerivedCategory (ModuleCat.{0} T)) [S'.Additive]
    {P : Type*} [Category P] (Φ : P ⥤ DerivedCategory (ModuleCat.{0} T)) (εΦ : Φ ⋙ S' ≅ Φ)
    (p : ι → P) (κ : ∀ a, Φ.obj (p a) ≅ (𝕊).obj (ModuleCat.of T (idemLeftIdeal (e a)))) :
    S'.obj (regularSingle T) ≅ regularSingle T :=
  summandEndoIso S' Φ εΦ p
    (regularSingleIsoBiproduct e he horth hsum ≪≫ biproduct.mapIso fun a => (κ a).symm)

/-- If `Φ` hits every right multiplication `T eₐ → T e_b` (`hsurj`), then
`regularIsoOfIdempotents` commutes with the right multiplications of `T`. -/
theorem regularIsoOfIdempotents_comm (S' : DerivedCategory (ModuleCat.{0} T) ⥤
      DerivedCategory (ModuleCat.{0} T)) [S'.Additive]
    {P : Type*} [Category P] (Φ : P ⥤ DerivedCategory (ModuleCat.{0} T)) (εΦ : Φ ⋙ S' ≅ Φ)
    (p : ι → P) (κ : ∀ a, Φ.obj (p a) ≅ (𝕊).obj (ModuleCat.of T (idemLeftIdeal (e a))))
    (hsurj : ∀ a b (c : T), ∃ g : p a ⟶ p b, Φ.map g =
      (κ a).hom ≫ (𝕊).map (ModuleCat.ofHom (idemRightMul (e a) (e b) c (he b))) ≫ (κ b).inv)
    (t : T) :
    S'.map ((𝕊).map (moduleRightAct T t)) ≫
        (regularIsoOfIdempotents e he horth hsum S' Φ εΦ p κ).hom =
      (regularIsoOfIdempotents e he horth hsum S' Φ εΦ p κ).hom ≫ (𝕊).map (moduleRightAct T t) :=
  summandEndoIso_comm S' Φ εΦ p _
    (fun a b f => by
      obtain ⟨h, hh⟩ := (𝕊).map_surjective ((κ a).inv ≫ f ≫ (κ b).hom)
      obtain ⟨g, hg⟩ := hsurj a b (h.hom ⟨e a, (he a).eq⟩ : T)
      refine ⟨g, ?_⟩
      have h' : ModuleCat.ofHom (idemRightMul (e a) (e b) (h.hom ⟨e a, (he a).eq⟩ : T) (he b)) =
          h := ModuleCat.hom_ext (eq_idemRightMul (he a) (he b) h.hom).symm
      rw [hg, h', hh]
      simp) _

end Generic

namespace Stendhal.SingleRed

open KLR KLRAlgebra TwoRep QuantumGroup KL3.Diagram CyclotomicAction DoubleDiagram StringDiagrams
open scoped Classical
open Pseudofunctor.StrongTrans
open DG.DegreeZero
open scoped DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] dgDerivedTensorSignCommShift

universe w u₁ u' v'

variable {I : Type} {k : Type} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin 1 → I →₀ ℕ} {ν : Multiset I}
  {C : CartanDatum I} {hQ : IsRouquierQ C Q}
  {P : Presentation.{0, 0}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{0, 0, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := 1)) 0 :
      I ⊕ Fin 1 → ℤ) P)
  (hwf : P.WFDom)
  [∀ β : Multiset I,
    _root_.HasDerivedCategory.{0} (ModuleCat.{0} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin 1, (Λ r i : ℤ))
  (hsym : KLRSymm Q)

set_option hygiene false in
local notation "T" => TensorProductAlgebra k Q Λ ν

set_option hygiene false in
local notation "𝕊" => (DerivedCategory.singleFunctor (ModuleCat.{0} Tᵐᵒᵖ) 0)

set_option hygiene false in
local notation "𝒟" => DerivedCategory (ModuleCat.{0} Tᵐᵒᵖ)

set_option hygiene false in
local notation "𝒸" => (⟨⟨(blockWeight RD Λ₀ ν : X)⟩⟩ :
  RevBicat (CL.presCL RD k (univScalars hQ RD)).Bicat)

set_option hygiene false in
local notation "νb" => (⟨ν, rfl⟩ : WeightBlocks RD Λ₀ (𝒸).as.region)

section Vacuum

variable (C₀ : ∀ β : WeightBlocks RD Λ₀ (blockWeight RD Λ₀ 0),
    _root_.DerivedCategory (ModuleCat.{0} (TensorProductAlgebra k Q Λ β.1)ᵐᵒᵖ))
  (hC₀ : ∀ β, β.1 ≠ 0 → IsZero (C₀ β))
  (S' : 𝒟 ⥤ 𝒟) [S'.Additive]
  (σ : Stendhal.blackPresCL hP hwf hΛ₀ hsym ⟶ Stendhal.blackPresCL hP hwf hΛ₀ hsym)
  (eσ : (σ.app (vacRegion hQ RD Λ₀)).obj.obj C₀ ≅ C₀)
  (hσ : (σ.app 𝒸).obj ⋙ blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb ≅
    blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb ⋙ S')
  (w : Seq ν → (vacRegion hQ RD Λ₀ ⟶ 𝒸))
  (W : ∀ s, (blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb).obj
      (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map (w s)).obj.obj C₀) ≅
    (𝕊).obj (ModuleCat.of Tᵐᵒᵖ (idemLeftIdeal (redFirstIdem Q Λ ν s))))

/-- **`S'(T^λ_ν) ≅ T^λ_ν` from strong equivariance** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.22 (b): "it suffices to check `S P_∅ ≅ P_∅`"): the isomorphism induced on the
regular module by the vacuum functor, `σ(C₀) ≅ C₀` (`eσ`), the block component `hσ` and
`(u_𝐢 C₀)_ν ≅ e(𝐢) T^λ_ν` (`W`). -/
def blackVacuumRegularIso : S'.obj (regularSingle Tᵐᵒᵖ) ≅ regularSingle Tᵐᵒᵖ :=
  regularIsoOfIdempotents (redFirstIdem Q Λ ν) (redFirstIdem_isIdempotentElem Q Λ ν)
    (fun _ _ h => redFirstIdem_mul_of_ne Q Λ ν h) (sum_redFirstIdem Q Λ ν) S'
    (blackVacuumNuFunctor hP hwf hΛ₀ hsym C₀ hC₀)
    (blackVacuumBlockCompIso hP hwf hΛ₀ hsym C₀ hC₀ 𝒸 νb σ eσ S' hσ)
    (fun s => vacImg hQ RD Λ₀ (blackLam_pair hΛ₀) (w s))
    (blackVacuumKappa hP hwf hΛ₀ hsym C₀ hC₀ w W)

/-- **`blackVacuumRegularIso` commutes with the left multiplications of `T^λ_ν`** (the right
multiplications of `(T^λ_ν)ᵐᵒᵖ`), when the dots and crossings act on the `u_𝐢 C₀` as left
multiplications (`hgen`). -/
theorem blackVacuumRegularIso_comm
    (hgen : ∀ y ∈ redFirstKLRGenerators Q Λ ν, ∀ a b, ∃ η : w a ⟶ w b,
      (blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb).map
          (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂ η).hom.app C₀) =
        (W a).hom ≫ (𝕊).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν a)
          (redFirstIdem Q Λ ν b) y (redFirstIdem_isIdempotentElem Q Λ ν b))) ≫ (W b).inv)
    (t : Tᵐᵒᵖ) :
    S'.map ((𝕊).map (moduleRightAct Tᵐᵒᵖ t)) ≫
        (blackVacuumRegularIso hP hwf hΛ₀ hsym C₀ hC₀ S' σ eσ hσ w W).hom =
      (blackVacuumRegularIso hP hwf hΛ₀ hsym C₀ hC₀ S' σ eσ hσ w W).hom ≫
        (𝕊).map (moduleRightAct Tᵐᵒᵖ t) :=
  regularIsoOfIdempotents_comm _ _ _ _ S' _ _ _ _
    (forall_hit_of_closure _ _ _ _ _ _ _ (closure_redFirstGenerators Q Λ ν) (by
      rintro y (((⟨r, rfl⟩ | ⟨s, rfl⟩) | hx) | hψ)
      · exact mem_hitSubring_algebraMap hP hwf hΛ₀ hsym C₀ hC₀ w W r
      · exact mem_hitSubring_redFirstIdem hP hwf hΛ₀ hsym C₀ hC₀ w W s
      · exact mem_hitSubring_of_twoMorphisms hP hwf hΛ₀ hsym C₀ hC₀ w W y
          (hgen y (Or.inl hx))
      · exact mem_hitSubring_of_twoMorphisms hP hwf hΛ₀ hsym C₀ hC₀ w W y
          (hgen y (Or.inr hψ)))) t

variable [DG.HasDerivedCategory.{0, 0} Tᵐᵒᵖ] {U : Type} [Ring U] [DG.HasDerivedCategory.{0, 0} U]
  {N₁ N₂ M : Type} [AddCommGroup N₁] [DG.DGAddCommGroup N₁] [Module U N₁] [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₁]
  [DG.DGBimodule U Tᵐᵒᵖ N₁] [AddCommGroup N₂] [DG.DGAddCommGroup N₂] [Module U N₂]
  [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₂] [DG.DGBimodule U Tᵐᵒᵖ N₂] [AddCommGroup M] [DG.DGAddCommGroup M]
  [Module U M] [Module (Tᵐᵒᵖ)ᵐᵒᵖ M] [DG.DGBimodule U Tᵐᵒᵖ M]
  {T₂ : DG.DerivedCategory.{0} U ⥤ DG.DerivedCategory.{0} Tᵐᵒᵖ}
  (adj : dgDerivedTensor.{0} U Tᵐᵒᵖ N₂ ⊣ T₂)
  (cS : (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁ ⋙ T₂) ⋙ derivedComparison Tᵐᵒᵖ ≅
    derivedComparison Tᵐᵒᵖ ⋙ S')

section Resolution

variable [T₂.CommShift ℤ] [adj.CommShift ℤ]
  (π : M →ᵈᵍ[U] N₂) (hπ : ∀ (a : Tᵐᵒᵖ) (m : M), π (op a • m) = op a • π m)
  (hq : π.IsQuasiIso) (hM : DG.IsKProjective.{0} U M)

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, under coproduct
preservation** (intermediate statement). Let `S'` be the block `ν` component (`hσ`) of a
strongly equivariant endofunctor `σ` of the derived action `blackPresCL` (the S-move `T ∘ K`)
with `σ(C₀) ≅ C₀` (`eσ`), with `(u_𝐢 C₀)_ν ≅ e(𝐢) T^λ_ν` (`W`) and the dots and crossings
acting as left multiplications (`hgen`). Suppose that `S'` is the transport (`cS`) of
`K₁ ⋙ T₂` on dg-lean's `D(T^λ_ν)`, where `K_i = N_i ⊗ᴸ -` are the derived tensor products with
dg bimodules `N_i` and `T₂` is right adjoint to `K₂` (`adj`), and let `π : M → N₂` be a
resolution of `N₂` by a dg bimodule K-projective over the target (`hπ`, `hq`, `hM`). Then
`S' ≅ 𝟭`, under:

* `hS`: the **route hypothesis** `SMove.PreservesCoproductsSMove K₁ T₂` (the S-move preserves
  coproducts), not in the source; its removal is tracked by a roadmap item;
* `hΛ₀`: the route hypothesis of `blackRouqFamily`.

The step from `S'(T^λ_ν) ≅ T^λ_ν` to `S' ≅ 𝟭` presents `K₁ ⋙ T₂` as the derived tensor product
with the Hom bimodule `HOM(M, N₁)` (`SMove.sMoveIsoIdModuleCat`). -/
def blackVacuumSMoveIsoId (hS : SMove.PreservesCoproductsSMove (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁) T₂)
    (hgen : ∀ y ∈ redFirstKLRGenerators Q Λ ν, ∀ a b, ∃ η : w a ⟶ w b,
      (blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb).map
          (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂ η).hom.app C₀) =
        (W a).hom ≫ (𝕊).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν a)
          (redFirstIdem Q Λ ν b) y (redFirstIdem_isIdempotentElem Q Λ ν b))) ≫ (W b).inv) :
    S' ≅ 𝟭 _ :=
  SMove.sMoveIsoIdModuleCat adj cS π hπ hq hM hS
    (blackVacuumRegularIso hP hwf hΛ₀ hsym C₀ hC₀ S' σ eσ hσ w W)
    (blackVacuumRegularIso_comm hP hwf hΛ₀ hsym C₀ hC₀ S' σ eσ hσ w W hgen)

end Resolution

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, under coproduct
preservation, over a field** (intermediate statement): `blackVacuumSMoveIsoId` for `U` an
algebra over the ground field `k` and `N₂` concentrated in degree `0` (`hN₂`, e.g. an ordinary
bimodule `InDegreeZero N`), with the bar resolution of `N₂`
(`SMove.sMoveIsoIdModuleCatOfField`) and the shift structure on `T₂` induced by `adj`. The
hypotheses are those of `blackVacuumSMoveIsoId` without the resolution and shift data: the
inputs `σ, eσ, hσ, W, hgen, cS`, the route hypothesis `hS`
(`SMove.PreservesCoproductsSMove K₁ T₂`) and the route hypothesis `hΛ₀` of
`blackRouqFamily`. -/
def blackVacuumSMoveIsoIdOfField [Algebra k U] (hN₂ : ∀ m : N₂, m ∈ DG.grading 0)
    (hS : SMove.PreservesCoproductsSMove (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁) T₂)
    (hgen : ∀ y ∈ redFirstKLRGenerators Q Λ ν, ∀ a b, ∃ η : w a ⟶ w b,
      (blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb).map
          (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂ η).hom.app C₀) =
        (W a).hom ≫ (𝕊).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν a)
          (redFirstIdem Q Λ ν b) y (redFirstIdem_isIdempotentElem Q Λ ν b))) ≫ (W b).inv) :
    S' ≅ 𝟭 _ :=
  SMove.sMoveIsoIdModuleCatOfField adj cS k hN₂ hS
    (blackVacuumRegularIso hP hwf hΛ₀ hsym C₀ hC₀ S' σ eσ hσ w W)
    (blackVacuumRegularIso_comm hP hwf hΛ₀ hsym C₀ hC₀ S' σ eσ hσ w W hgen)

end Vacuum

section RegularVacuum

variable [DG.HasDerivedCategory.{0, 0} Tᵐᵒᵖ] (S' : 𝒟 ⥤ 𝒟) [S'.Additive]
  {U : Type} [Ring U] [DG.HasDerivedCategory.{0, 0} U]
  {N₁ N₂ M : Type} [AddCommGroup N₁] [DG.DGAddCommGroup N₁] [Module U N₁]
  [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₁] [DG.DGBimodule U Tᵐᵒᵖ N₁] [AddCommGroup N₂] [DG.DGAddCommGroup N₂]
  [Module U N₂] [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₂] [DG.DGBimodule U Tᵐᵒᵖ N₂] [AddCommGroup M]
  [DG.DGAddCommGroup M] [Module U M] [Module (Tᵐᵒᵖ)ᵐᵒᵖ M] [DG.DGBimodule U Tᵐᵒᵖ M]
  {T₂ : DG.DerivedCategory.{0} U ⥤ DG.DerivedCategory.{0} Tᵐᵒᵖ}
  (adj : dgDerivedTensor.{0} U Tᵐᵒᵖ N₂ ⊣ T₂)
  (cS : (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁ ⋙ T₂) ⋙ derivedComparison Tᵐᵒᵖ ≅
    derivedComparison Tᵐᵒᵖ ⋙ S')

section Resolution

variable [T₂.CommShift ℤ] [adj.CommShift ℤ]
  (π : M →ᵈᵍ[U] N₂) (hπ : ∀ (a : Tᵐᵒᵖ) (m : M), π (op a • m) = op a • π m)
  (hq : π.IsQuasiIso) (hM : DG.IsKProjective.{0} U M)

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, with the vacuum
`T^λ_∅`, under coproduct preservation** (intermediate statement): `blackVacuumSMoveIsoId` with
`C₀ = T^λ_∅`, `u_𝐢 = F_𝐢` (`vacuumSeqHom`) and `W` computed (`vacuumSeqBlockIso`). The inputs
are `σ, eσ, hσ` (the S-move `T ∘ K` as a strongly equivariant endofunctor of `blackPresCL`
fixing `T^λ_∅`, acting on the block `ν` by `S'`), `hgen` (dots and crossings on `F_𝐢 T^λ_∅`),
`cS` (`S'` is the transport of `K₁ ⋙ T₂`, with `K_i = N_i ⊗ᴸ -` and `T₂` right adjoint to
`K₂`), a resolution `π : M → N₂` by a dg bimodule K-projective over the target, the route
hypothesis `hS : SMove.PreservesCoproductsSMove K₁ T₂`, and the route hypothesis `hΛ₀` of
`blackRouqFamily`. -/
def blackRegularVacuumSMoveIsoId
    (hS : SMove.PreservesCoproductsSMove (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁) T₂)
    (σ : Stendhal.blackPresCL hP hwf hΛ₀ hsym ⟶ Stendhal.blackPresCL hP hwf hΛ₀ hsym)
    (eσ : (σ.app (vacRegion hQ RD Λ₀)).obj.obj (blackRegularVacuum Q Λ RD Λ₀) ≅
      blackRegularVacuum Q Λ RD Λ₀)
    (hσ : (σ.app 𝒸).obj ⋙ blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb ≅
      blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb ⋙ S')
    (hgen : ∀ y ∈ redFirstKLRGenerators Q Λ ν, ∀ a b,
      ∃ η : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) a ⟶
        vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) b,
        (blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map
            (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂ η).hom.app
              (blackRegularVacuum Q Λ RD Λ₀)) =
          (vacuumSeqBlockIso hP hwf hΛ₀ hsym a).hom ≫
            (𝕊).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν a)
              (redFirstIdem Q Λ ν b) y (redFirstIdem_isIdempotentElem Q Λ ν b))) ≫
            (vacuumSeqBlockIso hP hwf hΛ₀ hsym b).inv) :
    S' ≅ 𝟭 _ :=
  blackVacuumSMoveIsoId hP hwf hΛ₀ hsym (blackRegularVacuum Q Λ RD Λ₀)
    (isZero_blackRegularVacuum (Q := Q) (Λ := Λ) (RD := RD) (Λ₀ := Λ₀)) S' σ eσ hσ
    (vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀))
    (vacuumSeqBlockIso hP hwf hΛ₀ hsym) adj cS π hπ hq hM hS hgen

end Resolution

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, with the vacuum
`T^λ_∅`, under coproduct preservation, over a field** (intermediate statement):
`blackRegularVacuumSMoveIsoId` for `U` an algebra over the ground field `k` and `N₂`
concentrated in degree `0` (`hN₂`), with the bar resolution of `N₂` and the shift structure on
`T₂` induced by `adj`, so that the resolution and shift data are not inputs. The remaining
inputs are `σ, eσ, hσ, hgen, cS`, the route hypothesis `hS` and the route hypothesis `hΛ₀` of
`blackRouqFamily`. -/
def blackRegularVacuumSMoveIsoIdOfField [Algebra k U] (hN₂ : ∀ m : N₂, m ∈ DG.grading 0)
    (hS : SMove.PreservesCoproductsSMove (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁) T₂)
    (σ : Stendhal.blackPresCL hP hwf hΛ₀ hsym ⟶ Stendhal.blackPresCL hP hwf hΛ₀ hsym)
    (eσ : (σ.app (vacRegion hQ RD Λ₀)).obj.obj (blackRegularVacuum Q Λ RD Λ₀) ≅
      blackRegularVacuum Q Λ RD Λ₀)
    (hσ : (σ.app 𝒸).obj ⋙ blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb ≅
      blackBlockEval hP hwf hΛ₀ hsym 𝒸 νb ⋙ S')
    (hgen : ∀ y ∈ redFirstKLRGenerators Q Λ ν, ∀ a b,
      ∃ η : vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) a ⟶
        vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀) b,
        (blackBlockEval hP hwf hΛ₀ hsym _ ⟨ν, rfl⟩).map
            (((Stendhal.blackPresCL hP hwf hΛ₀ hsym).map₂ η).hom.app
              (blackRegularVacuum Q Λ RD Λ₀)) =
          (vacuumSeqBlockIso hP hwf hΛ₀ hsym a).hom ≫
            (𝕊).map (ModuleCat.ofHom (idemRightMul (redFirstIdem Q Λ ν a)
              (redFirstIdem Q Λ ν b) y (redFirstIdem_isIdempotentElem Q Λ ν b))) ≫
            (vacuumSeqBlockIso hP hwf hΛ₀ hsym b).inv) :
    S' ≅ 𝟭 _ :=
  blackVacuumSMoveIsoIdOfField hP hwf hΛ₀ hsym (blackRegularVacuum Q Λ RD Λ₀)
    (isZero_blackRegularVacuum (Q := Q) (Λ := Λ) (RD := RD) (Λ₀ := Λ₀)) S' σ eσ hσ
    (vacuumSeqHom (k := k) (hQ := hQ) (RD := RD) (Λ₀ := Λ₀))
    (vacuumSeqBlockIso hP hwf hΛ₀ hsym) adj cS hN₂ hS hgen

end RegularVacuum

end Stendhal.SingleRed

end Categorification
