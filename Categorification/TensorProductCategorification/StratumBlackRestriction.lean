/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.CopySortedRestriction
import Categorification.TensorProductCategorification.WebsterStratumFiltration

/-!
# Removing a black strand on the strata

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 5.5 and Corollary 5.27. For blocks `b'`, `b` with `b_{κ+1} = i + b'_{κ+1}` (agreeing
elsewhere, `b_0 = b'_0 = 0`), Webster's `ₖEᵢ` (restriction along `blockBlackRes`, on right
modules over the block algebras) corresponds, under the equivalences
`stratumPowerFiniteActionEquivalence` of the strata with the weight spaces of the cyclotomic
`g^{⊕ℓ}`-action, to the cyclotomic restriction `E_{(κ,i)}` of that action (Losev–Webster,
arXiv:1303.1336v3, §3.2, TPC3). This is the restriction counterpart of
`stratumPowerE_blockBlackInd`.

* `resCopyIndBlockBlackIso`: restriction along `copyInd` is `ₖEᵢ`, through
  `copyTensorBlockOp : ⊗_r R^{λ_r}(b_{r+1}) ≅ Bᵐᵒᵖ`.
* `stratumBlockBlackRes`: `ₖEᵢ` of a finitely generated module over the corner `E_ξ` of the
  stratum of `b`, as a module over the corner `E_{ξ'}` of the stratum of `b'`.
* `stratumPowerF_blockBlackRes`: `E_{(κ,i)} ∘ G_b ≅ G_{b'} ∘ ₖEᵢ` on objects, for the
  equivalences `G = stratumPowerFiniteActionEquivalence`.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Categorification.TensorProductCategorification

universe u₁
open CategoryTheory Stendhal StendhalAlgebra KLR MulOpposite InductionAlong

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} (hQ : KLRSymm Q) (i : I)
  (κ : Fin ℓ)
  {b b' : Fin (ℓ + 1) → Multiset I} (h0 : leftBlock b' = leftBlock b)
  (hr : ∀ r, r ≠ κ → rightBlock b' r = rightBlock b r)
  (hκ : {i} + rightBlock b' κ = rightBlock b κ) (hb0 : b 0 = 0) (hb0' : b' 0 = 0)

section Stratum

open CyclotomicAction QuantumGroup QuantumGroup.UDot

variable {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : UDot.WeightDatum C X Y) [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)
  (hP : IsRouquierQ C Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
    (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
      RD.pair (RD.iY i) (Λw j))
  (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))))
  (he' : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b' (ℓ + 1))))

local notation "E" => StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he
local notation "E'" => StratumCorner (loadingCount (ν := blockPrefix b' (ℓ + 1))) (blockRoot b')
  he'

/-- **Restriction along `copyInd` of a stratum module is `ₖEᵢ`**, as modules over
`⊗_r R^{λ_r}(b'_{r+1})` through `copyTensorBlockOp`. -/
def resCopyIndBlockBlackIso (N : FGModuleCat E) :
    (InductionAlong.resFunctor.{0, 0} (copyIndHom Q Λ i κ hr hκ)).obj
        (stratumCopyModule hQ b hb0 he N).obj ≅
      (ModuleCat.restrictScalars (copyTensorBlockOp Λ hQ b' hb0').toRingHom).obj
        (ModuleCat.of (BlockAlgebra k Q Λ b')ᵐᵒᵖ (BlockBlackRes Q Λ i κ h0 hr hκ
          (ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj))) :=
  LinearEquiv.toModuleIso
    (X₁ := (InductionAlong.resFunctor.{0, 0} (copyIndHom Q Λ i κ hr hκ)).obj
        (stratumCopyModule hQ b hb0 he N).obj)
    (X₂ := (ModuleCat.restrictScalars (copyTensorBlockOp Λ hQ b' hb0').toRingHom).obj
        (ModuleCat.of (BlockAlgebra k Q Λ b')ᵐᵒᵖ (BlockBlackRes Q Λ i κ h0 hr hκ
          (ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj))))
    { Res.transport (φ := copyIndHom Q Λ i κ hr hκ) (φ' := blockBlackResOp Q Λ i κ h0 hr hκ)
        (copyTensorBlockOp Λ hQ b' hb0') (copyTensorBlockOp Λ hQ b hb0)
        (blockBlackResOp_copyTensorBlockOp Λ hQ i κ h0 hr hκ hb0 hb0')
        (M := (stratumCopyModule hQ b hb0 he N).obj)
        (M' := ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj)
        (AddEquiv.refl ((stratumCopyModule hQ b hb0 he N).obj : Type)) (fun _ _ => rfl) with
      map_smul' := fun c x => Res.transport_smul (φ := copyIndHom Q Λ i κ hr hκ)
        (φ' := blockBlackResOp Q Λ i κ h0 hr hκ)
        (copyTensorBlockOp Λ hQ b' hb0') (copyTensorBlockOp Λ hQ b hb0)
        (blockBlackResOp_copyTensorBlockOp Λ hQ i κ h0 hr hκ hb0 hb0')
        (M := (stratumCopyModule hQ b hb0 he N).obj)
        (M' := ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj)
        (AddEquiv.refl ((stratumCopyModule hQ b hb0 he N).obj : Type)) (fun _ _ => rfl) c x }

include hP in
/-- `ₖEᵢ` of a finitely generated right module over the block algebra is finitely generated,
for Rouquier parameters (the block algebra is finite-dimensional). -/
theorem moduleFinite_blockBlackRes (N : FGModuleCat E) :
    Module.Finite (BlockAlgebra k Q Λ b')ᵐᵒᵖ (BlockBlackRes Q Λ i κ h0 hr hκ
      (ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj)) := by
  have := finite_blockAlgebra (Λ := Λ) hP hQ b hb0
  have : Module.Finite k (BlockAlgebra k Q Λ b)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have : Module.Finite E N.obj := N.2
  have := moduleFinite_moduleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj
  exact InductionAlong.Res.finite k (φ := blockBlackResOp Q Λ i κ h0 hr hκ)
    (blockBlackResOp_smul Q Λ i κ h0 hr hκ)

/-- **`ₖEᵢ` on the strata**: for a finitely generated module `N` over the corner `E_ξ` of
the stratum of `b`, the module `ₖEᵢ N` over the corner `E_{ξ'}` of the stratum of `b'`, through
`E_{ξ'} ≅ B'ᵐᵒᵖ`. -/
def stratumBlockBlackRes (N : FGModuleCat E) : FGModuleCat E' :=
  ⟨(ModuleCat.restrictScalars (stratumCornerBlockEquiv hQ b' hb0' he').toRingHom).obj
    (ModuleCat.of (BlockAlgebra k Q Λ b')ᵐᵒᵖ (BlockBlackRes Q Λ i κ h0 hr hκ
      (ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj))), by
    have := moduleFinite_blockBlackRes hQ i κ h0 hr hκ hb0 hP he N
    exact (moduleFinite_restrictScalars_iff (stratumCornerBlockEquiv hQ b' hb0' he') _).2 this⟩

/-- The module of `stratumBlockBlackRes N` over `⊗_r R^{λ_r}(b'_{r+1})` is `ₖEᵢ N` restricted
along `copyTensorBlockOp`. -/
def stratumCopyModuleBlockBlackResIso (N : FGModuleCat E) :
    (ModuleCat.restrictScalars (copyTensorBlockOp Λ hQ b' hb0').toRingHom).obj
        (ModuleCat.of (BlockAlgebra k Q Λ b')ᵐᵒᵖ (BlockBlackRes Q Λ i κ h0 hr hκ
          (ModuleVia (stratumCornerBlockEquiv hQ b hb0 he) N.obj))) ≅
      (stratumCopyModule hQ b' hb0' he'
        (stratumBlockBlackRes hQ i κ h0 hr hκ hb0 hb0' hP he he' N)).obj :=
  ModuleCat.restrictScalarsComp'App _ _ _ (copyTensorBlockOp_eq_comp hQ hb0' he') _ ≪≫
    (ModuleCat.restrictScalars _).mapIso (ModuleCat.restrictScalarsComp'App _ _ _ rfl _)

/-- Restriction out of equal blocks of a family of modules over the blocks of a weight. -/
def resBlockCastIso {J : Type} [DecidableEq J] (P : J → J → MvPolynomial (Fin 2) k)
    (a : J → Polynomial k) {Cd : CartanDatum J} {X' Y' : Type u₁} [AddCommGroup X']
    [AddCommGroup Y'] (RD' : UDot.WeightDatum Cd X' Y') (Λ' : X') {z : X'}
    (Z : ∀ γ : WeightBlocks RD' Λ' z, ModuleCat.{0} (CycKLR k P a γ.1)) (c : J)
    {μ : Multiset J} (δ δ' : WeightBlocks RD' Λ' z) (hδ : δ = δ') (p : {c} + μ = δ.1)
    (p' : {c} + μ = δ'.1) :
    (res.{0, 0, 0} P a c p).obj (Z δ) ≅ (res.{0, 0, 0} P a c p').obj (Z δ') := by
  subst hδ
  exact Iso.refl _

open Limits in
/-- **Removing a black strand from a block is the action of `ⱼEᵢ` on the strata** (Webster,
arXiv:1309.3796v3, Proposition 5.5 and Corollary 5.27): under the equivalences
`stratumPowerFiniteActionEquivalence` of the strata of the blocks `b` and `b'`
(`b_{κ+1} = i + b'_{κ+1}`) with weight spaces of the `g^{⊕ℓ}`-action, the cyclotomic restriction
`E_{(κ,i)}` corresponds to `ₖEᵢ` (`stratumBlockBlackRes`). -/
def stratumPowerF_blockBlackRes
    (h : blockWeight (RD.power ℓ) Λw (assemble (rightBlock b')) + (RD.power ℓ).iX (κ, i) =
      blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) (N : FGModuleCat E) :
    ((powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.F (κ, i) h).obj.obj
        ((stratumPowerFiniteActionEquivalence RD Λw hQ hP hlead hdeg hΛ b hb0 he).functor.obj
          N) ≅
      (stratumPowerFiniteActionEquivalence RD Λw hQ hP hlead hdeg hΛ b' hb0' he').functor.obj
        (stratumBlockBlackRes hQ i κ h0 hr hκ hb0 hb0' hP he he' N) :=
  let β : WeightBlocks (RD.power ℓ) Λw
      (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) := ⟨_, rfl⟩
  let β' : WeightBlocks (RD.power ℓ) Λw
      (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b'))) := ⟨_, rfl⟩
  let 𝒞 := fun γ : WeightBlocks (RD.power ℓ) Λw
      (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) =>
    ModuleCat.{0} (CycKLR k (powerQ Q ℓ)
      (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) γ.1)
  let 𝒞' := fun γ : WeightBlocks (RD.power ℓ) Λw
      (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b'))) =>
    ModuleCat.{0} (CycKLR k (powerQ Q ℓ)
      (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) γ.1)
  let Φ' := (cycFinite (powerQ Q ℓ) (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i)
    (RD.power ℓ) Λw (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b')))).ι ⋙
      Pi.eval 𝒞' β'
  have hΦ' : Φ'.FullyFaithful := (ObjectProperty.fullyFaithfulι _).comp
    (piSubsingletonEquivalence β' 𝒞').fullyFaithfulFunctor
  hΦ'.preimageIso
    (resBlockCastIso (powerQ Q ℓ) (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i)
        (RD.power ℓ) Λw _ (κ, i) (blockSucc (RD.power ℓ) Λw (κ, i) h β') β
        (Subtype.ext (single_add_assemble hκ hr)) _ (single_add_assemble hκ hr) ≪≫
      (res.{0, 0, 0} (powerQ Q ℓ) (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i)
          (κ, i) (single_add_assemble hκ hr)).mapIso
        ((piSubsingletonEquivalence β 𝒞).counitIso.app _) ≪≫
      copySortedRestrictionIso hP (fun r i => Λ r i) (rightBlock b') (rightBlock b) κ i hκ hr
        (stratumCopyModule hQ b hb0 he N).obj ≪≫
      (copySortedEquivalence hP (fun r i => Λ r i) (rightBlock b')).functor.mapIso
        (resCopyIndBlockBlackIso hQ i κ h0 hr hκ hb0 hb0' he N ≪≫
          stratumCopyModuleBlockBlackResIso hQ i κ h0 hr hκ hb0 hb0' hP he he' N) ≪≫
      ((piSubsingletonEquivalence β' 𝒞').counitIso.app _).symm)

end Stratum

end Categorification.TensorProductCategorification
