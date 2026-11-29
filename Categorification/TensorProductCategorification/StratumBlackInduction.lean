/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.BlockInductionCopy
import Categorification.TensorProductCategorification.PowerCyclotomicFiniteAction
import Categorification.WeightedKLR.RedStrands.FiFiltrationStatement

/-!
# Adding a black strand on the strata

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Proposition 5.5 and Corollary 5.27. For blocks `b'`, `b` with `b_{κ+1} = i + b'_{κ+1}` (agreeing
elsewhere, `b_0 = b'_0 = 0`), Webster's `ₖFᵢ` (induction along `blockBlackRes`, on right
modules over the block algebras) corresponds, under the equivalences
`stratumPowerFiniteActionEquivalence` of the strata with the weight spaces of the cyclotomic
`g^{⊕ℓ}`-action, to the cyclotomic induction `F_{(κ,i)}` of that action (Losev–Webster,
arXiv:1303.1336v3, §3.2, TPC3).

* `indCopyIndBlockBlack`: induction along `copyInd` is `ₖFᵢ`, semilinearly along
  `copyTensorBlockOp : ⊗_r R^{λ_r}(b_{r+1}) ≅ Bᵐᵒᵖ`.
* `stratumBlockBlackInd`: `ₖFᵢ` of a finitely generated module over the corner `E_{ξ'}` of the
  stratum of `b'`, as a module over the corner `E_ξ` of the stratum of `b`.
* `stratumPowerE_blockBlackInd`: `F_{(κ,i)} ∘ G_{b'} ≅ G_b ∘ ₖFᵢ` on objects, for the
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

variable (Λ) in
/-- The ring isomorphism `⊗_r R^{λ_r}(b_{r+1}) ≅ Bᵐᵒᵖ`. -/
abbrev copyTensorBlockOp (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0) :
    CopyTensor Q (fun r i => Λ r i) (rightBlock b) ≃+* (BlockAlgebra k Q Λ b)ᵐᵒᵖ :=
  (blockAlgebraEquivCopyTensor hQ b hb0).symm.toRingEquiv.trans
    (blockAlgebraFlip Q Λ b).toRingEquiv

variable (Q Λ) in
/-- `copyInd` as a map of nonunital rings. -/
abbrev copyIndHom : CopyTensor Q (fun r i => Λ r i) (rightBlock b') →ₙ+*
    CopyTensor Q (fun r i => Λ r i) (rightBlock b) :=
  (copyInd (k := k) (Q := Q) (fun r i => Λ r i) (rightBlock b') (rightBlock b) κ i hκ hr :
    CopyTensor Q (fun r i => Λ r i) (rightBlock b') →ₙₐ[k]
      CopyTensor Q (fun r i => Λ r i) (rightBlock b))

variable (Λ) in
/-- `copyTensorBlockOp` intertwines `copyInd` with `blockBlackResOp`. -/
theorem blockBlackResOp_copyTensorBlockOp (t : CopyTensor Q (fun r i => Λ r i) (rightBlock b')) :
    blockBlackResOp Q Λ i κ h0 hr hκ (copyTensorBlockOp Λ hQ b' hb0' t) =
      copyTensorBlockOp Λ hQ b hb0 (copyIndHom Q Λ i κ hr hκ t) := by
  obtain ⟨y, rfl⟩ := (blockAlgebraEquivCopyTensor (Λ := Λ) hQ b' hb0').surjective t
  have := blockAlgebraEquivCopyTensor_blockBlackRes Q Λ i κ h0 hr hκ hQ hb0 hb0' y
  simp only [copyTensorBlockOp, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
    AlgEquiv.symm_apply_apply]
  erw [← this]
  rw [AlgEquiv.symm_apply_apply, blockAlgebraFlip_blockBlackRes]
  rfl

variable (Λ) in
/-- **Induction along `copyInd` is Webster's `ₖFᵢ`**: for a module `N` over
`⊗_r R^{λ_r}(b'_{r+1})` and a right `B'`-module `M` with a semilinear isomorphism `N ≃ M` along
`copyTensorBlockOp`, induction of `N` along `copyInd` is `ₖFᵢ M`, semilinearly. -/
def indCopyIndBlockBlack {N : Type} [AddCommGroup N]
    [Module (CopyTensor Q (fun r i => Λ r i) (rightBlock b')) N] (M : Type) [AddCommGroup M]
    [Module k M] [Module (BlockAlgebra k Q Λ b')ᵐᵒᵖ M]
    [IsScalarTower k (BlockAlgebra k Q Λ b')ᵐᵒᵖ M]
    (g : N ≃+ M) (hg : ∀ t n, g (t • n) = copyTensorBlockOp Λ hQ b' hb0' t • g n) :
    Ind N (copyIndHom Q Λ i κ hr hκ) ≃+ BlockBlackInd Q Λ i κ h0 hr hκ M :=
  Ind.transport (φ := copyIndHom Q Λ i κ hr hκ) (φ' := blockBlackResOp Q Λ i κ h0 hr hκ)
    (copyTensorBlockOp Λ hQ b' hb0') (copyTensorBlockOp Λ hQ b hb0)
    (blockBlackResOp_copyTensorBlockOp Λ hQ i κ h0 hr hκ hb0 hb0') g hg

variable (Λ) in
/-- `indCopyIndBlockBlack` is semilinear along `copyTensorBlockOp`. -/
theorem indCopyIndBlockBlack_smul {N : Type} [AddCommGroup N]
    [Module (CopyTensor Q (fun r i => Λ r i) (rightBlock b')) N] (M : Type) [AddCommGroup M]
    [Module k M] [Module (BlockAlgebra k Q Λ b')ᵐᵒᵖ M]
    [IsScalarTower k (BlockAlgebra k Q Λ b')ᵐᵒᵖ M]
    (g : N ≃+ M) (hg : ∀ t n, g (t • n) = copyTensorBlockOp Λ hQ b' hb0' t • g n) (c) (x) :
    indCopyIndBlockBlack Λ hQ i κ h0 hr hκ hb0 hb0' M g hg (c • x) =
      copyTensorBlockOp Λ hQ b hb0 c •
        indCopyIndBlockBlack Λ hQ i κ h0 hr hκ hb0 hb0' M g hg x :=
  Ind.transport_smul _ _ _ _ _ c x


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

/-- A finitely generated module viewed through a ring isomorphism is finitely generated. -/
theorem moduleFinite_moduleVia {R S : Type} [Ring R] [Ring S] (σ : R ≃+* S) (N : Type)
    [AddCommGroup N] [Module R N] [Module.Finite R N] : Module.Finite S (ModuleVia σ N) :=
  Module.Finite.of_surjective_compatible (M := N) (V := ModuleVia σ N) (AddMonoidHom.id N)
    Function.surjective_id σ (fun r n => by
      change r • n = σ.symm (σ r) • n
      rw [σ.symm_apply_apply])

/-- `σ ∘ (σ ⬝ g⁻¹)⁻¹ = g` for ring isomorphisms `σ : R ≃ Sᵐᵒᵖ` and `g : S ≃ Sᵐᵒᵖ`. -/
theorem ringEquiv_apply_trans_symm_symm {R S : Type} [Ring R] [Semiring S] [Algebra k S]
    (σ : R ≃+* Sᵐᵒᵖ) (g : S ≃ₐ[k] Sᵐᵒᵖ) (y : S) :
    σ ((σ.trans g.symm.toRingEquiv).symm y) = g y := by
  change σ (σ.symm (g.symm.toRingEquiv.symm y)) = g y
  rw [σ.apply_symm_apply]
  rfl

/-- **`ₖFᵢ` on the strata**: for a finitely generated module `N` over the corner `E_{ξ'}` of
the stratum of `b'`, the module `ₖFᵢ N` over the corner `E_ξ` of the stratum of `b`, through
`E_ξ ≅ Bᵐᵒᵖ`. -/
def stratumBlockBlackInd (N : FGModuleCat E') : FGModuleCat E :=
  ⟨(ModuleCat.restrictScalars (stratumCornerBlockEquiv hQ b hb0 he).toRingHom).obj
    (ModuleCat.of (BlockAlgebra k Q Λ b)ᵐᵒᵖ (BlockBlackInd Q Λ i κ h0 hr hκ
      (ModuleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj))), by
    have : Module.Finite E' N.obj := N.2
    have := moduleFinite_moduleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj
    have : Module.Finite (BlockAlgebra k Q Λ b)ᵐᵒᵖ (BlockBlackInd Q Λ i κ h0 hr hκ
        (ModuleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj)) := Ind.finite
    exact (moduleFinite_restrictScalars_iff (stratumCornerBlockEquiv hQ b hb0 he) _).2 this⟩


/-- The block algebra module of a stratum module `N`, as a module over `⊗_r R^{λ_r}(b_{r+1})`:
the first two steps of `stratumPowerFiniteActionEquivalence`. -/
abbrev stratumCopyModule (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
    (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))))
    (N : FGModuleCat
      (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he)) :
    FGModuleCat (CopyTensor Q (fun r i => Λ r i) (rightBlock b)) :=
  (fgRingEquiv (blockAlgebraEquivCopyTensor (Λ := Λ) hQ b hb0).toRingEquiv).symm.functor.obj
    ((fgRingEquiv (stratumCornerBlockFlip hQ b hb0 he)).symm.functor.obj N)

/-- **Induction along `copyInd` of a stratum module is `ₖFᵢ`**, as modules over
`⊗_r R^{λ_r}(b_{r+1})` through `copyTensorBlockOp`. -/
def indCopyIndBlockBlackIso (N : FGModuleCat E') :
    (InductionAlong.functor.{0, 0} (copyIndHom Q Λ i κ hr hκ)).obj
        (stratumCopyModule hQ b' hb0' he' N).obj ≅
      (ModuleCat.restrictScalars (copyTensorBlockOp Λ hQ b hb0).toRingHom).obj
        (ModuleCat.of (BlockAlgebra k Q Λ b)ᵐᵒᵖ (BlockBlackInd Q Λ i κ h0 hr hκ
          (ModuleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj))) :=
  LinearEquiv.toModuleIso (X₁ := (InductionAlong.functor.{0, 0} (copyIndHom Q Λ i κ hr hκ)).obj
        (stratumCopyModule hQ b' hb0' he' N).obj)
    (X₂ := (ModuleCat.restrictScalars (copyTensorBlockOp Λ hQ b hb0).toRingHom).obj
        (ModuleCat.of (BlockAlgebra k Q Λ b)ᵐᵒᵖ (BlockBlackInd Q Λ i κ h0 hr hκ
          (ModuleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj))))
    { indCopyIndBlockBlack Λ hQ i κ h0 hr hκ hb0 hb0'
        (N := (stratumCopyModule hQ b' hb0' he' N).obj)
        (ModuleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj)
        (AddEquiv.refl ((stratumCopyModule hQ b' hb0' he' N).obj : Type))
        (fun _ _ => rfl) with
      map_smul' := fun c x => indCopyIndBlockBlack_smul Λ hQ i κ h0 hr hκ hb0 hb0'
          (N := (stratumCopyModule hQ b' hb0' he' N).obj)
          (ModuleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj)
          (AddEquiv.refl ((stratumCopyModule hQ b' hb0' he' N).obj : Type)) (fun _ _ => rfl) c x }

/-- `copyTensorBlockOp` is the composite of the ring maps of the first two steps of
`stratumPowerFiniteActionEquivalence` with `E_ξ ≅ Bᵐᵒᵖ`. -/
theorem copyTensorBlockOp_eq_comp :
    (copyTensorBlockOp Λ hQ b hb0).toRingHom =
      ((stratumCornerBlockEquiv hQ b hb0 he).toRingHom.comp
        ((stratumCornerBlockFlip hQ b hb0 he).symm : BlockAlgebra k Q Λ b →+* E)).comp
        ((blockAlgebraEquivCopyTensor (Λ := Λ) hQ b hb0).toRingEquiv.symm :
          CopyTensor Q (fun r i => Λ r i) (rightBlock b) →+* BlockAlgebra k Q Λ b) :=
  RingHom.ext fun c => (ringEquiv_apply_trans_symm_symm (stratumCornerBlockEquiv hQ b hb0 he)
    (blockAlgebraFlip Q Λ b) ((blockAlgebraEquivCopyTensor (Λ := Λ) hQ b hb0).symm c)).symm

/-- The module of `stratumBlockBlackInd N` over `⊗_r R^{λ_r}(b_{r+1})` is `ₖFᵢ N` restricted
along `copyTensorBlockOp`. -/
def stratumCopyModuleBlockBlackIso (N : FGModuleCat E') :
    (ModuleCat.restrictScalars (copyTensorBlockOp Λ hQ b hb0).toRingHom).obj
        (ModuleCat.of (BlockAlgebra k Q Λ b)ᵐᵒᵖ (BlockBlackInd Q Λ i κ h0 hr hκ
          (ModuleVia (stratumCornerBlockEquiv hQ b' hb0' he') N.obj))) ≅
      (stratumCopyModule hQ b hb0 he
        (stratumBlockBlackInd hQ i κ h0 hr hκ hb0 hb0' he he' N)).obj :=
  ModuleCat.restrictScalarsComp'App _ _ _ (copyTensorBlockOp_eq_comp hQ hb0 he) _ ≪≫
    (ModuleCat.restrictScalars _).mapIso (ModuleCat.restrictScalarsComp'App _ _ _ rfl _)


open Limits in
/-- **Adding a black strand to a block is the action of `ⱼFᵢ` on the strata** (Webster,
arXiv:1309.3796v3, Proposition 5.5 and Corollary 5.27): under the equivalences
`stratumPowerFiniteActionEquivalence` of the strata of the blocks `b'` and `b`
(`b_{κ+1} = i + b'_{κ+1}`) with weight spaces of the `g^{⊕ℓ}`-action, the cyclotomic induction
`F_{(κ,i)}` corresponds to `ₖFᵢ` (`stratumBlockBlackInd`). -/
def stratumPowerE_blockBlackInd
    (h : blockWeight (RD.power ℓ) Λw (assemble (rightBlock b')) + (RD.power ℓ).iX (κ, i) =
      blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) (N : FGModuleCat E') :
    ((powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.E (κ, i) h).obj.obj
        ((stratumPowerFiniteActionEquivalence RD Λw hQ hP hlead hdeg hΛ b' hb0' he').functor.obj
          N) ≅
      (stratumPowerFiniteActionEquivalence RD Λw hQ hP hlead hdeg hΛ b hb0 he).functor.obj
        (stratumBlockBlackInd hQ i κ h0 hr hκ hb0 hb0' he he' N) :=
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
  letI : Unique {γ // blockSucc (RD.power ℓ) Λw (κ, i) h γ = β} :=
    { default := ⟨β', Subsingleton.elim _ _⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  let Φ := (cycFinite (powerQ Q ℓ) (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i)
    (RD.power ℓ) Λw (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b)))).ι ⋙
      Pi.eval 𝒞 β
  have hΦ : Φ.FullyFaithful := (ObjectProperty.fullyFaithfulι _).comp
    (piSubsingletonEquivalence β 𝒞).fullyFaithfulFunctor
  hΦ.preimageIso
    (biproductUniqueIso _ ≪≫
      (indBlock (powerQ Q ℓ) (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i)
          (RD.power ℓ) Λw (κ, i) h β' β (Subsingleton.elim _ _)).mapIso
        ((piSubsingletonEquivalence β' 𝒞').counitIso.app _) ≪≫
      (copySortedInductionIso hP (fun r i => Λ r i) (rightBlock b') (rightBlock b) κ i hκ
        hr).app (stratumCopyModule hQ b' hb0' he' N).obj ≪≫
      (copySortedEquivalence hP (fun r i => Λ r i) (rightBlock b)).functor.mapIso
        (indCopyIndBlockBlackIso hQ i κ h0 hr hκ hb0 hb0' he' N ≪≫
          stratumCopyModuleBlockBlackIso hQ i κ h0 hr hκ hb0 hb0' he he' N) ≪≫
      ((piSubsingletonEquivalence β 𝒞).counitIso.app _).symm)

end Stratum

end Categorification.TensorProductCategorification
