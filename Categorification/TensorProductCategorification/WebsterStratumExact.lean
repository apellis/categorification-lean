/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterStratumStandardization

/-!
# The standardization functor `Δ_ξ` of a block stratum is the standardization of Def. 5.4

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Corollary 5.27. Fix blocks `b` with `b_0 = 0`, black weight `ν = b_0 + ⋯ + b_ℓ` and the black
count `ξ = blockRoot b`. Let `E_ξ = ē_ξ Ā_ξ ē_ξ` be the corner of the stratum `ξ` of `T^λ_ν`
(`IdempotentStratumQuotient.lean`) and `B = R^{λ_1}(b_1) ⊗ ⋯ ⊗ R^{λ_ℓ}(b_ℓ)` the block algebra.

* `stratumCornerBlockEquiv`: **`E_ξ ≅ Bᵐᵒᵖ`**, from `E_ξ ≅ End_{T^λ}(S^L_ξ)ᵐᵒᵖ`
  (`cornerStandardEndHom_bijective`) and Proposition 5.26 (`bijective_leftBlockActionOf`).
  Under `Ā_ξ ē_ξ ≅ S^L_ξ`, right multiplication by `x ∈ E_ξ` is the block action of the image of
  `x` (`stratumCornerStandardEquiv_op_smul`).
* `inductionStandardizationEquiv`: **`Δ_ξ N = Ā_ξ ē_ξ ⊗_{E_ξ} N ≅ N ⊗_B S^L_α`**, the left-module
  form of the standardization of Definition 5.4, with `N` a right `B`-module through
  `E_ξ ≅ Bᵐᵒᵖ`; natural in `N` (`inductionStandardizationEquiv_map`).
* `stratumInduction_map_injective`, `preservesMonomorphisms_stratumInduction`,
  `preservesMonomorphisms_stratumStandardization`: by Proposition 5.7
  (`standardizationPreservesInjective`), the left adjoint `Δ_ξ` of `π_ξ` preserves
  monomorphisms, i.e. it is exact.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR MulOpposite InductionAlong CategoryTheory

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} (hQ : KLRSymm Q)
  (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
  (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))))

local notation "A" => TensorProductAlgebra k Q Λ (blockPrefix b (ℓ + 1))
local notation "R" => StratumRing (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1))) loadingCount
  (blockRoot b)
local notation "q" => Ideal.Quotient.mk (stratumIdeal (loadingIdem Q Λ
  (ν := blockPrefix b (ℓ + 1))) loadingCount (blockRoot b))
local notation "E" => StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he
local notation "φ" => stratumCornerIncl (loadingCount (ν := blockPrefix b (ℓ + 1)))
  (blockRoot b) he
local notation "L" => LeftRootStandard (ν := blockPrefix b (ℓ + 1)) Q Λ (blockRoot b)
local notation "B" => BlockAlgebra k Q Λ b
local notation "hα" => rootNonViolated_of_zero b hb0
local notation "BL" => BlockLeftStandard Q Λ b rfl (rootNonViolated_of_zero b hb0)
local notation "SE" => stratumCornerStandardEquiv (blockRoot b) he

/-- The right action of `E_ξ` on `Ā_ξ ē_ξ` (a shortcut for instance search). -/
abbrev cornerOpSMul : SMul Eᵐᵒᵖ (Corner φ) :=
  (cornerOpModule φ).toDistribMulAction.toMulAction.toSMul

attribute [local instance] cornerOpSMul

/-- `S^L_ξ` as the bimodule `S^L_α` of Proposition 5.3. -/
def toBlockLeftStandard (v : L) : BL := v

/-- The bimodule `S^L_α` of Proposition 5.3 as `S^L_ξ`. -/
def ofBlockLeftStandard (v : BL) : L := v

/-! ### The corner is the opposite block algebra -/

variable (Λ) in
include hQ in
/-- The block action `B ≅ End_{T^λ}(S^L_α)` of Proposition 5.26. -/
def blockActionEquiv : B ≃ₐ[k] Module.End A L :=
  AlgEquiv.ofBijective (leftBlockActionOf Q Λ b rfl hα)
    (bijective_leftBlockActionOf Q Λ b hα hQ hb0)

include hQ in
/-- **The corner `E_ξ` is the opposite block algebra**: `E_ξ ≅ End_{T^λ}(S^L_ξ)ᵐᵒᵖ ≅ Bᵐᵒᵖ`
(Webster, arXiv:1309.3796v3, Proposition 5.26, through `Ā_ξ ē_ξ ≅ S^L_ξ`). -/
def stratumCornerBlockEquiv : E ≃+* Bᵐᵒᵖ :=
  (RingEquiv.ofBijective (cornerStandardEndHom (blockRoot b) he)
    (cornerStandardEndHom_bijective (blockRoot b) he)).trans
    (RingEquiv.op (blockActionEquiv Λ hQ b hb0).symm.toRingEquiv)

local notation "σ" => stratumCornerBlockEquiv hQ b hb0 he

theorem leftBlockActionOf_stratumCornerBlockEquiv (x : E) :
    leftBlockActionOf Q Λ b rfl hα (unop (σ x)) = cornerStandardEnd (blockRoot b) he x :=
  (blockActionEquiv Λ hQ b hb0).apply_symm_apply _

attribute [irreducible] stratumCornerBlockEquiv

/-- Under `Ā_ξ ē_ξ ≅ S^L_ξ`, right multiplication by `x ∈ E_ξ` is the block action of the image
of `x` in `Bᵐᵒᵖ`. -/
theorem stratumCornerStandardEquiv_op_smul (x : E) (z : Corner φ) :
    toBlockLeftStandard b hb0 (SE (op x • z)) =
      op (σ x) • toBlockLeftStandard b hb0 (SE z) := by
  rw [← op_unop (σ x), op_op_smul_blockLeftStandard, leftBlockActionOf_stratumCornerBlockEquiv]
  exact congrArg (toBlockLeftStandard b hb0)
    (cornerStandardEnd_stratumToRootStandard (blockRoot b) he x z.2).symm

theorem stratumCornerStandardEquiv_symm_op_smul (a : Bᵐᵒᵖ) (v : BL) :
    (SE).symm (ofBlockLeftStandard b hb0 (op a • v)) =
      op ((σ).symm a) • (SE).symm (ofBlockLeftStandard b hb0 v) := by
  apply (SE).injective
  rw [AddEquiv.apply_symm_apply]
  have h := stratumCornerStandardEquiv_op_smul hQ b hb0 he ((σ).symm a)
    ((SE).symm (ofBlockLeftStandard b hb0 v))
  rw [RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
  exact (congrArg (ofBlockLeftStandard b hb0) h).symm

theorem stratumCornerStandardEquiv_symm_smul (a : A) (v : L) :
    (SE).symm (a • v) = q a • (SE).symm v := by
  apply (SE).injective
  rw [AddEquiv.apply_symm_apply, stratumCornerStandardEquiv_smul, AddEquiv.apply_symm_apply]

/-- The scalars act on `S^L_α` through the block algebra as through `k`. -/
theorem op_algebraMap_smul_blockLeftStandard (c : k) (v : BL) :
    op (algebraMap k Bᵐᵒᵖ c) • v = c • v := by
  rw [← MulOpposite.algebraMap_apply, algebraMap_smul]

/-- The scalars `k` act on `Ā_ξ ē_ξ` through `E_ξ ≅ Bᵐᵒᵖ` as through `T^λ`. -/
theorem op_stratumCornerBlockEquiv_symm_algebraMap_smul (c : k) (z : Corner φ) :
    op ((σ).symm (algebraMap k Bᵐᵒᵖ c)) • z = q (algebraMap k A c) • z := by
  apply (SE).injective
  have h := stratumCornerStandardEquiv_op_smul hQ b hb0 he ((σ).symm (algebraMap k Bᵐᵒᵖ c)) z
  rw [RingEquiv.apply_symm_apply, op_algebraMap_smul_blockLeftStandard b hb0] at h
  refine (congrArg (ofBlockLeftStandard b hb0) h).trans ?_
  rw [stratumCornerStandardEquiv_smul]
  exact (algebraMap_smul A c (SE z)).symm

/-! ### `Δ_ξ` is the standardization -/

variable (N : Type) [AddCommGroup N]
  [Module (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) N]

/-- The map `Ā_ξ ē_ξ ⊗_{E_ξ} N → N ⊗_B S^L_α`, `z ⊗ n ↦ [z] ⊗ n`. -/
def inductionToStandardization :
    Ind N φ →+ LeftStandardization Q Λ b rfl hα (ModuleVia (σ) N) :=
  Ind.liftAdd (fun z n => BalancedTensor.tmul (toBlockLeftStandard b hb0 (SE z)) (ModuleVia.of n))
    (fun z z' n => by rw [AddEquiv.map_add]; exact BalancedTensor.add_tmul _ _ _)
    (fun z n n' => BalancedTensor.tmul_add _ _ _)
    (fun z x n => by
      rw [stratumCornerStandardEquiv_op_smul, BalancedTensor.op_smul_tmul, ModuleVia.smul_of])

theorem inductionToStandardization_tmul (z : Corner φ) (n : N) :
    inductionToStandardization hQ b hb0 he N (Ind.tmul z n) =
      BalancedTensor.tmul (toBlockLeftStandard b hb0 (SE z)) (ModuleVia.of n) :=
  rfl

/-- The `k`-module structure on `Ā_ξ ē_ξ ⊗_{E_ξ} N` through `T^λ / I_ξ`. -/
abbrev inductionScalars : Module k (Ind N φ) := Module.compHom _ (algebraMap k R)

theorem inductionScalars_smul (c : k) (t : Ind N φ) :
    (inductionScalars b he N).toSMul.smul c t = q (algebraMap k A c) • t :=
  rfl

theorem ofBlockLeftStandard_add (v v' : BL) :
    ofBlockLeftStandard b hb0 (v + v') =
      ofBlockLeftStandard b hb0 v + ofBlockLeftStandard b hb0 v' :=
  rfl

theorem ofBlockLeftStandard_smul (c : k) (v : BL) :
    ofBlockLeftStandard b hb0 (c • v) = c • ofBlockLeftStandard b hb0 v :=
  rfl

/-- The bilinear map `S^L_α × N → Ā_ξ ē_ξ ⊗_{E_ξ} N`, `([z], n) ↦ z ⊗ n`. -/
def standardizationToInductionBil :
    letI := inductionScalars b he N
    BL →ₗ[k] (ModuleVia (σ) N) →ₗ[k] Ind N φ :=
  letI := inductionScalars b he N
  LinearMap.mk₂ k (fun v n => Ind.tmul ((SE).symm (ofBlockLeftStandard b hb0 v)) (ModuleVia.val n))
    (fun v v' n => by
      rw [ofBlockLeftStandard_add, AddEquiv.map_add]
      exact Ind.add_tmul _ _ _)
    (fun c v n => by
      rw [ofBlockLeftStandard_smul, ← algebraMap_smul A c (ofBlockLeftStandard b hb0 v),
        stratumCornerStandardEquiv_symm_smul, ← Ind.smul_tmul]
      exact (inductionScalars_smul b he N c _).symm)
    (fun v n n' => Ind.tmul_add _ _ _)
    (fun c v n => by
      rw [ModuleVia.val_scalar_smul, ← Ind.op_smul_tmul,
        op_stratumCornerBlockEquiv_symm_algebraMap_smul, ← Ind.smul_tmul]
      exact (inductionScalars_smul b he N c _).symm)

theorem standardizationToInductionBil_apply (v : BL) (n : ModuleVia (σ) N) :
    letI := inductionScalars b he N
    standardizationToInductionBil hQ b hb0 he N v n =
      Ind.tmul ((SE).symm (ofBlockLeftStandard b hb0 v)) (ModuleVia.val n) :=
  rfl

/-- The map `N ⊗_B S^L_α → Ā_ξ ē_ξ ⊗_{E_ξ} N`, `n ⊗ [z] ↦ z ⊗ n`. -/
def standardizationToInduction :
    LeftStandardization Q Λ b rfl hα (ModuleVia (σ) N) →+ Ind N φ :=
  letI := inductionScalars b he N
  (BalancedTensor.lift (standardizationToInductionBil hQ b hb0 he N) fun v a n => by
    rw [standardizationToInductionBil_apply, standardizationToInductionBil_apply,
      stratumCornerStandardEquiv_symm_op_smul, ModuleVia.val_smul,
      Ind.op_smul_tmul]).toAddMonoidHom

theorem standardizationToInduction_tmul (v : BL) (n : ModuleVia (σ) N) :
    standardizationToInduction hQ b hb0 he N (BalancedTensor.tmul v n) =
      Ind.tmul ((SE).symm (ofBlockLeftStandard b hb0 v)) (ModuleVia.val n) :=
  rfl

theorem standardizationToInduction_inductionToStandardization (t : Ind N φ) :
    standardizationToInduction hQ b hb0 he N (inductionToStandardization hQ b hb0 he N t) = t := by
  induction t using Ind.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul z n =>
    rw [inductionToStandardization_tmul, standardizationToInduction_tmul]
    exact congrArg₂ Ind.tmul ((SE).symm_apply_apply z) rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem inductionToStandardization_standardizationToInduction
    (t : LeftStandardization Q Λ b rfl hα (ModuleVia (σ) N)) :
    inductionToStandardization hQ b hb0 he N (standardizationToInduction hQ b hb0 he N t) = t := by
  induction t using BalancedTensor.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul v n =>
    rw [standardizationToInduction_tmul, inductionToStandardization_tmul]
    exact congrArg₂ BalancedTensor.tmul (congrArg (toBlockLeftStandard b hb0)
      ((SE).apply_symm_apply (ofBlockLeftStandard b hb0 v))) rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- **`Δ_ξ` is the standardization of Definition 5.4**: for blocks with `b_0 = 0`,
`Ā_ξ ē_ξ ⊗_{E_ξ} N ≅ N ⊗_B S^L_α` (Webster, arXiv:1309.3796v3, proof of Corollary 5.27). -/
def inductionStandardizationEquiv :
    Ind N φ ≃+ LeftStandardization Q Λ b rfl hα (ModuleVia (σ) N) :=
  AddEquiv.mk' ⟨inductionToStandardization hQ b hb0 he N, standardizationToInduction hQ b hb0 he N,
    standardizationToInduction_inductionToStandardization hQ b hb0 he N,
    inductionToStandardization_standardizationToInduction hQ b hb0 he N⟩
    (inductionToStandardization hQ b hb0 he N).map_add

theorem inductionStandardizationEquiv_apply (t : Ind N φ) :
    inductionStandardizationEquiv hQ b hb0 he N t = inductionToStandardization hQ b hb0 he N t :=
  rfl

variable {N} {N' : Type} [AddCommGroup N']
  [Module (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) N']

/-- The identification of `Δ_ξ` with the standardization is natural in `N`. -/
theorem inductionStandardizationEquiv_map (g : N →ₗ[E] N') (t : Ind N φ) :
    inductionStandardizationEquiv hQ b hb0 he N' (Ind.map g t) =
      standardizationHom Q Λ rfl hα (ModuleVia (σ) N) (ModuleVia (σ) N')
        (ModuleVia.map _ g) (inductionStandardizationEquiv hQ b hb0 he N t) := by
  rw [inductionStandardizationEquiv_apply, inductionStandardizationEquiv_apply]
  induction t using Ind.induction_on with
  | zero => simp only [map_zero]
  | tmul z n =>
    rw [Ind.map_tmul, inductionToStandardization_tmul, inductionToStandardization_tmul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-! ### Exactness -/

include hQ hb0 in
/-- **`Δ_ξ` preserves injections** (Webster, arXiv:1309.3796v3, Proposition 5.7, through
`inductionStandardizationEquiv`): induction along the corner of the stratum `ξ = blockRoot b`
of `T^λ` preserves injective maps, for blocks with `b_0 = 0`. -/
theorem stratumInduction_map_injective (g : N →ₗ[E] N') (hg : Function.Injective g) :
    Function.Injective (Ind.map g : Ind N φ →ₗ[R] Ind N' φ) :=
  (injective_iff_of_conj (Ind.map g : Ind N φ →ₗ[R] Ind N' φ)
    (standardizationHom Q Λ rfl hα _ _ (ModuleVia.map (stratumCornerBlockEquiv hQ b hb0 he) g))
    (inductionStandardizationEquiv hQ b hb0 he N).toEquiv
    (inductionStandardizationEquiv hQ b hb0 he N').toEquiv
    fun t => (inductionStandardizationEquiv_map hQ b hb0 he g t).symm).2
    (standardizationPreservesInjective Q hQ ℓ Λ b _ rfl hα hb0 _ _ _
      (ModuleVia.map_injective g hg))

include hQ hb0 in
/-- **`Δ_ξ` preserves monomorphisms**: induction along the corner of the stratum
`ξ = blockRoot b` of `T^λ`, for blocks with `b_0 = 0` (Webster, arXiv:1309.3796v3,
Proposition 5.7). -/
theorem preservesMonomorphisms_stratumInduction :
    (InductionAlong.functor.{0, 0} φ).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    rw [ModuleCat.mono_iff_injective] at hf ⊢
    exact stratumInduction_map_injective hQ b hb0 he f.hom hf

include hQ hb0 in
/-- **The standardization functor `Δ_ξ` is exact** (Losev–Webster, arXiv:1303.1336v3,
Definition 2.1, the field `preservesMono`, for Webster's `T^λ`, arXiv:1309.3796v3,
Corollary 5.27): the left adjoint `Δ_ξ` of `π_ξ` (`stratumQuotient_isLocalization`) preserves
monomorphisms, for the stratum `ξ = blockRoot b` of blocks with `b_0 = 0`. -/
theorem preservesMonomorphisms_stratumStandardization :
    (InductionAlong.functor.{0, 0} φ ⋙ (stratumEquivalence (loadingIdem Q Λ
      (ν := blockPrefix b (ℓ + 1))) loadingCount (blockRoot b)).functor).PreservesMonomorphisms :=
  have := preservesMonomorphisms_stratumInduction hQ b hb0 he
  inferInstance

end Categorification.TensorProductCategorification
