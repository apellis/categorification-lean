/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.SingleRedBlackVacuumSMove
import Categorification.WeightedKLR.RedStrands.BlackPresCLStrongTrans

/-!
# Proposition 7.22 (b), one red strand, with the S-move given by generator data

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22, step (b). `SingleRed.blackRegularVacuumSMoveIsoIdOfField` takes the S-move as a
strong transformation `σ` of `blackPresCL`. Here `σ` is built from generator data
(`Stendhal.blackPresCLStrongTrans`): functors `D.app μ` on the weight spaces, isomorphisms
comparing them with the derived `E_i`, `F_i`, and the compatibilities `hD` with dots,
crossings, cups and caps (`RouqFamily.RouqTransData.Compat`). The inputs `eσ`, `hσ` then concern
the components `D.app` directly.

## Main definitions

* `SingleRed.blackRegularVacuumSMoveIsoIdOfFieldOfCompat`.
-/

open CategoryTheory CategoryTheory.Limits MulOpposite

noncomputable section

namespace Categorification.Stendhal.SingleRed

open KLR KLRAlgebra TwoRep QuantumGroup KL3.Diagram CyclotomicAction DoubleDiagram StringDiagrams
open scoped Classical
open Pseudofunctor.StrongTrans
open DG.DegreeZero
open scoped DG.DegreeZero

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification
attribute [local instance] dgDerivedTensorSignCommShift

universe w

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
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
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

variable [DG.HasDerivedCategory.{0, 0} Tᵐᵒᵖ] (S' : 𝒟 ⥤ 𝒟) [S'.Additive]
  {U : Type} [Ring U] [DG.HasDerivedCategory.{0, 0} U]
  {N₁ N₂ : Type} [AddCommGroup N₁] [DG.DGAddCommGroup N₁] [Module U N₁]
  [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₁] [DG.DGBimodule U Tᵐᵒᵖ N₁] [AddCommGroup N₂] [DG.DGAddCommGroup N₂]
  [Module U N₂] [Module (Tᵐᵒᵖ)ᵐᵒᵖ N₂] [DG.DGBimodule U Tᵐᵒᵖ N₂]
  {T₂ : DG.DerivedCategory.{0} U ⥤ DG.DerivedCategory.{0} Tᵐᵒᵖ}
  (adj : dgDerivedTensor.{0} U Tᵐᵒᵖ N₂ ⊣ T₂)
  (cS : (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁ ⋙ T₂) ⋙ derivedComparison Tᵐᵒᵖ ≅
    derivedComparison Tᵐᵒᵖ ⋙ S')

/-- **Webster, arXiv:1309.3796v3, Proposition 7.22 (b), one red strand, with the vacuum
`T^λ_∅`, under coproduct preservation, over a field, with the S-move given by generator data**
(intermediate statement): `blackRegularVacuumSMoveIsoIdOfField` with `σ` the strong
transformation `blackPresCLStrongTrans D hD` built from functors `D.app` on the weight spaces,
isomorphisms comparing them with the derived `E_i`, `F_i`, and the compatibilities `hD` with the
dots, crossings, cups and caps. The remaining inputs are `D, hD` (the S-move `T ∘ K` and its
commutation with the generators, built elsewhere), `eσ` (`D` fixes `T^λ_∅`), `hσ` (`D` acts on
the block `ν` by `S'`), `hgen`, `cS`, the route hypothesis `hS`
(`SMove.PreservesCoproductsSMove K₁ T₂`) and the route hypothesis `hΛ₀` of
`blackRouqFamily`. -/
def blackRegularVacuumSMoveIsoIdOfFieldOfCompat [Algebra k U]
    (hN₂ : ∀ m : N₂, m ∈ DG.grading 0)
    (hS : SMove.PreservesCoproductsSMove (dgDerivedTensor.{0} U Tᵐᵒᵖ N₁) T₂)
    (D : RouqFamily.RouqTransData (blackRouqFamily hP hwf hsym hΛ₀)
      (blackRouqFamily hP hwf hsym hΛ₀))
    (hD : D.Compat (rouquierScalars hQ hsym))
    (eσ : (D.app (vacRegion hQ RD Λ₀).as.region).obj.obj (blackRegularVacuum Q Λ RD Λ₀) ≅
      blackRegularVacuum Q Λ RD Λ₀)
    (hσ : (D.app (𝒸).as.region).obj ⋙ blackBlockEval hP hwf hΛ₀ hsym 𝒸 ⟨ν, rfl⟩ ≅
      blackBlockEval hP hwf hΛ₀ hsym 𝒸 ⟨ν, rfl⟩ ⋙ S')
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
  blackRegularVacuumSMoveIsoIdOfField hP hwf hΛ₀ hsym S' adj cS hN₂ hS
    (blackPresCLStrongTrans hP hwf hΛ₀ hsym D hD) eσ hσ hgen

end Categorification.Stendhal.SingleRed
