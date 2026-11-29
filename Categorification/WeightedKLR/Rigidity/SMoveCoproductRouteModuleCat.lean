/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.SMoveCoproductRoute
import Categorification.Algebra.DGDerivedTensorIsoIdModuleCat
import Categorification.Algebra.DGHomBimoduleAdjoint
import Categorification.Algebra.DGBarBimoduleKProjective

set_option backward.isDefEq.respectTransparency false

/-!
# The S-move from the regular module, on Mathlib's derived category

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22 (b), extension from the generator. The coevaluation functors are derived
tensor products `K_i = X_i ⊗ᴸ_A -` with dg `(S, A)`-bimodules `X_i` on dg-lean's derived
categories, and the quantum trace functor `T₂` is a right adjoint of `K₂`. The categorical
action of Theorem 4.31 (`Stendhal.blackPresCL`) and the uniqueness on `R^λ-pmod`
(`SingleRed.blackRegularVacuumRegularIso`) are on Mathlib's derived categories `D(Mod A)`; there
`S'` is the transport of the S-move `K₁ ⋙ T₂` along the comparison
`E = DG.DegreeZero.derivedComparison A` (`cS`).

* `sMoveIsoIdModuleCat`: under the route hypothesis `SMove.PreservesCoproductsSMove K₁ T₂`, an
  isomorphism `φ : S'(A) ≅ A` commuting with the right multiplications of `A` gives `S' ≅ 𝟭`.

The step "an isomorphism of `S(P_∅)` with `P_∅` compatible with `End(P_∅)` induces an
isomorphism of functors" is done by presenting `K₁ ⋙ T₂` as a derived tensor product: for a
bimodule resolution `π : P → X₂` with `P` K-projective over `S`, `K₁ ⋙ T₂` is
`HOM_S(P, X₁) ⊗ᴸ_A -` (`HomBimodule.isIso_homBimoduleComparison`, which uses the route
hypothesis), and a derived tensor functor fixing the regular module compatibly with the right
multiplications is the identity (`derivedTensorIsoIdOfRegularIsoModuleCat`).

The shift structures of the derived tensor functors are the Koszul-sign ones
(`dgDerivedTensorSignCommShift`).

* `sMoveIsoIdModuleCatOfField`: the same for `S` an algebra over a field and `X₂` concentrated
  in degree `0`, with the bar resolution `Bar(S, X₂) → X₂` (`BarBimodule.isKProjective_bar`) as
  `π` and with the shift structure of `T₂` induced by the adjunction
  (`Adjunction.rightAdjointCommShift`), so that no resolution or shift data is an input.
-/

noncomputable section

namespace Categorification.Stendhal.SMove

open CategoryTheory Limits DG DG.DerivedCategory DG.DegreeZero MulOpposite
open scoped DGModule.HOM.LeftAction Categorification.HomBimodule

attribute [local instance] dgDerivedTensorSignCommShift

variable {S A : Type} [Ring S] [Ring A] [DG.HasDerivedCategory.{0, 0} S]
  [DG.HasDerivedCategory.{0, 0} A] [_root_.HasDerivedCategory.{0} (ModuleCat.{0} A)]
  {X₁ X₂ P : Type} [AddCommGroup X₁] [DGAddCommGroup X₁] [Module S X₁] [Module Aᵐᵒᵖ X₁]
  [DGBimodule S A X₁] [AddCommGroup X₂] [DGAddCommGroup X₂] [Module S X₂] [Module Aᵐᵒᵖ X₂]
  [DGBimodule S A X₂] [AddCommGroup P] [DGAddCommGroup P] [Module S P] [Module Aᵐᵒᵖ P]
  [DGBimodule S A P]
  {T₂ : DG.DerivedCategory.{0} S ⥤ DG.DerivedCategory.{0} A}
  (adj : dgDerivedTensor.{0} S A X₂ ⊣ T₂) [T₂.CommShift ℤ] [adj.CommShift ℤ]
  {S' : _root_.DerivedCategory (ModuleCat.{0} A) ⥤ _root_.DerivedCategory (ModuleCat.{0} A)}
  (cS : (dgDerivedTensor.{0} S A X₁ ⋙ T₂) ⋙ derivedComparison A ≅ derivedComparison A ⋙ S')

/-- **The S-move is the identity on Mathlib's derived category** (Webster, arXiv:1309.3796v3,
proof of Proposition 7.22 (b), extension from the generator), under the route hypothesis
`PreservesCoproductsSMove K₁ T₂` (`hS`). Here `K_i = X_i ⊗ᴸ_A -`, `T₂` is right adjoint to `K₂`
(`adj`), and `S'` is the transport of `K₁ ⋙ T₂` (`cS`). The input `π` is a resolution of the dg
bimodule `X₂` (a quasi-isomorphism of dg bimodules, `hπ`, `hq`) by a dg bimodule `P`
K-projective over `S` (`hP`). If `φ : S'(A) ≅ A` commutes with the right multiplications of `A`
(`hφ`), then `S' ≅ 𝟭`. -/
def sMoveIsoIdModuleCat (π : P →ᵈᵍ[S] X₂) (hπ : ∀ (a : A) (p : P), π (op a • p) = op a • π p)
    (hq : π.IsQuasiIso) (hP : IsKProjective.{0} S P)
    (hS : PreservesCoproductsSMove (dgDerivedTensor.{0} S A X₁) T₂)
    (φ : S'.obj (regularSingle A) ≅ regularSingle A)
    (hφ : ∀ t : A, S'.map ((_root_.DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).map
        (moduleRightAct A t)) ≫ φ.hom =
      φ.hom ≫ (_root_.DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).map
        (moduleRightAct A t)) :
    S' ≅ 𝟭 _ :=
  have : NatTrans.CommShift (dgDerivedTensorIsoOfQuasiIso π hπ hq).hom ℤ :=
    dgDerivedTensorCoeffMap_commShift S A π hπ
  have := dgDerivedTensor_isTriangulated_sign S A X₂
  have := HomBimodule.isIso_homBimoduleComparison adj (dgDerivedTensorIsoOfQuasiIso π hπ hq) hP hS
  derivedTensorIsoIdOfRegularIsoModuleCat S'
    (Functor.isoWhiskerRight (asIso (HomBimodule.homBimoduleComparison X₁ adj
      (dgDerivedTensorIsoOfQuasiIso π hπ hq))) _ ≪≫ cS) φ hφ

section Field

variable {S A : Type} [Ring S] [Ring A] [DG.HasDerivedCategory.{0, 0} S]
  [DG.HasDerivedCategory.{0, 0} A] [_root_.HasDerivedCategory.{0} (ModuleCat.{0} A)]
  {X₁ X₂ : Type} [AddCommGroup X₁] [DGAddCommGroup X₁] [Module S X₁] [Module Aᵐᵒᵖ X₁]
  [DGBimodule S A X₁] [AddCommGroup X₂] [DGAddCommGroup X₂] [Module S X₂] [Module Aᵐᵒᵖ X₂]
  [DGBimodule S A X₂]
  {T₂ : DG.DerivedCategory.{0} S ⥤ DG.DerivedCategory.{0} A}
  (adj : dgDerivedTensor.{0} S A X₂ ⊣ T₂)
  {S' : _root_.DerivedCategory (ModuleCat.{0} A) ⥤ _root_.DerivedCategory (ModuleCat.{0} A)}
  (cS : (dgDerivedTensor.{0} S A X₁ ⋙ T₂) ⋙ derivedComparison A ≅ derivedComparison A ⋙ S')

/-- **The S-move is the identity on Mathlib's derived category, over a field** (Webster,
arXiv:1309.3796v3, proof of Proposition 7.22 (b), extension from the generator):
`sMoveIsoIdModuleCat` for `S` an algebra over a field `k` and a dg bimodule `X₂` concentrated in
degree `0` (`hX₂`), with the bar resolution `Bar(S, X₂) → X₂` and the shift structure on `T₂`
induced by the adjunction `adj`. The route hypothesis is `hS`
(`PreservesCoproductsSMove K₁ T₂`). -/
def sMoveIsoIdModuleCatOfField (k : Type) [Field k] [Algebra k S]
    (hX₂ : ∀ m : X₂, m ∈ grading 0)
    (hS : PreservesCoproductsSMove (dgDerivedTensor.{0} S A X₁) T₂)
    (φ : S'.obj (regularSingle A) ≅ regularSingle A)
    (hφ : ∀ t : A, S'.map ((_root_.DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).map
        (moduleRightAct A t)) ≫ φ.hom =
      φ.hom ≫ (_root_.DerivedCategory.singleFunctor (ModuleCat.{0} A) 0).map
        (moduleRightAct A t)) :
    S' ≅ 𝟭 _ :=
  letI := adj.rightAdjointCommShift ℤ
  haveI := adj.commShift_of_leftAdjoint ℤ
  sMoveIsoIdModuleCat adj cS (Bar.augmentation S X₂) (BarBimodule.augmentation_op_smul)
    (Bar.isQuasiIso_augmentation S X₂) (BarBimodule.isKProjective_bar k hX₂) hS φ hφ

end Field

end Categorification.Stendhal.SMove
