/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlackRouqPresCL
import Categorification.TwoRep.RouqPresCLStrongTrans

/-!
# Strongly equivariant endofunctors of Webster's derived action from generator data

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.22: a functor on the weight spaces of `D(T^λ)` commuting with the derived
induction and restriction functors `F_i`, `E_i`, compatibly with the dots, crossings, cups and
caps, is strongly equivariant for the derived action of `Ũ` (Theorem 4.31).

* `Stendhal.blackPresCLStrongTrans`: from generator data `D` (components at every weight and
  isomorphisms `E_i ∘ D ≅ D ∘ E_i`, `F_i ∘ D ≅ D ∘ F_i`) with the eight generator
  compatibilities `hD` (`RouqFamily.RouqTransData.Compat`), an endomorphism of the
  pseudofunctor `blackPresCL` (a strong transformation).
-/

namespace Categorification.Stendhal

open CategoryTheory KLR TwoRep QuantumGroup KL3.Diagram CyclotomicAction DoubleDiagram
  StringDiagrams
open scoped Classical

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u w w₂ u₁

noncomputable section

variable {I : Type u} {k : Type u} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {hQ : IsRouquierQ C Q}
  {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C) (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 :
      I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom)
  [∀ β : Multiset I,
    _root_.HasDerivedCategory.{w₂} (ModuleCat.{u} (TensorProductAlgebra k Q Λ β)ᵐᵒᵖ)]
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))
  (hsym : KLRSymm Q)

/-- **A strongly equivariant endofunctor of Webster's derived action from generator data**
(Webster, arXiv:1309.3796v3, proof of Proposition 7.22; Theorem 4.31): components `D.app` on
the weight spaces, isomorphisms comparing them with the derived `E_i`, `F_i` (`D.isoE`,
`D.isoF`), compatible with the dots, crossings, cups and caps (`hD`), give a strong
transformation `blackPresCL ⟶ blackPresCL`. -/
def blackPresCLStrongTrans
    (D : RouqFamily.RouqTransData (blackRouqFamily hP hwf hsym hΛ₀)
      (blackRouqFamily hP hwf hsym hΛ₀))
    (hD : D.Compat (rouquierScalars hQ hsym)) :
    Pseudofunctor.StrongTrans (blackPresCL hP hwf hΛ₀ hsym) (blackPresCL hP hwf hΛ₀ hsym) :=
  RouqFamily.presCLStrongTrans _ (blackRouqFamily_brundanUpKLR hP hwf hΛ₀ hsym)
    (blackRouqFamily_mixedInversion_of hP hwf hΛ₀ (blackModuleMixedInversion hP hwf hsym))
    (blackRouqFamily_brundanUpKLR hP hwf hΛ₀ hsym)
    (blackRouqFamily_mixedInversion_of hP hwf hΛ₀ (blackModuleMixedInversion hP hwf hsym))
    (fun _ => rfl) (kkScalars_s_eq_zero C hsym _ hQ.homogeneous) D hD.genNat

@[simp] theorem blackPresCLStrongTrans_app
    (D : RouqFamily.RouqTransData (blackRouqFamily hP hwf hsym hΛ₀)
      (blackRouqFamily hP hwf hsym hΛ₀))
    (hD : D.Compat (rouquierScalars hQ hsym))
    (a : RevBicat (CL.presCL RD k (rouquierScalars hQ hsym)).Bicat) :
    (blackPresCLStrongTrans hP hwf hΛ₀ hsym D hD).app a = D.app a.as.region := rfl

end

end Categorification.Stendhal
