/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.PowerCornerInduction
import Categorification.Algebra.InductionAlongRes

/-!
# The copy-sorted corner and restriction

Webster, arXiv:1309.3796v3, Corollary 5.27: under the Morita equivalences
`⊗_l R^{Λ_l}(μ_l)-mod ≌ R^Λ(assemble μ)-mod` (`copySortedEquivalence`), cyclotomic restriction
`E_{(j,i)}` of `g^{⊕n}` corresponds to restriction along the last-strand inclusion of colour `i`
in the factor `j` (`copySortedRestrictionIso`). This is the right adjoint form of
`copySortedInductionIso`: the right adjoints of the two composites of `copySortedInductionIso`
agree (`Adjunction.rightAdjointUniq`), and the unit and counit of the Morita equivalences are
isomorphisms.
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup QuantumGroup.UDot KLR KLR.CycKLR KLR.CyclotomicAction CategoryTheory

universe u w

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}

/-- The right adjoints of the two composites of `copySortedInductionIso`:
`E_{(j,i)}` followed by restriction to the copy-sorted corner of `μ` is restriction to the
copy-sorted corner of `μ'` followed by restriction along `copyInd`. -/
noncomputable def copySortedRestrictionCompIso (hP : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I) (hj : {i} + μ j = μ' j)
    (hl : ∀ l, l ≠ j → μ l = μ' l) :
    res.{u, u, w} (powerQ Q n) (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (j, i)
        (single_add_assemble hj hl) ⋙ (copySortedEquivalence.{u, w} hP Λ μ).inverse ≅
      (copySortedEquivalence.{u, w} hP Λ μ').inverse ⋙
        InductionAlong.resFunctor.{u, w}
          ((copyInd Λ μ μ' j i hj hl : CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ') :
            CopyTensor Q Λ μ →ₙ+* CopyTensor Q Λ μ') :=
  Adjunction.rightAdjointUniq
    (((copySortedEquivalence.{u, w} hP Λ μ).toAdjunction.comp
        (indResAdj.{u, u, w} (powerQ Q n)
          (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (j, i)
          (single_add_assemble hj hl))).ofNatIsoLeft
      (copySortedInductionIso.{u, w} hP Λ μ μ' j i hj hl))
    ((InductionAlong.adjunction.{u, w}
        ((copyInd Λ μ μ' j i hj hl : CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ') :
          CopyTensor Q Λ μ →ₙ+* CopyTensor Q Λ μ')).comp
      (copySortedEquivalence.{u, w} hP Λ μ').toAdjunction)

/-- **Webster, arXiv:1309.3796v3, Corollary 5.27: `g^{⊕n}` acts factorwise, restriction.**
Under the Morita equivalences `⊗_l R^{Λ_l}(μ_l)-mod ≌ R^Λ(assemble μ)-mod`
(`copySortedEquivalence`), cyclotomic restriction `E_{(j,i)}` of `g^{⊕n}` corresponds to
restriction along the last-strand inclusion of colour `i` in the factor `j` (`copyInd`); over a
field, for Rouquier parameters `Q` and cyclotomic polynomials `X^{Λ_j(i)}`. -/
noncomputable def copySortedRestrictionIso (hP : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    (μ μ' : Fin n → Multiset I) (j : Fin n) (i : I) (hj : {i} + μ j = μ' j)
    (hl : ∀ l, l ≠ j → μ l = μ' l) (N : ModuleCat.{max u w} (CopyTensor Q Λ μ')) :
    (res.{u, u, w} (powerQ Q n) (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (j, i)
        (single_add_assemble hj hl)).obj ((copySortedEquivalence.{u, w} hP Λ μ').functor.obj N) ≅
      (copySortedEquivalence.{u, w} hP Λ μ).functor.obj
        ((InductionAlong.resFunctor.{u, w}
          ((copyInd Λ μ μ' j i hj hl : CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ') :
            CopyTensor Q Λ μ →ₙ+* CopyTensor Q Λ μ')).obj N) :=
  ((copySortedEquivalence.{u, w} hP Λ μ).counitIso.app _).symm ≪≫
    (copySortedEquivalence.{u, w} hP Λ μ).functor.mapIso
      ((copySortedRestrictionCompIso.{u, w} hP Λ μ μ' j i hj hl).app _ ≪≫
        (InductionAlong.resFunctor.{u, w}
          ((copyInd Λ μ μ' j i hj hl : CopyTensor Q Λ μ →ₙₐ[k] CopyTensor Q Λ μ') :
            CopyTensor Q Λ μ →ₙ+* CopyTensor Q Λ μ')).mapIso
          ((copySortedEquivalence.{u, w} hP Λ μ').unitIso.app N).symm)

end Categorification.TensorProductCategorification
