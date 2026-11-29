/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DegreewiseTensor
import Categorification.Algebra.ModuleCatLinear

/-!
# Linearity of the ordinary tensor product with a bimodule

For `k`-algebras `A`, `B` over a commutative ring `k` and an `(A, B)`-bimodule `M` on which the
two actions of `k` agree (`(algebraMap k A c) • m = m • (algebraMap k B c)`), the ordinary
functor `ordTensor A B M = M ⊗_B - : ModuleCat B ⥤ ModuleCat A` is `k`-linear, for the
`k`-linear structures of `ModuleCat` by restriction of scalars (`ordTensor_linear`).

This is the linearity of the coevaluation functor `𝕂 = - ⊗ K^{λ⁺}_λ` of B. Webster, *Knot
invariants and higher representation theory*, arXiv:1309.3796v3, Definition 7.18, needed to
regard it as a `1`-morphism of `k`-linear categories in the proof of Proposition 7.22.

## Main results

* `Categorification.ordTensor_linear`.
-/

open CategoryTheory DG DG.DegreeZero MulOpposite

universe u

namespace Categorification

variable {k : Type*} [CommRing k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {M : Type u} [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- **`M ⊗_B -` is `k`-linear** when the two actions of `k` on `M` agree. -/
theorem ordTensor_linear
    (hM : ∀ (c : k) (m : M), (op (algebraMap k B c) • m : M) = algebraMap k A c • m) :
    (ordTensor A B M).Linear k where
  map_smul {N N'} g c := ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (TensorProductOver.addHom_ext fun m n => by
      change TensorProductOver.tmul B m (algebraMap k B c • g.hom n : InDegreeZero N') =
        algebraMap k A c • TensorProductOver.tmul B m (g.hom n : InDegreeZero N')
      rw [TensorProductOver.smul_tmul, ← TensorProductOver.op_smul_tmul]
      exact congrArg (fun m' => TensorProductOver.tmul B m' (g.hom n : InDegreeZero N'))
        (hM c m)))

end Categorification
