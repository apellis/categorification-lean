/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.DerivedTensorDualAdjunction
import Categorification.Algebra.DerivedTensorDegreeZero

/-!
# The right adjoint of tensoring with a dual module

Let `X` be a `(B, A)`-bimodule which is finitely generated and projective as a right
`A`-module, and `N` an `(A, B)`-bimodule isomorphic to its dual `X^∨ = Hom_{Aᵐᵒᵖ}(X, A)`. Then
every right adjoint of the derived tensor product `N ⊗ᴸ_B - : D(B) ⥤ D(A)` is isomorphic to the
derived tensor product `X ⊗ᴸ_A -` (`Categorification.rightAdjointIsoDerivedTensorOfDual`). That
is, `RHom_A(N, -) ≅ N^∨ ⊗ᴸ_A -` for `N ≅ X^∨` finitely generated projective as a left
`A`-module (then `X ≅ N^∨`): the right adjoint of tensoring with a finitely generated projective
module is tensoring with its dual.

This is the identification of `RHom(K, -)` with a derived tensor product for the quantum trace
of B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Definition 7.18, when the bimodule is projective on the relevant side; it is the uniqueness of
adjoints applied to `Categorification.derivedTensorDualAdjunction`.
-/

noncomputable section

namespace Categorification

open CategoryTheory DG MulOpposite
open scoped DG.DegreeZero

universe w u

variable {A B : Type u} [Ring A] [Ring B] {N N' : Type u} [AddCommGroup N] [Module A N]
  [Module Bᵐᵒᵖ N] [AddCommGroup N'] [Module A N'] [Module Bᵐᵒᵖ N']

/-- A linear isomorphism of bimodules in degree `0`, as an isomorphism of dg modules. -/
def inDegreeZeroDGEquiv (e : N ≃ₗ[A] N') : InDegreeZero N ≃ᵈᵍ[A] InDegreeZero N' :=
  DGModuleEquiv.ofDegreeZero
    { toFun := fun x => (e (show N from x) : N')
      invFun := fun y => (e.symm (show N' from y) : N)
      left_inv := fun x => e.symm_apply_apply (show N from x)
      right_inv := fun y => e.apply_symm_apply (show N' from y)
      map_add' := fun x y => e.map_add (show N from x) (show N from y)
      map_smul' := fun a x => e.map_smul a (show N from x) }
    (fun hx hn => by
      rcases (InDegreeZero.mem_grading_iff _).mp hx with h | h
      · exact absurd h hn
      · exact h)
    (fun x => InDegreeZero.d_apply _ x)
    (fun _ => (InDegreeZero.mem_grading_iff _).mpr (Or.inl rfl))
    (fun y => InDegreeZero.d_apply _ y)

variable [SMulCommClass A Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N']
  [DG.HasDerivedCategory.{w, u} A] [DG.HasDerivedCategory.{w, u} B]

/-- **Derived tensor products with isomorphic bimodules are isomorphic** (ordinary bimodules,
regarded in degree `0`). -/
def derivedTensorIsoOfLinearEquiv (e : N ≃ₗ[A] N')
    (he : ∀ (b : B) (x : N), e (op b • x) = op b • e x) :
    derivedTensor.{w} A B N ≅ derivedTensor.{w} A B N' :=
  dgDerivedTensorIsoOfEquiv (inDegreeZeroDGEquiv e) fun b x => he b (show N from x)

variable (X : Type u) [AddCommGroup X] [Module B X] [Module Aᵐᵒᵖ X] [SMulCommClass B Aᵐᵒᵖ X]
  [Module.Projective Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X]
  [CatModule.HasDerivedCategory.{w, u} (SingleObj A)]
  [CatModule.HasDerivedCategory.{w, u} (SingleObj B)]

/-- **The right adjoint of tensoring with a dual is tensoring with the predual**: for a
`(B, A)`-bimodule `X` finitely generated and projective as a right `A`-module and an
isomorphism of bimodules `e : X^∨ ≅ N` (`X^∨ = RightDualModule A X`), every right adjoint `G` of
`N ⊗ᴸ_B -` is isomorphic to `X ⊗ᴸ_A -`. -/
def rightAdjointIsoDerivedTensorOfDual (e : RightDualModule A X ≃ₗ[A] N)
    (he : ∀ (b : B) (x : RightDualModule A X), e (op b • x) = op b • e x)
    {G : DG.DerivedCategory.{w, u} A ⥤ DG.DerivedCategory.{w, u} B}
    (adj : derivedTensor.{w} A B N ⊣ G) :
    G ≅ derivedTensor.{w} B A X :=
  (adj.ofNatIsoLeft (derivedTensorIsoOfLinearEquiv e he).symm).rightAdjointUniq
    (derivedTensorDualAdjunction.{w} B A X)

end Categorification
