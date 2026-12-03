/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.TensorRepresentedFunctor
import Categorification.WeightedKLR.Rigidity.CupCapTraceSpectatorDual

/-!
# The exterior spectator coefficient after standardization

For the trace proof of Webster, arXiv:1309.3796v3, §7.3, Lemma 7.19, the grouped
spectator object over the three-block algebra is the exterior product of the
three field duals. Standardizing it gives the Ext coefficient
`S₊ ⊗_E Hom_k(E,k)`. The isomorphism is over the output algebra.
-/

noncomputable section

namespace Categorification.TensorRepresented

open CategoryTheory
open scoped TensorProduct

variable {k A B C T : Type} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [Ring T]
  [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]

local notation "E" => A ⊗[k] (B ⊗[k] C)
local notation "M" => MidSpect (k := k) (ExtTensor k (RightDual k A) (RightDual k C)) (RightDual k B)

/-- For the three-block standardization in Webster v3, Lemma 7.19, apply this to
`kappaSpFunctor`. The bimodule of that functor is `KappaSp`, and the right side of the
comparison is the coefficient in `traceCutTorVanishesOffZero_of_subsingleton_ext`. -/
def midSpectRegularDualCoefficientIso
    (F : ModuleCat.{0} E ⥤ ModuleCat.{0} T) [F.Additive] (hF : IsTensorRepresented F) :
    F.obj (ModuleCat.of E M) ≅
      ModuleCat.of T (DG.TensorProductOver E (Bimod F) (RightDual k E)) :=
  F.mapIso (midSpectRegularDualEquiv (k := k) (A := A) (B := B) (C := C)).toModuleIso ≪≫
    (ewEquiv F hF (ModuleCat.of E (RightDual k E))).symm.toModuleIso

end Categorification.TensorRepresented
