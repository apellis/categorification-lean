/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.LabelTwoSimpleThirdTor
import Categorification.WeightedKLR.RedStrands.LabelTwoMiddleSupportedResolution

/-!
# Third Tor of the reflected label-two exterior cokernel

Webster, arXiv:1309.3796v3, §8.2, proof of Proposition 8.4, pp. 84–85.
The calculated pair consists of the exterior cokernel and its horizontal diagram reflection.
Comparing this group to the degree-three term of the printed decomposition requires identifying
the two factors with the cup and cap modules used there.
-/

namespace Categorification.Stendhal.LabelTwo

open CategoryTheory CategoryTheory.Limits DG DG.DerivedCategory
open scoped DG.DegreeZero

noncomputable section

universe w
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable (k : Type) [Field k] [NeZero (2 : k)] [HasDerivedCategory.{w,0} k]
  [HasDerivedCategory.{w,0} (TensorProductAlgebra k (parameter k)
    (fun (_ : Fin 2) => Finsupp.single () 2) (Multiset.replicate 2 ()))]

local notation "T" => TensorProductAlgebra k (parameter k) weights (({()} : Multiset Unit) + {()})
local notation "TRaw" => TensorProductAlgebra k (parameter k)
  (fun (_ : Fin 2) => Finsupp.single () 2) (Multiset.replicate 2 ())
local notation "L" => labelTwoExteriorCokernel (parameter k)

local instance thirdTorStandardNormalizedDerived : HasDerivedCategory.{w,0} T :=
  inferInstanceAs (HasDerivedCategory.{w,0} TRaw)

/-- The third ambient Tor of the exterior cokernel with its reflection vanishes when two is invertible. -/
theorem labelTwoSimpleAmbientTorThree_isZero :
    IsZero (reflectedAmbientHomology k L L (-3)) :=
  labelTwoSimpleTorThree_isZero_of_middleAcyclic k (middleAmbientAcyclic k (-1) (by decide))

end
end Categorification.Stendhal.LabelTwo
