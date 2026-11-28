/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.GradedCutStandardization
import Categorification.KLR.IndLastStrandQuot

/-!
# Graded partial standardization with three blocks

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §5.1 (the
partial standardization functors after Definition 5.4) and §7.3 (Lemma 7.19, proof of
Proposition 7.20): the partial standardization `𝕊_+ = 𝕊^{λ_1…λ_a; μ μ*; λ_{a+3}…}` of `λ⁺`,
here for three blocks `λ_1…λ_a; λ_{a+1}…λ_{a+m}; λ_{a+m+1}…λ_{a+m+b}` with any number `m` of
red strands in the middle block (`m = 2` for the pair `(μ, μ*)`), on finite graded modules.

As in the ungraded description of `S_+` (`CupCap.plusStandardFunctorIso`: the standardization
at the inner cut with the first block carried along, then the standardization at the outer
cut), `𝕊(X ⊠ L ⊠ Y)` is the graded cut standardization `𝕊^{A; BC}(X ⊠ 𝕊^{B; C}(L ⊠ Y))`
(`blocksStandardGFin`). Its graded character at an ordered loading is the outer shuffle sum
whose middle factor is the character of `𝕊^{B; C}(L ⊠ Y)` at the projected loading
(`gdimPoly_blocksStandardGFin`), and the latter is again a shuffle sum at every ordered
loading (`gdimPoly_cutStandardization_extTensor_mk`). The gradings of the three blocks are
the restrictions of the grading `G` of all strands.

## Main definitions

* `Stendhal.blocksStandardGFin`.

## Main results

* `Stendhal.gdimPoly_cutStandardization_extTensor_mk`: the shuffle formula of
  `gdimPoly_cutStandardization_extTensor` at an arbitrary ordered loading of the total weight.
* `Stendhal.cutSuffixProjection_e_map_ordered`: the projection of a loading to the second block.
* `Stendhal.gdimPoly_blocksStandardGFin`.
-/

noncomputable section
namespace Categorification.Stendhal
open KLR KLRAlgebra Categorification.Graded DirectSum
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe w
variable {I : Type} [DecidableEq I] {k : Type w} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hsym : KLRSymm Q)

section Cut

variable {a r : ℕ} (Λ : Fin (a + r) → I →₀ ℕ) (G : GradingDatum (stendhalQ Q Λ))
  (θ β : Multiset I)
local notation "H" => cutInputWeights_add (a := a) (r := r) θ β

/-- **Graded character of `𝕊(X ⊠ Y)` at any ordered loading** `t` of the total weight: the sum
over the shuffles of the transported loading `t` of the products of the characters of `X` and
`Y` (`gdimPoly_cutStandardization_extTensor`). -/
theorem gdimPoly_cutStandardization_extTensor_mk
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ G) θ))
    (Y : GFin (tensorProductGrade (cutSuffixGrading Λ G) β))
    (t : Seq (stendhalWeight (a + r) (θ + β))) (ho : IsRedOrdered t) :
    gdimPoly (idem (cutStandardGFin Λ G θ β hsym (X.extTensor Y)).grading
      (TensorProductAlgebra.mk Q Λ (θ + β) (StendhalAlgebra.e t ho))) =
      ∑ u : ShuffleOf _ _ (Seq.cast (H).symm t),
        LaurentPolynomial.T (G.indShuffleDegree u.1 (Seq.cast (H).symm t)) *
        (gdimPoly (idem X.grading (cutPrefixProjection Q Λ θ (e u.split.1))) *
          gdimPoly (idem Y.grading (cutSuffixProjection Q Λ β (e u.split.2)))) := by
  obtain ⟨s, rfl⟩ : ∃ s, Seq.cast (H) s = t := ⟨_, Seq.cast_cast_symm (H) t⟩
  rw [Seq.cast_symm_cast]
  exact gdimPoly_cutStandardization_extTensor Λ G θ β hsym X Y s
    ((isRedOrdered_cast_iff (H) s).mp ho)

/-- The projection of a loading of the second block of a cut: the idempotent of the
transported loading if it is red-ordered, zero otherwise. -/
theorem cutSuffixProjection_e_map_ordered (t : Seq (stendhalWeight r β)) (ho : IsRedOrdered t) :
    cutSuffixProjection Q Λ β (e (Seq.map (Sum.map (id : I → I) (Fin.natAdd a)) t)) =
      TensorProductAlgebra.mk Q (Λ ∘ Fin.natAdd a) β (StendhalAlgebra.e t ho) :=
  redSubfamilyProjection_e Q Λ (Fin.natAdd a) (Fin.natAdd_injective r a) β t ho

end Cut

section Blocks

variable {a m b : ℕ} (Λ : Fin (a + (m + b)) → I →₀ ℕ) (G : GradingDatum (stendhalQ Q Λ))
  (θ β γ : Multiset I)

/-- **The graded partial standardization with three blocks** `λ_1…λ_a; λ_{a+1}…λ_{a+m};
λ_{a+m+1}…λ_{a+m+b}` (Webster, arXiv:1309.3796v3, §5.1; for `m = 2` the functor `𝕊_+` of
§7.3): for finite graded modules `X`, `L`, `Y` over the algebras of the three blocks (with the
restricted gradings), the cut standardization of `X ⊠ 𝕊(L ⊠ Y)`. -/
def blocksStandardGFin (X : GFin (tensorProductGrade (cutPrefixGrading Λ G) θ))
    (L : GFin (tensorProductGrade
      (cutPrefixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ G)) β))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ G)) γ)) :
    GFin (tensorProductGrade G (θ + (β + γ))) :=
  cutStandardGFin Λ G θ (β + γ) hsym (X.extTensor
    (cutStandardGFin (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ G) β γ hsym (L.extTensor Y)))

local notation "H" => cutInputWeights_add (a := a) (r := m + b) θ (β + γ)

/-- **Graded character of the three-block standardization**: at an ordered loading `s`, the
sum over the outer shuffles `u` of the products of the character of `X` at the first split
loading and of the character of `𝕊(L ⊠ Y)` at the second, with the affine shuffle degrees.
At an ordered second loading the latter is the inner shuffle sum
(`cutSuffixProjection_e_map_ordered`, `gdimPoly_cutStandardization_extTensor_mk`); at an
unordered one the projection vanishes (`redSubfamilyProjection_e_unordered`). -/
theorem gdimPoly_blocksStandardGFin
    (X : GFin (tensorProductGrade (cutPrefixGrading Λ G) θ))
    (L : GFin (tensorProductGrade
      (cutPrefixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ G)) β))
    (Y : GFin (tensorProductGrade
      (cutSuffixGrading (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ G)) γ))
    (t : Seq (stendhalWeight (a + (m + b)) (θ + (β + γ)))) (ho : IsRedOrdered t) :
    gdimPoly (idem (blocksStandardGFin hsym Λ G θ β γ X L Y).grading
      (TensorProductAlgebra.mk Q Λ (θ + (β + γ)) (StendhalAlgebra.e t ho))) =
      ∑ u : ShuffleOf _ _ (Seq.cast (H).symm t),
        LaurentPolynomial.T (G.indShuffleDegree u.1 (Seq.cast (H).symm t)) *
        (gdimPoly (idem X.grading (cutPrefixProjection Q Λ θ (e u.split.1))) *
          gdimPoly (idem (cutStandardGFin (Λ ∘ Fin.natAdd a) (cutSuffixGrading Λ G) β γ hsym
            (L.extTensor Y)).grading (cutSuffixProjection Q Λ (β + γ) (e u.split.2)))) :=
  gdimPoly_cutStandardization_extTensor_mk hsym Λ G θ (β + γ) X _ t ho

end Blocks

end Categorification.Stendhal
