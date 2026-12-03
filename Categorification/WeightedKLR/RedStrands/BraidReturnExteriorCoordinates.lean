/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BraidReturnStagedCoordinates
import Categorification.WeightedKLR.RedStrands.BraidedStandardDerived
import Categorification.WeightedKLR.RedStrands.AdjacentBlockRow
import Categorification.WeightedKLR.RedStrands.BlockDiagramProduct

/-!
# Exterior projectors for a right-entry return pass

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19. For the short pass from the
right, with a one-red head and a two-red window, the exterior loading is the
split loading reached by the staged outer shuffle. Transporting its two
ordinary diagram projectors through the ordered corners gives the loading
projectors acting on that staged coordinate.
-/

noncomputable section
namespace Categorification.Stendhal
open KLR KLRAlgebra TypeA Equiv BraidedStendhalAlgebra
open scoped TensorProduct

section Corner

variable {I : Type} [DecidableEq I] {k : Type*} [CommRing k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {ν : Multiset I}
  {ρ : Perm (Fin (stendhalWeight ℓ ν).card) → List ℕ}
  (hρ : IsReducedChoice ρ) (hQ : KLRSymm Q)

/-- The ordered corner sends an ordinary return loading projector to the corresponding
tensor-product-algebra projector. -/
theorem violCornerEquiv_loadingIdem {s : Seq (stendhalWeight ℓ ν)}
    (hs : redWord s = List.finRange ℓ) :
    violCornerEquiv hρ hQ (violLoadingIdem (Q := Q) (Λ := Λ) hs) =
      TensorProductAlgebra.mk Q Λ ν (StendhalAlgebra.e s ((redWord_eq_finRange_iff s).1 hs)) := by
  have he : violLoadingIdem (Q := Q) (Λ := Λ) hs =
      violCornerHom k Q Λ ν (cornerMk (ofKLR k Q Λ ν (e s))) := by
    apply Subtype.ext
    rw [violCornerHom_val, cornerMk_e_val hs]
    rfl
  rw [he, violCornerEquiv_violCornerHom, identityCornerHom_e hs]

end Corner

section Cut

variable {I : Type} [DecidableEq I] {k : Type*} [CommRing k] {a r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + r) → I →₀ ℕ) (θ β : Multiset I)
  {ρa : Perm (Fin (stendhalWeight a θ).card) → List ℕ}
  {ρr : Perm (Fin (stendhalWeight r β).card) → List ℕ}
  (hρa : IsReducedChoice ρa) (hρr : IsReducedChoice ρr) (hQ : KLRSymm Q)

local notation "cL" => Sum.map (id : I → I) (Fin.castAdd r)
local notation "cR" => Sum.map (id : I → I) (Fin.natAdd a)
local notation "ΛL" => Λ ∘ Fin.castAdd r
local notation "ΛR" => Λ ∘ Fin.natAdd a

/-- At a split ordered loading, the exterior return projectors give the staged cut projector
after transport through the two ordered corner identifications. -/
theorem cutInputMap_loadingIdem_from_orderedCorners
    {p : Seq (stendhalWeight a θ)} {q : Seq (stendhalWeight r β)}
    (hp : redWord p = List.finRange a) (hq : redWord q = List.finRange r) :
    cutInputMap Q Λ θ β (e (Seq.map cL p) ⊗ₜ[k] e (Seq.map cR q)) =
      violCornerEquiv hρa hQ (violLoadingIdem (Q := Q) (Λ := ΛL) hp) ⊗ₜ[k]
        violCornerEquiv hρr hQ (violLoadingIdem (Q := Q) (Λ := ΛR) hq) := by
  have hp' := redSubfamilyProjection_e Q Λ (Fin.castAdd r) (Fin.castAdd_injective a r) θ p
    ((redWord_eq_finRange_iff p).1 hp)
  have hq' := redSubfamilyProjection_e Q Λ (Fin.natAdd a) (Fin.natAdd_injective r a) β q
    ((redWord_eq_finRange_iff q).1 hq)
  rw [cutInputMap, Algebra.TensorProduct.map_tmul, violCornerEquiv_loadingIdem hρa hQ hp,
    violCornerEquiv_loadingIdem hρr hQ hq]
  exact congrArg₂ (fun p' q' => p' ⊗ₜ[k] q') hp' hq'

end Cut

section Cut

open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + r) → I →₀ ℕ) (θ β : Multiset I)

local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)

variable (N : Type*) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

local notation "U" => CutInput Q Λ θ β N

/-- The factor algebra acts on the ordered cut input through its given module structure. -/
def cutInputFactorAct (d : cutFactorAlgebra Q Λ θ β) (n : U) : U :=
  d • (show N from n)

omit [Module k N] [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
private theorem cutSplitLoadingAct_factor (p : Seq α) (q : Seq δ) (n : U) :
    cutSplitLoadingAct Q Λ θ β N p q n =
      cutInputFactorAct Q Λ θ β N (cutInputMap Q Λ θ β (e p ⊗ₜ[k] e q)) n := rfl

end Cut

namespace ShortReturnFromRight

variable {I : Type} (i : I)

local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd 2))
  (stendhalWeight 1 (([i] : List I) : Multiset I))
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd 1))
  (stendhalWeight 2 (0 : Multiset I))

section OrderedCorners

open BraidedStendhalAlgebra
open scoped TensorProduct

private def headLoading : Seq (stendhalWeight 1 (([i] : List I) : Multiset I)) :=
  Seq.ofList [.inr 0, .inl i] (Quot.sound (List.Perm.swap (Sum.inl i) (Sum.inr 0) []))

private def windowLoading : Seq (stendhalWeight 2 (0 : Multiset I)) :=
  Seq.ofList [.inr 0, .inr 1] rfl

private theorem headLoading_redWord : redWord (headLoading i) = List.finRange 1 := rfl

private theorem windowLoading_redWord :
    redWord (windowLoading (I := I)) = List.finRange 2 := rfl

private theorem outerHead_eq_map : outerHead i =
    Seq.map (Sum.map (id : I → I) (Fin.castAdd 2)) (headLoading i) := by
  apply Subtype.ext
  funext p
  fin_cases p <;> rfl

private theorem outerMiddle_eq_map : outerMiddle (I := I) =
    Seq.map (Sum.map (id : I → I) (Fin.natAdd 1)) (windowLoading (I := I)) := by
  apply Subtype.ext
  funext p
  fin_cases p <;> rfl

/-- The exterior row has a head block with one black strand and the two-red window. -/
def exteriorRow : List (RedBlock I 3) :=
  [⟨1, Fin.castAddEmb 2, (([i] : List I) : Multiset I)⟩, ⟨2, Fin.natAddEmb 1, 0⟩]

/-- The two red labels of the window are the adjacent pair after the head. -/
theorem exteriorRow_eq_adjacentRow :
    exteriorRow i = RedBlock.adjacentRow [(0, (([i] : List I) : Multiset I))]
      [] (Fin.natAddEmb 1) 0 := by
  have h : (Fin.castAddEmb 2 : Fin 1 ↪ Fin 3) =
      (RedBlock.spectator (0, (([i] : List I) : Multiset I))).label := by
    ext x
    fin_cases x
    rfl
  change [⟨1, Fin.castAddEmb 2, _⟩, _] = [RedBlock.spectator (_, _), _]
  rw [h]

/-- The exterior loading whose projector occurs in the supported right-entry coordinate. -/
def exteriorLoading : RedBlock.Loadings (exteriorRow i) :=
  (headLoading i, windowLoading (I := I), PUnit.unit)

/-- Neither exterior loading is violated. -/
theorem exteriorLoading_not_violated :
    ¬ RedBlock.Violated (exteriorRow i) (exteriorLoading i) := by
  change ¬ (IsViolated (headLoading i) ∨ IsViolated (windowLoading (I := I)) ∨ False)
  rintro (⟨h, hb⟩ | ⟨h, hb⟩ | hb)
  · exact Bool.noConfusion hb
  · exact Bool.noConfusion hb
  · exact hb

/-- The two exterior block weights assemble the ambient loading of the cut. -/
theorem exteriorRow_weight : RedBlock.weightSum (exteriorRow i) = α + δ := rfl

/-- The juxtaposition of the two exterior loadings is the output of the staged outer shuffle. -/
theorem exteriorLoading_place :
    Seq.cast (exteriorRow_weight i) (RedBlock.place (exteriorRow i) (exteriorLoading i)) =
      (outerShuffle i).1 • outerBottom i := by
  rw [outerBottom_smul]
  apply Subtype.ext
  funext p
  fin_cases p <;> rfl

variable [DecidableEq I] {k : Type*} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin 3 → I →₀ ℕ)
    (N : Type*) [AddCommGroup N]
    [Module (cutFactorAlgebra (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0) N]
    {ρ₁ : Perm (Fin (stendhalWeight 1 (([i] : List I) : Multiset I)).card) → List ℕ}
    {ρ₂ : Perm (Fin (stendhalWeight 2 (0 : Multiset I)).card) → List ℕ}
    (hρ₁ : IsReducedChoice ρ₁) (hρ₂ : IsReducedChoice ρ₂) (hQ : KLRSymm Q)

local notation "θ" => (([i] : List I) : Multiset I)
local notation "D" => cutFactorAlgebra (a := 1) (r := 2) Q Λ θ 0
local notation "U" => CutInput (a := 1) (r := 2) Q Λ θ 0 N

/-- The actual exterior row quotient represents the tensor of the two ordered corner
loading projectors. -/
theorem exteriorProjector :
    RedBlock.projection Q Λ (exteriorRow i) (RedBlock.loadingIdem Q Λ (exteriorRow i)
      (exteriorLoading i)) =
      ((violLoadingIdem (Q := Q) (Λ := Λ ∘ Fin.castAdd 2) (headLoading_redWord i)).1 ⊗ₜ[k]
        ((violLoadingIdem (Q := Q) (Λ := Λ ∘ Fin.natAdd 1) (windowLoading_redWord (I := I))).1 ⊗ₜ[k] 1) :
        RedBlock.quotients Q Λ (exteriorRow i)) := by
  simp only [exteriorRow, exteriorLoading, RedBlock.projection, RedBlock.loadingIdem]
  rfl

/-- The outer coordinate of the supported short return uses the same two loading projectors
as the ordinary return after identifying their ordered diagram corners. -/
theorem outerProjector_from_orderedCorners (n : U) :
    cutSplitLoadingAct (a := 1) (r := 2) Q Λ θ 0 N (outerHead i) (outerMiddle (I := I)) n =
      cutInputFactorAct (a := 1) (r := 2) Q Λ θ 0 N
        (violCornerEquiv hρ₁ hQ
            (violLoadingIdem (Q := Q) (Λ := Λ ∘ Fin.castAdd 2) (headLoading_redWord i)) ⊗ₜ[k]
          violCornerEquiv hρ₂ hQ
            (violLoadingIdem (Q := Q) (Λ := Λ ∘ Fin.natAdd 1) (windowLoading_redWord (I := I)))) n := by
  refine (cutSplitLoadingAct_factor (a := 1) (r := 2) Q Λ θ 0 N
    (outerHead i) (outerMiddle (I := I)) n).trans ?_
  apply congrArg (fun p : D => cutInputFactorAct (a := 1) (r := 2) Q Λ θ 0 N p n)
  have h := cutInputMap_loadingIdem_from_orderedCorners (a := 1) (r := 2) Q Λ θ 0
    hρ₁ hρ₂ hQ (headLoading_redWord i) (windowLoading_redWord (I := I))
  rw [outerHead_eq_map, outerMiddle_eq_map]
  exact h

end OrderedCorners

end ShortReturnFromRight

end Categorification.Stendhal
