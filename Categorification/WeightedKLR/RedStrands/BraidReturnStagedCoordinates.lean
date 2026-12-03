/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.BlocksStandardRows

/-!
# The staged coordinate for a short return pass from the right

Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19. After the red/red crossing
of the return braid, the two mixed crossings place the entering black strand
with the head spectator. The outer staged cut reads the tensor of the head
and two-red window loading projectors at the corresponding shuffle. The
inner coordinates express that tensor action by the head loading projector
and the relabelled window loading projector.
-/

noncomputable section
namespace Categorification.Stendhal
open KLR KLRAlgebra TypeA Equiv

section Blocks

open TensorProduct
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [CommRing k] {a m r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + (m + r)) → I →₀ ℕ) (θ β γ : Multiset I)

local notation "αo" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (m + r)))
  (stendhalWeight a θ)
local notation "δo" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a))
  (stendhalWeight (m + r) (β + γ))
local notation "αi" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight m β)
local notation "δi" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd m)) (stendhalWeight r γ)
local notation "ShO" => Shuffle (Seq.card_add' αo δo)
local notation "ShI" => Shuffle (Seq.card_add' αi δi)

variable (N : Type*) [AddCommGroup N] [Module k N] [Module (blocksFactorAlgebra Q Λ θ β γ) N]
  [IsScalarTower k (blocksFactorAlgebra Q Λ θ β γ) N] (hQ : KLRSymm Q)

local notation "Inner" => CutInput Q (blocksTailLabels Λ) β γ (BlocksInner Q Λ θ β γ N)
local notation "Mid" => CutInput Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ)

/-- The nested shuffle coordinate of a pure outer shuffle at a marked loading. -/
def blocksReadShuffleLoading (s : Seq (αo + δo)) (u d : ShO) (v : ShI)
    (z : BlocksMid Q Λ θ β γ N hQ) : Inner :=
  (blocksStandardShuffleEquiv Q Λ θ β γ N hQ
    (Submodule.mkQ _ ((e s : KLRAlgebra k (stendhalQ Q Λ) (αo + δo)) •
      (BalancedTensor.tmul (hatWRevSub u) (show Mid from z) :
        CutShuffle Q Λ θ (β + γ) (BlocksMid Q Λ θ β γ N hQ)))) :
    ShO → ShI → Inner) d v

/-- Apply the head and middle loading projectors to an inner coordinate. -/
def blocksProjectedInnerCoordinate (p : Seq αo) (t : Seq (αi + δi)) (v : ShI)
    (z : BlocksMid Q Λ θ β γ N hQ) : Inner :=
  blocksHeadEnd Q Λ θ β γ N (cutPrefixProjection Q Λ θ (e p))
    (concatIdem (Q := stendhalQ Q (blocksTailLabels Λ)) (v.1 • t) •
      (blocksMidShuffleEquiv Q Λ θ β γ N hQ z : ShI → Inner) v)

/-- A split loading on a pure outer shuffle selects one row of the three-block
standardization. In that row the exterior loading projectors act on each inner
coordinate by the corresponding head and inner loading projectors. -/
private theorem blocksReadShuffleLoading_split
    (s : Seq (αo + δo)) (hs : s ∈ cutOrderedLoadings (a := a) (r := m + r) θ (β + γ))
    (u d : ShO) (v : ShI) (z : BlocksMid Q Λ θ β γ N hQ)
    (p : Seq αo) (t : Seq (αi + δi))
    (hp : u.1 • s = p.append (tailSeqEquiv a Q Λ β γ t)) :
    blocksReadShuffleLoading Q Λ θ β γ N hQ s u d v z =
      if d = u then blocksProjectedInnerCoordinate Q Λ θ β γ N hQ p t v z else 0 := by
  exact blocksStandardShuffleEquiv_pure_split_loading Q Λ θ β γ N hQ s hs u d v z p t hp

end Blocks

section Cut

open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [CommRing k] {a r : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + r) → I →₀ ℕ) (θ β : Multiset I)

local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd r)) (stendhalWeight a θ)
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight r β)
local notation "S" => stendhalQ Q Λ
local notation "Sh" => Shuffle (Seq.card_add' α δ)

variable (N : Type*) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

local notation "U" => CutInput Q Λ θ β N
local notation "V" => CutShuffle Q Λ θ β N

/-- A pure shuffle at a marked loading, in the ordered cut quotient. -/
def cutShuffleLoading (s : Seq (α + δ)) (u : Sh) (n : U) : CutStandard Q Λ θ β N :=
  Submodule.mkQ _ ((e s : KLRAlgebra k S (α + δ)) •
    (BalancedTensor.tmul (hatWRevSub u) n : V))

/-- The action of the tensor of the two loading projectors on the cut input. -/
def cutSplitLoadingAct (p : Seq α) (q : Seq δ) (n : U) : U :=
  (e p ⊗ₜ[k] e q : TensorKLR S α δ) • n

/-- Reading a split loading in the cut coordinates selects its shuffle. -/
theorem cutShuffleLoading_coordinates (hQ : KLRSymm Q)
    (s : Seq (α + δ)) (hs : s ∈ cutOrderedLoadings (a := a) (r := r) θ β)
    (u : Sh) (n : U) (p : Seq α) (q : Seq δ) (h : u.1 • s = p.append q) :
    (cutStandardShuffleEquiv Q Λ θ β N hQ
      (cutShuffleLoading Q Λ θ β N s u n) : Sh → U) =
      Pi.single u (cutSplitLoadingAct Q Λ θ β N p q n) :=
  cutStandardShuffleEquiv_pure_split_loading Q Λ θ β N hQ s hs u n p q h

end Cut

/-- The outer cut separates the head spectator and its black strand from the two red strands
of the middle window. The permutation moves the last black strand into the head spectator. -/
private def shortReturnRightOuter : Shuffle (rfl : 2 + 2 = 4) :=
  ⟨sadj 4 1 * sadj 4 2, by
    constructor <;> intro a b hab <;> fin_cases a <;> fin_cases b <;>
      first | contradiction | decide⟩

namespace ShortReturnFromRight

variable {I : Type} (i : I)

local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd 2))
  (stendhalWeight 1 (([i] : List I) : Multiset I))
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd 1))
  (stendhalWeight 2 (0 : Multiset I))

private theorem headWeight : (α : Multiset (I ⊕ Fin 3)) =
    ([.inr 0, .inl i] : List (I ⊕ Fin 3)) := by
  exact Quot.sound (List.Perm.swap (Sum.inr 0) (Sum.inl i) [])

private theorem middleWeight : (δ : Multiset (I ⊕ Fin 3)) =
    ([.inr 1, .inr 2] : List (I ⊕ Fin 3)) := by
  rfl

/-- The marked ordered loading at the outer cut, after the crossing of the red pair. -/
def outerBottom : Seq (α + δ) :=
  KLRAlgebra.Seq.ofList [.inr 0, .inr 1, .inr 2, .inl i] (by
    rw [headWeight i, middleWeight (I := I)]
    exact Quot.sound (List.Perm.cons _ ((List.Perm.swap (Sum.inr 1) (Sum.inl i) [Sum.inr 2]).trans
      (List.Perm.cons (Sum.inr 1) (List.Perm.swap (Sum.inr 2) (Sum.inl i) [])))).symm)

/-- The loading of the head spectator after the passage of the black strand. -/
def outerHead : Seq α :=
  KLRAlgebra.Seq.ofList [.inr 0, .inl i] (headWeight i).symm

/-- The loading of the two-red middle block after the return crossing. -/
def outerMiddle : Seq δ :=
  KLRAlgebra.Seq.ofList [.inr 1, .inr 2] (middleWeight (I := I)).symm

/-- The marked outer loading is selected by the outer cut's red order projector. -/
theorem outerBottom_ordered : outerBottom i ∈ cutOrderedLoadings (a := 1) (r := 2) (([i] : List I) : Multiset I) 0 := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro a b r t hab ha hb
  rw [outerBottom, KLRAlgebra.Seq.ofList_lbl] at ha hb
  have hA : a.val < 4 := a.isLt
  have hB : b.val < 4 := b.isLt
  have av : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
  have bv : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
  rcases av with av | av | av | av <;> rcases bv with bv | bv | bv | bv <;>
    simp only [Fin.lt_def, av, bv] at hab <;>
    simp [av, bv] at ha hb <;> omega

/-- The staged shuffle for a black strand entering the red pair from the right. -/
def outerShuffle : Shuffle (Seq.card_add' α δ) := shortReturnRightOuter

/-- The return shuffle places the black strand in the head and leaves the middle red pair in
its own block. -/
theorem outerBottom_smul :
    ((outerShuffle i).1 • outerBottom i) =
      (outerHead i).append (outerMiddle (I := I)) := by
  apply Subtype.ext
  funext p
  change ((outerShuffle i).1 • outerBottom i).lbl p =
    ((outerHead i).append (outerMiddle (I := I))).lbl p
  fin_cases p <;> rfl

section Coordinates

open scoped TensorProduct

variable [DecidableEq I] {k : Type*} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin 3 → I →₀ ℕ)
    (N : Type*) [AddCommGroup N] [Module k N]
    [Module (cutFactorAlgebra (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0) N]
    [IsScalarTower k (cutFactorAlgebra (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0) N]
    (hQ : KLRSymm Q)

local notation "U" => CutInput (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0 N

/-- The surviving outer coordinate is given by the head and window loading projectors. -/
theorem outerCoordinate (n : U) :
    (cutStandardShuffleEquiv (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0 N hQ
      (cutShuffleLoading (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0 N
        (outerBottom i) (outerShuffle i) n) : Shuffle (Seq.card_add' α δ) → U) =
      Pi.single (outerShuffle i)
        (cutSplitLoadingAct (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0 N
          (outerHead i) (outerMiddle (I := I)) n) :=
  cutShuffleLoading_coordinates (a := 1) (r := 2) Q Λ (([i] : List I) : Multiset I) 0 N hQ
    (outerBottom i) (outerBottom_ordered i) (outerShuffle i) n (outerHead i)
    (outerMiddle (I := I)) (outerBottom_smul i)

end Coordinates

section Nested

variable [DecidableEq I] {k : Type*} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin 3 → I →₀ ℕ)
    (N : Type*) [AddCommGroup N] [Module k N]
    [Module (blocksFactorAlgebra (a := 1) (m := 2) (r := 0) Q Λ
      (([i] : List I) : Multiset I) 0 0) N]
    [IsScalarTower k (blocksFactorAlgebra (a := 1) (m := 2) (r := 0) Q Λ
      (([i] : List I) : Multiset I) 0 0) N]
    (hQ : KLRSymm Q)

local notation "θ" => (([i] : List I) : Multiset I)
local notation "β" => (0 : Multiset I)
local notation "αi" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd 0)) (stendhalWeight 2 β)
local notation "δi" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd 2)) (stendhalWeight 0 β)
local notation "ShO" => Shuffle (Seq.card_add' α δ)
local notation "ShI" => Shuffle (Seq.card_add' αi δi)
local notation "Mid" => BlocksMid (a := 1) (m := 2) (r := 0) Q Λ θ β β N hQ
local notation "tailSeq" => tailSeqEquiv (m := 2) (r := 0) 1 Q Λ β β

/-- The outer shuffle for the pass from the right preserves the selected inner loading
projector in the two-red window. -/
theorem nestedCoordinate (z : Mid) (d : ShO) (v : ShI) :
    blocksReadShuffleLoading (a := 1) (m := 2) (r := 0) Q Λ θ β β N hQ
        (outerBottom i) (outerShuffle i) d v z =
      if d = outerShuffle i then
        blocksProjectedInnerCoordinate (a := 1) (m := 2) (r := 0) Q Λ θ β β N hQ
          (outerHead i) ((tailSeq).symm (outerMiddle (I := I))) v z
      else 0 := by
  apply blocksReadShuffleLoading_split
  · exact outerBottom_ordered i
  · exact (outerBottom_smul i).trans
      (congrArg (fun t : Seq δ => (outerHead i).append t)
        ((tailSeq).apply_symm_apply (outerMiddle (I := I)))).symm

end Nested

end ShortReturnFromRight

end Categorification.Stendhal
