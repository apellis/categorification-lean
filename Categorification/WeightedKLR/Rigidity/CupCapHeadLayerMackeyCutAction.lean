/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCutOrdered
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyCornerAction

/-!
# Window action on the nested red-ordered Mackey layer

In the trace of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, insert
a window diagram into the second block of the inner cut and the first block of
the outer cut, with the prefix and suffix loading idempotents on either side. Its partial-standardization action preserves both nested images.
The map from the window induction into their quotient intertwines this action.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

private theorem mem_map_of_intertwines {R V Y : Type*} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup Y] [Module R Y] (g : V →ₗ[R] Y) (B : Y →ₗ[R] Y) (D : V → V)
    (he : ∀ x, g (D x) = B (g x)) (G : Submodule R V) (hG : ∀ x ∈ G, D x ∈ G)
    (y : Y) (hy : y ∈ G.map g) : B y ∈ G.map g := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨D x, hG x hx, he x⟩

private theorem agreeOnLayer {R X T : Type*} [Field R] [AddCommGroup X] [Module R X]
    (G U : Submodule R X) (g e : SubLayer G U → T)
    (h : ∀ x : G, g (Submodule.Quotient.mk x) = e (Submodule.Quotient.mk x)) (v : SubLayer G U) :
    g v = e v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact h x

private theorem layerMk_congr {R X : Type*} [Field R] [AddCommGroup X] [Module R X]
    (G U : Submodule R X) (v w : G) (h : (v : X) = w) :
    Submodule.Quotient.mk (p := U.comap G.subtype) v = Submodule.Quotient.mk w :=
  congrArg Submodule.Quotient.mk (Subtype.ext h)

open KLR KLRAlgebra TypeA
open scoped TensorProduct

variable {I k : Type*} [DecidableEq I] [Field k] {a b : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + b) → I →₀ ℕ) (θ β : Multiset I)
  (N : Type*) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
  [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N]

set_option hygiene false in
local notation "α" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd b)) (stendhalWeight a θ)
set_option hygiene false in
local notation "δ" => Multiset.map (Sum.map (id : I → I) (Fin.natAdd a)) (stendhalWeight b β)
set_option hygiene false in
local notation "S" => stendhalQ Q Λ
set_option hygiene false in
local notation "N₀" => CutInput Q Λ θ β N

attribute [local instance] botNModuleRight botNModuleRight_isScalarTower
  mackeySpectatorModule mackeySpectator_isScalarTower

variable {ν ν' : Multiset (I ⊕ Fin (a + b))} {c₀ : ℕ}
  (q : {v : MackeyQuad ν ν' α δ // Multiset.card v.β = c₀})
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν')

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)
set_option hygiene false in
local notation "V" => Ind S q.val.α q.val.β F

set_option hygiene false in
local notation "f" => cutInputOrderedOuterMap Q Λ θ β N q t h
set_option hygiene false in
local notation "Y" => SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀)
  (cutMackeyFiltLower Q Λ θ β N ν.card c₀)

variable (hQ : KLRSymm Q)

/-- Place the first-block diagram and the suffix idempotent in partial standardization. -/
def cutInputOrderedFirstAct (z : KLRAlgebra k S (q.val.α + q.val.β)) : Y →ₗ[k] Y :=
  cutLayerAct (N := N) hQ (preservesMackeyFilt_castAlg_concat h.symm
    (castAlg S q.val.h₁ z ⊗ₜ castAlg S q.val.h₂ (e t) : TensorKLR S ν ν')) c₀

set_option hygiene false in
local notation "A₁" => cutInputOrderedFirstAct Q Λ θ β N q t h hQ

/-- The suffix-fixed induction gives the first-block action on the ordered outer layer. -/
theorem cutInputOrderedOuterMap_smul (z : KLRAlgebra k S (q.val.α + q.val.β)) (v : V) :
    f (z • v) = A₁ z (f v) := by
  let i := mackeySpectatorFixedInclusion (Q := S) q.val N₀ t
  let j := indMackeyLeftMap (Q := S) h N₀ q.val q.property
  let π := cutMackeyLayerMap Q Λ θ β N ν.card c₀
  let b : TensorKLR S ν ν' := castAlg S q.val.h₁ z ⊗ₜ castAlg S q.val.h₂ (e t)
  have h₁ := mackeySpectatorFixedInclusion_smul_suffix (Q := S) q.val N₀ t z v
  have h₂ := indMackeyLeftMap_smul (Q := S) h N₀ q.val q.property b (i v)
  have h₃ := cutMackeyLayerMap_act (N := N) hQ (preservesMackeyFilt_castAlg_concat h.symm b) c₀ (j (i v))
  exact (congrArg π ((congrArg j h₁).trans h₂)).trans h₃

variable {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W) (c : ℕ)

set_option hygiene false in
local notation "G" => indMackeyStep S q.val.α q.val.β F p.card c
set_option hygiene false in
local notation "U" => indMackeyLower S q.val.α q.val.β F p.card c
set_option hygiene false in
local notation "L" => SubLayer ((G).map f) ((U).map f)
set_option hygiene false in
local notation "π" => cutInputOrderedNestedMap Q Λ θ β N q t h p.card c

private theorem cutInputTop_mem (b' : TensorKLR S p W) :
    ∀ y ∈ (G).map f, A₁ (castAlg S h₁.symm (concat S p W b')) y ∈ (G).map f :=
  mem_map_of_intertwines f _ _ (cutInputOrderedOuterMap_smul Q Λ θ β N q t h hQ _) G
    (fun _ hx => smul_mem_indMackeyStep F (castAlg_concat_mul_mem h₁ b') hx)

private theorem cutInputTop_mem_lower (b' : TensorKLR S p W) :
    ∀ y ∈ (U).map f, A₁ (castAlg S h₁.symm (concat S p W b')) y ∈ (U).map f :=
  mem_map_of_intertwines f _ _ (cutInputOrderedOuterMap_smul Q Λ θ β N q t h hQ _) U
    (fun _ hx => smul_mem_indMackeyLower F (castAlg_concat_mul_mem h₁ b') hx)

/-- The top parabolic of the second cut acts on the two images inside the ordered outer layer. -/
def cutInputOrderedNestedAct (b' : TensorKLR S p W) : L →ₗ[k] L :=
  subLayerAct (A₁ (castAlg S h₁.symm (concat S p W b')))
    (cutInputTop_mem Q Λ θ β N q t h hQ h₁ c b')
    (cutInputTop_mem_lower Q Λ θ β N q t h hQ h₁ c b')

set_option hygiene false in
local notation "A₂" => cutInputOrderedNestedAct Q Λ θ β N q t h hQ h₁ c

/-- The second Mackey quotient map intertwines its top parabolic with the ordered action. -/
theorem cutInputOrderedNestedMap_indTopAct (b' : TensorKLR S p W)
    (v : IndMackeyLayer S q.val.α q.val.β F p.card c) :
    π (indTopAct h₁ F c b' v) = A₂ b' (π v) := by
  apply agreeOnLayer G U (fun x => π (indTopAct h₁ F c b' x)) (fun x => A₂ b' (π x)) _ v
  intro x
  exact layerMk_congr ((G).map f) ((U).map f) _ _
    (cutInputOrderedOuterMap_smul Q Λ θ β N q t h hQ _ x.val)

variable (r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c})
  (s : Seq (r.val.α + r.val.β)) (u : Shuffle (Seq.card_add' r.val.α r.val.β))

set_option hygiene false in
local notation "C" => ↥(MackeyWindowFixedCoef (Q := S) r.val F s u)
set_option hygiene false in
local notation "J" => Ind S r.val.γ r.val.δ C
set_option hygiene false in
local notation "win" => cutInputWindowLayerMap Q Λ θ β N q t h₁ r s u

/-- Window multiplication on the induced module intertwines the two ordered quotient maps. -/
theorem cutInputOrderedWindowMap_smul (d : KLRAlgebra k S (r.val.γ + r.val.δ)) (v : J) :
    π (win (d • v)) =
      A₂ (castAlg S r.val.h₁ (e s) ⊗ₜ castAlg S r.val.h₂ d : TensorKLR S p W) (π (win v)) :=
  (congrArg π (indMackeyLeftMap_mackeyWindowFixed_smul_prefix (Q := S) r.val F h₁
    (cutStendhalQ_symm Q Λ hQ) r.property s u d v)).trans
    (cutInputOrderedNestedMap_indTopAct Q Λ θ β N q t h hQ h₁ c _ (win v))

end Categorification.Stendhal.CupCap
