/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.GradedBlackInductionLayer
import Categorification.WeightedKLR.RedStrands.ParabolicStandardTensorFiltration
import Categorification.KLR.ExtTensorK0Equiv
import Categorification.WeightedKLR.RedStrands.GradedTwoPieceStandard

/-!
# Black induction on the factors of `X ⊠ Y`, graded

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, proof of
Proposition 7.6. For a graded module `X` over `T^{λ'}_θ` and a graded module `Y` over
`R^{λ_ℓ}_β`, the two inductions of the factor module `X ⊠ Y` along a black strand are
`₁Fᵢ (X ⊠ Y) ≅ (Fᵢ X) ⊠ Y` and `₂Fᵢ (X ⊠ Y) ≅ X ⊠ (Fᵢ Y)`, as graded modules (no shift).

## Main definitions

* `oldIndGFin X` : `Fᵢ X`, graded induction along `appendBlack` for `T^{λ'}`.
* `cycIndGFin Y` : `Fᵢ Y`, graded induction along `cyclotomicLast`.
* `firstIndTensorGIso X Y` : `₁Fᵢ (X ⊠ Y) ≅ (Fᵢ X) ⊠ Y`.
* `lastIndTensorGIso X Y` : `₂Fᵢ (X ⊠ Y) ≅ X ⊠ (Fᵢ Y)`.
-/

noncomputable section

namespace Categorification.Stendhal

open KLR KLRAlgebra InductionAlong Categorification.Graded
open scoped TensorProduct
attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {I : Type} {k : Type} [DecidableEq I] [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin (ℓ + 1) → I →₀ ℕ)
  (G : GradingDatum (stendhalQ Q Λ)) (i : I) (θ β : Multiset I)

local notation "Si" j => (Singleton.singleton j : Multiset I)
local notation "old" => Λ ∘ Fin.castSucc
local notation "aΛ" => fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j
local notation "Told" => TensorProductAlgebra k Q (old)
local notation "Cyc" => CycKLR k Q (aΛ)
local notation "Fgr" => parabolicFactorGrade Λ G
local notation "Rgr" => tensorProductGrade (restrictRedGrading Q Λ G)
local notation "Cgr" => CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ))

/-! ### Black induction on the two factors -/

section Factors

variable [Module.Finite k (TensorProductAlgebra k Q (Λ ∘ Fin.castSucc) ({i} + θ))]
  [Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j)
    ({i} + β))]

/-- **`Fᵢ` on graded `T^{λ'}_θ`-modules**: graded induction along `appendBlack`. -/
def oldIndGFin (X : GFin (Rgr θ)) : GFin (Rgr ((Si i) + θ)) :=
  GFin.indAlong (Rgr θ) (Rgr ((Si i) + θ)) (appendBlackNU (Q := Q) (Λ := old) i θ)
    (appendBlack_smul' Q Λ i θ) (fun hx => appendBlack_mem_grade Q _ i θ _ hx) X

/-- **`Fᵢ` on graded `R^{λ_ℓ}_β`-modules**: graded induction along `cyclotomicLast`. -/
def cycIndGFin (Y : GFin (Cgr β)) : GFin (Cgr ((Si i) + β)) :=
  GFin.indAlong (Cgr β) (Cgr ((Si i) + β))
    (NonUnitalRingHomClass.toNonUnitalRingHom (AbsentColour.cyclotomicLast Q i (aΛ) β))
    (cyclotomicLast_smul' Q Λ i β)
    (fun hx => CycKLR.cyclotomicLast_mem_grade _ _ i β hx) Y

end Factors

/-! ### `₁Fᵢ (X ⊠ Y) ≅ (Fᵢ X) ⊠ Y` -/

section First

variable (X : GFin (tensorProductGrade (restrictRedGrading Q Λ G) θ))
  (Y : GFin (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) β))

set_option backward.isDefEq.respectTransparency false in
/-- The identification of the two corners `tensorLeft` and `leftAppendHom`. -/
def firstIndTransport :
    IndK k (ExtTensor k X.carrier Y.carrier)
        (tensorLeft k (Cyc β) (appendBlackNU (Q := Q) (Λ := old) i θ)
          (appendBlack_smul' Q Λ i θ)) ≃ₗ[parabolicFactorAlgebra Q Λ ((Si i) + θ) β]
      FirstIndLeft Q Λ i θ β (ExtTensor k X.carrier Y.carrier) :=
  { Ind.transport (RingEquiv.refl _) (RingEquiv.refl _)
      (fun t => tensorLeft_eq_leftAppendHom Q Λ i θ β t) (AddEquiv.refl _)
      (fun _ _ => rfl) with
    map_smul' := fun b x => Ind.transport_smul (RingEquiv.refl _) (RingEquiv.refl _)
      (fun t => tensorLeft_eq_leftAppendHom Q Λ i θ β t) (AddEquiv.refl _)
      (fun _ _ => rfl) b x }

/-- `(Fᵢ X) ⊠ Y ≅ ₁Fᵢ (X ⊠ Y)` as modules: `(z ⊗ x) ⊗ y ↦ (z ⊗ 1) ⊗ (x ⊗ y)`. -/
def firstIndTensorLinearEquiv :
    ExtTensor k (IndK k X.carrier (appendBlackNU (Q := Q) (Λ := old) i θ)) Y.carrier
      ≃ₗ[parabolicFactorAlgebra Q Λ ((Si i) + θ) β]
      FirstIndLeft Q Λ i θ β (ExtTensor k X.carrier Y.carrier) :=
  (extIndLeft k (Cyc β) (appendBlackNU (Q := Q) (Λ := old) i θ) (appendBlack_smul' Q Λ i θ)
    X.carrier Y.carrier).trans (firstIndTransport Λ G i θ β X Y)

theorem firstIndTensorLinearEquiv_tmul (z : Corner (appendBlackNU (Q := Q) (Λ := old) i θ))
    (x : X.carrier) (y : Y.carrier) :
    firstIndTensorLinearEquiv Λ G i θ β X Y
        (ExtTensor.tmul (k := k) (P := IndK k X.carrier (appendBlackNU (Q := Q) (Λ := old) i θ))
          (IndK.tmul z x) y) =
      IndK.tmul (k := k) (φ := leftAppendHom Q Λ i θ β)
        ⟨z.1 ⊗ₜ[k] (1 : Cyc β), (transportCorner (RingEquiv.refl _) (RingEquiv.refl _)
          (fun t => tensorLeft_eq_leftAppendHom Q Λ i θ β t) (leftCorner z)).2⟩
        (ExtTensor.tmul (k := k) x y) := rfl

variable [Module.Finite k (TensorProductAlgebra k Q (Λ ∘ Fin.castSucc) ({i} + θ))]
  [Module.Finite k (parabolicFactorAlgebra Q Λ ({i} + θ) β)]

omit [Module.Finite k (TensorProductAlgebra k Q (Λ ∘ Fin.castSucc) ({i} + θ))] in
theorem firstIndTensorLinearEquiv_tmul_mem {c e b : ℤ}
    {z : Corner (appendBlackNU (Q := Q) (Λ := old) i θ)} {x : X.carrier} {y : Y.carrier}
    (hz : z.1 ∈ tensorProductGrade (restrictRedGrading Q Λ G) ({i} + θ) c)
    (hx : x ∈ X.grading e) (hy : y ∈ Y.grading b) :
    firstIndTensorLinearEquiv Λ G i θ β X Y
        (ExtTensor.tmul (k := k) (P := IndK k X.carrier (appendBlackNU (Q := Q) (Λ := old) i θ))
          (IndK.tmul z x) y) ∈
      (firstIndLeftGFin Λ G i θ β (X.extTensor Y)).grading (c + e + b) := by
  rw [firstIndTensorLinearEquiv_tmul, add_assoc, ← add_zero c]
  exact GFin.tmul_mem_indAlong (hk := fun c t => map_smul (parabolicAppendLeft Q Λ i θ β) c t)
    (hφ := fun hx => parabolicAppendLeft_mem_grade Λ G i θ β hx) (X.extTensor Y)
    (tmul_mem_tensorGrading hz SetLike.GradedOne.one_mem) (ExtTensor.tmul_mem_grading hx hy)

theorem firstIndTensorLinearEquiv_tmul_mem' {a b : ℤ} {m : (oldIndGFin Λ G i θ X).carrier}
    {y : Y.carrier} (hm : m ∈ (oldIndGFin Λ G i θ X).grading a) (hy : y ∈ Y.grading b) :
    firstIndTensorLinearEquiv Λ G i θ β X Y
        (ExtTensor.tmul (k := k) (P := IndK k X.carrier (appendBlackNU (Q := Q) (Λ := old) i θ))
          m y) ∈
      (firstIndLeftGFin Λ G i θ β (X.extTensor Y)).grading (a + b) :=
  GFin.indAlong_map_mem (hk := appendBlack_smul' Q Λ i θ)
    (hφ := fun hx => appendBlack_mem_grade Q _ i θ _ hx) X
    (firstIndLeftGFin Λ G i θ β (X.extTensor Y)).grading b
    (((firstIndTensorLinearEquiv Λ G i θ β X Y).toLinearMap.restrictScalars k).comp
      ((TensorProduct.mk k (oldIndGFin Λ G i θ X).carrier Y.carrier).flip y))
    (fun _ _ _ _ hz hx => firstIndTensorLinearEquiv_tmul_mem Λ G i θ β X Y hz hx hy) hm

theorem preservesGrading_firstIndTensorLinearEquiv :
    PreservesGrading ((oldIndGFin Λ G i θ X).extTensor Y).grading
      (firstIndLeftGFin Λ G i θ β (X.extTensor Y)).grading
      (firstIndTensorLinearEquiv Λ G i θ β X Y).toLinearMap := fun _ _ hv =>
  tensorGrading_map_mem _ _ (firstIndLeftGFin Λ G i θ β (X.extTensor Y)).grading
    ((firstIndTensorLinearEquiv Λ G i θ β X Y).toLinearMap.restrictScalars k)
    (fun _ _ _ _ hm hy => firstIndTensorLinearEquiv_tmul_mem' Λ G i θ β X Y hm hy) hv

/-- **`₁Fᵢ (X ⊠ Y) ≅ (Fᵢ X) ⊠ Y`, graded** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.6). -/
def firstIndTensorGIso :
    (firstIndLeftGFin Λ G i θ β (X.extTensor Y)).Iso ((oldIndGFin Λ G i θ X).extTensor Y) :=
  (GradedEquiv.ofPreserves (ℳ := ((oldIndGFin Λ G i θ X).extTensor Y).grading)
    (𝒩 := (firstIndLeftGFin Λ G i θ β (X.extTensor Y)).grading)
    (firstIndTensorLinearEquiv Λ G i θ β X Y)
    (preservesGrading_firstIndTensorLinearEquiv Λ G i θ β X Y)).symm

end First

/-! ### `₂Fᵢ (X ⊠ Y) ≅ X ⊠ (Fᵢ Y)` -/

section Last

variable (X : GFin (tensorProductGrade (restrictRedGrading Q Λ G) θ))
  (Y : GFin (CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) β))

set_option backward.isDefEq.respectTransparency false in
/-- The identification of the two corners `tensorRight` and `parabolicRightHom`. -/
def lastIndTransport :
    IndK k (ExtTensor k X.carrier Y.carrier)
        (tensorRight k (Told θ)
          (NonUnitalRingHomClass.toNonUnitalRingHom (AbsentColour.cyclotomicLast Q i (aΛ) β))
          (cyclotomicLast_smul' Q Λ i β)) ≃ₗ[parabolicFactorAlgebra Q Λ θ ((Si i) + β)]
      LastIndRight Q Λ i θ β (ExtTensor k X.carrier Y.carrier) :=
  { Ind.transport (RingEquiv.refl _) (RingEquiv.refl _)
      (fun t => tensorRight_eq_parabolicRightHom Q Λ i θ β t) (AddEquiv.refl _)
      (fun _ _ => rfl) with
    map_smul' := fun b x => Ind.transport_smul (RingEquiv.refl _) (RingEquiv.refl _)
      (fun t => tensorRight_eq_parabolicRightHom Q Λ i θ β t) (AddEquiv.refl _)
      (fun _ _ => rfl) b x }

/-- `X ⊠ (Fᵢ Y) ≅ ₂Fᵢ (X ⊠ Y)` as modules: `x ⊗ (z ⊗ y) ↦ (1 ⊗ z) ⊗ (x ⊗ y)`. -/
def lastIndTensorLinearEquiv :
    ExtTensor k X.carrier (IndK k Y.carrier
        (NonUnitalRingHomClass.toNonUnitalRingHom (AbsentColour.cyclotomicLast Q i (aΛ) β)))
      ≃ₗ[parabolicFactorAlgebra Q Λ θ ((Si i) + β)]
      LastIndRight Q Λ i θ β (ExtTensor k X.carrier Y.carrier) :=
  (extIndRight k (Told θ)
    (NonUnitalRingHomClass.toNonUnitalRingHom (AbsentColour.cyclotomicLast Q i (aΛ) β))
    (cyclotomicLast_smul' Q Λ i β) Y.carrier X.carrier).trans (lastIndTransport Λ G i θ β X Y)

local notation "ψc" => (NonUnitalRingHomClass.toNonUnitalRingHom
  (AbsentColour.cyclotomicLast Q i (aΛ) β) : Cyc β →ₙ+* Cyc ((Si i) + β))

theorem lastIndTensorLinearEquiv_tmul (z : Corner ψc) (x : X.carrier) (y : Y.carrier) :
    lastIndTensorLinearEquiv Λ G i θ β X Y
        (ExtTensor.tmul (k := k) (Q := IndK k Y.carrier ψc) x (IndK.tmul z y)) =
      IndK.tmul (k := k) (φ := parabolicRightHom Q Λ i θ β)
        ⟨(1 : Told θ) ⊗ₜ[k] z.1, (transportCorner (RingEquiv.refl _) (RingEquiv.refl _)
          (fun t => tensorRight_eq_parabolicRightHom Q Λ i θ β t) (rightCorner z)).2⟩
        (ExtTensor.tmul (k := k) x y) := rfl

variable [Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j)
    ({i} + β))]
  [Module.Finite k (parabolicFactorAlgebra Q Λ θ ({i} + β))]

omit [Module.Finite k (CycKLR k Q (fun j => (Polynomial.X : Polynomial k) ^ Λ (Fin.last ℓ) j)
    ({i} + β))] in
theorem lastIndTensorLinearEquiv_tmul_mem {a c e : ℤ} {z : Corner ψc} {x : X.carrier}
    {y : Y.carrier} (hx : x ∈ X.grading a)
    (hz : z.1 ∈ CycKLR.grade (restrictBlackGrading Q Λ G) (Λ (Fin.last ℓ)) ({i} + β) c)
    (hy : y ∈ Y.grading e) :
    lastIndTensorLinearEquiv Λ G i θ β X Y
        (ExtTensor.tmul (k := k) (Q := IndK k Y.carrier ψc) x (IndK.tmul z y)) ∈
      (lastIndRightGFin Λ G i θ β (X.extTensor Y)).grading (c + e + a) := by
  rw [lastIndTensorLinearEquiv_tmul, add_assoc, add_comm e a, ← zero_add c]
  exact GFin.tmul_mem_indAlong (hk := fun c t => map_smul (parabolicAppendRight Q Λ i β θ) c t)
    (hφ := fun hx => parabolicAppendRight_mem_grade Λ G i θ β hx) (X.extTensor Y)
    (tmul_mem_tensorGrading SetLike.GradedOne.one_mem hz) (ExtTensor.tmul_mem_grading hx hy)

theorem lastIndTensorLinearEquiv_tmul_mem' {a b : ℤ} {x : X.carrier}
    {m : (cycIndGFin Λ G i β Y).carrier} (hx : x ∈ X.grading a)
    (hm : m ∈ (cycIndGFin Λ G i β Y).grading b) :
    lastIndTensorLinearEquiv Λ G i θ β X Y
        (ExtTensor.tmul (k := k) (Q := IndK k Y.carrier ψc) x m) ∈
      (lastIndRightGFin Λ G i θ β (X.extTensor Y)).grading (a + b) := by
  rw [add_comm a b]
  exact GFin.indAlong_map_mem (hk := cyclotomicLast_smul' Q Λ i β)
    (hφ := fun hx => CycKLR.cyclotomicLast_mem_grade _ _ i β hx) Y
    (lastIndRightGFin Λ G i θ β (X.extTensor Y)).grading a
    (((lastIndTensorLinearEquiv Λ G i θ β X Y).toLinearMap.restrictScalars k).comp
      (TensorProduct.mk k X.carrier (cycIndGFin Λ G i β Y).carrier x))
    (fun _ _ _ _ hz hy => lastIndTensorLinearEquiv_tmul_mem Λ G i θ β X Y hx hz hy) hm

theorem preservesGrading_lastIndTensorLinearEquiv :
    PreservesGrading (X.extTensor (cycIndGFin Λ G i β Y)).grading
      (lastIndRightGFin Λ G i θ β (X.extTensor Y)).grading
      (lastIndTensorLinearEquiv Λ G i θ β X Y).toLinearMap := fun _ _ hv =>
  tensorGrading_map_mem _ _ (lastIndRightGFin Λ G i θ β (X.extTensor Y)).grading
    ((lastIndTensorLinearEquiv Λ G i θ β X Y).toLinearMap.restrictScalars k)
    (fun _ _ _ _ hx hm => lastIndTensorLinearEquiv_tmul_mem' Λ G i θ β X Y hx hm) hv

/-- **`₂Fᵢ (X ⊠ Y) ≅ X ⊠ (Fᵢ Y)`, graded** (Webster, arXiv:1309.3796v3, proof of
Proposition 7.6). -/
def lastIndTensorGIso :
    (lastIndRightGFin Λ G i θ β (X.extTensor Y)).Iso (X.extTensor (cycIndGFin Λ G i β Y)) :=
  (GradedEquiv.ofPreserves (ℳ := (X.extTensor (cycIndGFin Λ G i β Y)).grading)
    (𝒩 := (lastIndRightGFin Λ G i θ β (X.extTensor Y)).grading)
    (lastIndTensorLinearEquiv Λ G i θ β X Y)
    (preservesGrading_lastIndTensorLinearEquiv Λ G i θ β X Y)).symm

end Last

/-! ### Standardization of graded isomorphisms -/

section Standard

variable (hQ : KLRSymm Q)

local notation "Aₚ" => Multiset.map (addRedColor ℓ) (stendhalWeight ℓ θ)
local notation "Aₗ" => Multiset.map (Sum.map (id : I → I) (fun _ : Fin 1 => Fin.last ℓ))
  (stendhalWeight 1 β)

variable {θ β}

/-- The map of shuffle modules induced by a degree-preserving map preserves degrees. -/
theorem parabolicShuffleMap_mem_grade {N N' : GFin (Fgr θ β)}
    {g : N.carrier →ₗ[parabolicFactorAlgebra Q Λ θ β] N'.carrier}
    (hg : PreservesGrading N.grading N'.grading g) {d : ℤ}
    {x : ParabolicShuffle Q Λ θ β N.carrier}
    (hx : x ∈ G.indGrading Aₚ Aₗ (parabolicInputGFin Λ G θ β N).grading d) :
    parabolicShuffleMap Q Λ θ β g x ∈
      G.indGrading Aₚ Aₗ (parabolicInputGFin Λ G θ β N').grading d :=
  balancedGrading_map_mem (B := KLRAlgebra k (stendhalQ Q Λ) (Aₚ + Aₗ))
    (ℳ := G.bimodGrading Aₚ Aₗ) (𝒩 := (parabolicInputGFin Λ G θ β N).grading) _
    ((parabolicShuffleMap Q Λ θ β g).restrictScalars k)
    (fun _ _ _ _ hm hn => tmul_mem_balancedGrading (ℳ := G.bimodGrading Aₚ Aₗ)
      (𝒩 := (parabolicInputGFin Λ G θ β N').grading) hm (hg hn)) hx

/-- The map of standardizations induced by a degree-preserving map preserves degrees. -/
theorem parabolicStandardMap_mem_grade {N N' : GFin (Fgr θ β)}
    {g : N.carrier →ₗ[parabolicFactorAlgebra Q Λ θ β] N'.carrier}
    (hg : PreservesGrading N.grading N'.grading g) {d : ℤ}
    {x : ParabolicStandardT Q Λ θ β N.carrier hQ}
    (hx : x ∈ (standardTGFin Λ G θ β hQ N).grading d) :
    (parabolicStandardMap Q Λ θ β g x : ParabolicStandardT Q Λ θ β N'.carrier hQ) ∈
      (standardTGFin Λ G θ β hQ N').grading d := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨_, ⟨_, parabolicShuffleMap_mem_grade Λ G hg hz, rfl⟩, rfl⟩

/-- **Standardization of a graded isomorphism**: `N ≅ N'` gives `S(N) ≅ S(N')`. -/
def standardTIso {N N' : GFin (Fgr θ β)} (e : N.Iso N') :
    (standardTGFin Λ G θ β hQ N).Iso (standardTGFin Λ G θ β hQ N') :=
  GradedEquiv.ofPreserves (parabolicStandardEquiv Λ hQ e.toLinearEquiv)
    (fun _ _ hx => parabolicStandardMap_mem_grade Λ G hQ (g := e.toLinearEquiv.toLinearMap)
      (fun _ _ hy => e.map_mem' hy) hx)

end Standard

end Categorification.Stendhal
