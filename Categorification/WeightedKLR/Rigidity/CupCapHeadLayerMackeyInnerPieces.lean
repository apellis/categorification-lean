/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyInnerFiltration
import Categorification.WeightedKLR.Rigidity.CupCapLayerCornerPieces

/-!
# The corner of an inner Mackey layer from its window-induced pieces

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: let an algebra `R`
act on the image of a suffix-fixed term through elements `e(P) ⊗ D(g)` of the top parabolic of a
second cut, with `P` a fixed prefix loading. On an inner Mackey layer of the image, the corner of
an idempotent of `R` is the direct sum of its corners on the window-induced pieces, and the
pieces whose prefix loading is not `P` have zero corner. This file supplies the inputs of
`kerKilled_endCorner_of_iSupIndep` and `kerKilled_endCornerSub_piece_of_not_good` for the
window-induced pieces: the action on a piece (`windowPiece_ite`), stability
(`windowPiece_mem`), independence (`iSupIndep_windowPieceImage`) and that the idempotent maps into
their sum (`windowIdem_mem_iSup_windowPiece`), and kills the pieces of another prefix loading
(`windowIdem_eq_zero_of_ne`). Hence an extension-closed property holds for the corner of the layer
when it holds for the corners of the pieces of prefix loading `P`
(`layerCornerSatisfies_innerLayer`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

/- Library-suggestion triggers are computed for every theorem when a module is written. For
the statements of this chain (deeply nested dependent types) that computation takes many minutes
per theorem, so declarations with a `CupCap` name component are kept out of premise selection.
This affects only suggestion tools, not elaboration or checking. -/
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "CupCap"

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA IsRightOrthogonal
open scoped TensorProduct

variable {I k : Type} [DecidableEq I] [Field k] {a b : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin (a + b) → I →₀ ℕ) (θ β : Multiset I)
  (N : Type) [AddCommGroup N] [Module k N] [Module (cutFactorAlgebra Q Λ θ β) N]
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
  (t : Seq (q.val.γ + q.val.δ)) (h : α + δ = ν + ν') (hQ : KLRSymm Q)
  {p W : Multiset (I ⊕ Fin (a + b))} (h₁ : q.val.α + q.val.β = p + W)

set_option hygiene false in
local notation "F" => ↥(MackeySpectatorFixedCoef (Q := S) q.val N₀ t)
set_option hygiene false in
local notation "Y" => SubLayer (cutMackeyFilt Q Λ θ β N ν.card c₀)
  (cutMackeyFiltLower Q Λ θ β N ν.card c₀)
set_option hygiene false in
local notation "f" => cutInputOrderedOuterMap Q Λ θ β N q t h

omit [DecidableEq I] in
/-- Two actions on a layer agree when the maps agree on the upper submodule. -/
private theorem subLayerAct_eq_of_eqOn {V : Type} [AddCommGroup V] [Module k V]
    {G U : Submodule k V} {z z' : V →ₗ[k] V} (hG : ∀ v ∈ G, z v ∈ G) (hU : ∀ v ∈ U, z v ∈ U)
    (hG' : ∀ v ∈ G, z' v ∈ G) (hU' : ∀ v ∈ U, z' v ∈ U) (he : ∀ v ∈ G, z v = z' v) :
    subLayerAct z hG hU = subLayerAct z' hG' hU' :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (he v.1 v.2)))

variable {R : Type} [Ring R] (ψ : R →ₙ+* Module.End k Y) (B : R → TensorKLR S p W)
  (hB : ∀ g v, ψ g (f v) = f (castAlg S h₁.symm (concat S p W (B g)) • v)) (c : ℕ)

set_option hygiene false in
local notation "hG" => innerStep_mem Q Λ θ β N q t h h₁ ψ B hB c
set_option hygiene false in
local notation "hF" => innerLower_mem Q Λ θ β N q t h h₁ ψ B hB c
set_option hygiene false in
local notation "ψc" => subLayerHom ψ hG hF
set_option hygiene false in
local notation "A₂" => cutInputOrderedNestedAct Q Λ θ β N q t h hQ h₁ c
set_option hygiene false in
local notation "π" => cutInputOrderedNestedMap Q Λ θ β N q t h p.card c
set_option hygiene false in
local notation "IX" => Σ r : {v : MackeyQuad p W q.val.α q.val.β // Multiset.card v.β = c},
    Shuffle (Seq.card_add' r.val.α r.val.β) × Seq (r.val.α + r.val.β)

set_option hygiene false in
local notation "A₁" => cutInputOrderedFirstAct Q Λ θ β N q t h hQ

/-- On an inner layer, the action of `R` is that of the top parabolic of the second cut. -/
theorem subLayerHom_eq_nestedAct (g : R) : ψc g = A₂ (B g) := by
  have e1 : ψc g = subLayerAct (ψ g) (hG g) (hF g) := rfl
  have e2 : A₂ (B g) = subLayerAct (A₁ (castAlg S h₁.symm (concat S p W (B g)))) _ _ := rfl
  have hpt : ∀ v ∈ (indMackeyStep S q.val.α q.val.β F p.card c).map f,
      ψ g v = A₁ (castAlg S h₁.symm (concat S p W (B g))) v := by
    rintro _ ⟨w, _, rfl⟩
    exact (hB g w).trans (cutInputOrderedOuterMap_smul Q Λ θ β N q t h hQ _ w)
  exact e1.trans ((subLayerAct_eq_of_eqOn (hG g) (hF g) _ _ hpt).trans e2.symm)

omit [DecidableEq I] in
private theorem seqCast_seqCast_symm {A A' : Multiset (I ⊕ Fin (a + b))} (e : A = A')
    (P : Seq A') : seqCast e (seqCast e.symm P) = P := by
  subst e
  rfl

variable (P : Seq p) (D : R → KLRAlgebra k S W) (hBD : ∀ g, B g = e P ⊗ₜ D g)

include hQ hBD in
/-- On the image of the window-induced piece of `s`, the action of `R` is that of the window
algebra on the window induction if `s` is the fixed prefix loading, and zero otherwise. -/
theorem subLayerHom_window (g : R) (x : IX)
    (v : Ind S x.1.val.γ x.1.val.δ ↥(MackeyWindowFixedCoef (Q := S) x.1.val F x.2.2 x.2.1)) :
    ψc g (π (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1 v)) =
      if seqCast x.1.val.h₁.symm P = x.2.2 then
        π (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1
          ((castAlg S x.1.val.h₂).symm (D g) • v))
      else 0 := by
  have hb : B g = (castAlg S x.1.val.h₁ (e (seqCast x.1.val.h₁.symm P)) ⊗ₜ
      castAlg S x.1.val.h₂ ((castAlg S x.1.val.h₂).symm (D g)) : TensorKLR S p W) := by
    rw [hBD g, castAlg_e, seqCast_seqCast_symm, AlgEquiv.apply_symm_apply]
  refine (LinearMap.congr_fun (subLayerHom_eq_nestedAct Q Λ θ β N q t h hQ h₁ ψ B hB c g) _).trans ?_
  refine (congrArg (fun b' => A₂ b' _) hb).trans ?_
  exact cutInputOrderedNestedAct_window Q Λ θ β N q t h hQ h₁ c x.1 x.2.2 x.2.1
    (seqCast x.1.val.h₁.symm P) _ v

include hQ hBD in
/-- The action on a window-induced piece, as an `if`. -/
theorem windowPiece_ite (x : IX) (g : R) (v) :
    ψc g (π (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1 v)) =
      if seqCast x.1.val.h₁.symm P = x.2.2 then
        π (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1
          ((castAlg S x.1.val.h₂).symm (D g) • v)) else 0 :=
  subLayerHom_window Q Λ θ β N q t h hQ h₁ ψ B hB c P D hBD g x v

set_option hygiene false in
local notation "JX" => fun x : IX => Ind S x.1.val.γ x.1.val.δ
  ↥(MackeyWindowFixedCoef (Q := S) x.1.val F x.2.2 x.2.1)

include hQ in
/-- The images of the window-induced pieces are independent. -/
theorem iSupIndep_windowPieceImage :
    iSupIndep fun x : IX =>
      (LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1)).map π :=
  iSupIndep_cutInputWindowPiece Q Λ θ β N q t h h₁ c hQ

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
include hQ in
/-- The images of the window-induced pieces span the image of `1_{p,W}`. -/
theorem iSup_windowPieceImage :
    ⨆ x : IX, (LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1)).map π =
      (LinearMap.range (indTopAct (Q := S) h₁ F c 1)).map π :=
  iSup_cutInputWindowPiece Q Λ θ β N q t h h₁ c hQ

include hQ in
/-- The action of `R` on the image of an inner Mackey layer. -/
theorem subLayerHom_nestedMap (g : R) :
    ∀ m, ψc g (π m) = π (indTopAct h₁ F c (B g) m) := fun m =>
  (LinearMap.congr_fun (subLayerHom_eq_nestedAct Q Λ θ β N q t h hQ h₁ ψ B hB c g) (π m)).trans
    (cutInputOrderedNestedMap_indTopAct Q Λ θ β N q t h hQ h₁ c (B g) m).symm

omit [IsScalarTower k (cutFactorAlgebra Q Λ θ β) N] in
/-- The top parabolic action lands in the image of `1`. -/
theorem indTopAct_mem_range_one (b : TensorKLR S p W) :
    ∀ m, indTopAct h₁ F c b m ∈ LinearMap.range (indTopAct (Q := S) h₁ F c 1) := fun m =>
  ⟨indTopAct h₁ F c b m, (indTopAct_mul (Q := S) h₁ F c 1 b m).trans
    (congrArg (fun b' => indTopAct (Q := S) h₁ F c b' m) (one_mul b))⟩

set_option hygiene false in
local notation "hP" => windowPiece_ite Q Λ θ β N q t h hQ h₁ ψ B hB c P D hBD

set_option hygiene false in
local notation "uX" => fun x : IX => cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1

set_option hygiene false in
local notation "gX" => fun x : IX => seqCast x.1.val.h₁.symm P = x.2.2

set_option hygiene false in
local notation "dX" => fun (x : IX) (g : R) v => (castAlg S x.1.val.h₂).symm (D g) • v

set_option hygiene false in
local notation "PX[" x "]" =>
  (LinearMap.range (cutInputWindowLayerMap Q Λ θ β N q t h₁ x.1 x.2.2 x.2.1)).map π

include hQ hBD in
/-- The window-induced pieces of an inner layer are stable. -/
theorem windowPiece_mem (x : IX) : ∀ g : R, ∀ y ∈ PX[x], ψc g y ∈ PX[x] :=
  piece_mem_of_ite ψc π (J := JX) uX gX dX hP x

variable (e₀ : R)

include hQ in
/-- The window idempotent maps the image of an inner Mackey layer into the sum of the
window-induced pieces. -/
theorem windowIdem_nestedMap_mem_iSup_windowPiece (m) : ψc e₀ (π m) ∈ ⨆ x : IX, PX[x] :=
  (congrArg (· ∈ ⨆ x : IX, PX[x])
    (subLayerHom_nestedMap Q Λ θ β N q t h hQ h₁ ψ B hB c e₀ m)).mpr
    ((congrArg (π (indTopAct h₁ F c (B e₀) m) ∈ ·)
      (iSup_windowPieceImage Q Λ θ β N q t h hQ h₁ c)).mpr
      (Submodule.mem_map_of_mem (indTopAct_mem_range_one Q Λ θ β N q t h₁ c (B e₀) m)))

include hQ in
/-- The window idempotent maps an inner layer into the sum of the window-induced pieces. -/
theorem windowIdem_mem_iSup_windowPiece (v) : ψc e₀ v ∈ ⨆ x : IX, PX[x] :=
  (cutInputOrderedNestedMap_surjective Q Λ θ β N q t h p.card c v).elim fun m hm =>
    (congrArg (fun w => ψc e₀ w ∈ ⨆ x : IX, PX[x]) hm).mp
      (windowIdem_nestedMap_mem_iSup_windowPiece Q Λ θ β N q t h hQ h₁ ψ B hB c e₀ m)

include hQ hBD in
/-- The window idempotent kills a window-induced piece whose prefix loading is not `P`. -/
theorem windowIdem_eq_zero_of_ne (x : IX) (hx : ¬ seqCast x.1.val.h₁.symm P = x.2.2) :
    ∀ y ∈ PX[x], ψc e₀ y = 0 :=
  idem_eq_zero_of_not_good ψc π (J := JX) uX gX dX hP e₀ x hx

variable (he : e₀ * e₀ = e₀) (hcomm : ∀ g, ψ e₀ * ψ g = ψ g * ψ e₀) (hone : ψ 1 * ψ e₀ = ψ e₀)
  {Rb : Type} [Ring Rb] (ρ : R →+* Rb) (hρ : Function.Surjective ρ)
  (hV : ∀ a, ρ a = 0 → ∀ x : EndCornerPart ψ (ψ e₀) hcomm hone, a • x = 0)
  {Orth : ∀ (G : Type) [AddCommGroup G] [Module Rb G], Prop} (hOrth : ExtensionClosed Rb Orth)

include hQ hBD he hOrth in
/-- **An extension-closed property holds for the corner of an inner Mackey layer when it holds
for the corners of its window-induced pieces of prefix loading `P`.** -/
theorem layerCornerSatisfies_innerLayer
    (hgood : ∀ x : IX, seqCast x.1.val.h₁.symm P = x.2.2 →
      LayerPieceCornerSatisfies ψ e₀ he hcomm hone ρ hρ hV (Orth := Orth) hG hF PX[x]
        (windowPiece_mem Q Λ θ β N q t h hQ h₁ ψ B hB c P D hBD x)) :
    LayerCornerSatisfies ψ e₀ he hcomm hone ρ hρ hV (Orth := Orth) hG hF :=
  kerKilled_layerCorner_of_pieces ψ e₀ he hcomm hone ρ hρ hV hOrth hG hF (fun x : IX => PX[x])
    (windowPiece_mem Q Λ θ β N q t h hQ h₁ ψ B hB c P D hBD)
    (fun x : IX => seqCast x.1.val.h₁.symm P = x.2.2)
    (iSupIndep_windowPieceImage Q Λ θ β N q t h hQ h₁ c)
    (windowIdem_mem_iSup_windowPiece Q Λ θ β N q t h hQ h₁ ψ B hB c e₀)
    (windowIdem_eq_zero_of_ne Q Λ θ β N q t h hQ h₁ ψ B hB c P D hBD e₀) hgood

end Categorification.Stendhal.CupCap
