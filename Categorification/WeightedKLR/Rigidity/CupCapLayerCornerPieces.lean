/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapCornerFiltrationOrthogonal
import Categorification.Algebra.EndCornerPieces
import Categorification.Algebra.EndCornerImage

/-!
# Extension-closed properties of a layer corner from pieces

Let `ψ` act on `V` with an idempotent `e`, and let `G ⊇ F` be `ψ`-stable. Suppose the layer
`G / F` contains independent `ψ`-stable pieces whose sum contains the image of `e`, and that `e`
kills the pieces that are not good. Then a property `Orth` of modules over a quotient of the
acting ring that is closed under extensions holds for the corner of the layer as soon as it holds
for the corners of the good pieces (`kerKilled_layerCorner_of_pieces`). The two statements are
definitions (`LayerPieceCornerSatisfies`, `LayerCornerSatisfies`) so that statements about
concrete layers do not elaborate the module structures again. Any property holds for the corner of
the image of a map `u` along which the action is intertwined when it holds for every surjective
image of the source, linear along `ρ` and with the kernel of `v ↦ e u(v)`
(`layerPieceCornerSatisfies_range`).

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, the layers are those of
the inner Mackey filtration of a suffix-fixed term, the pieces are their window-induced pieces,
and the good ones have the prefix loading of the window.
-/

universe u

noncomputable section

namespace Categorification

open IsRightOrthogonal

variable {k : Type*} [CommRing k] {R Rb : Type u} [Ring R] [Ring Rb] {V : Type u}
  [AddCommGroup V] [Module k V] (ψ : R →ₙ+* Module.End k V)
  (e : R) (he : e * e = e) (hcomm : ∀ g, ψ e * ψ g = ψ g * ψ e) (hone : ψ 1 * ψ e = ψ e)
  (ρ : R →+* Rb) (hρ : Function.Surjective ρ)
  (hV : ∀ a, ρ a = 0 → ∀ x : EndCornerPart ψ (ψ e) hcomm hone, a • x = 0)
  {Orth : ∀ (G : Type u) [AddCommGroup G] [Module Rb G], Prop}
  (hOrth : ExtensionClosed Rb Orth)
  {G F : Submodule k V} (hG : ∀ g, ∀ v ∈ G, ψ g v ∈ G) (hF : ∀ g, ∀ v ∈ F, ψ g v ∈ F)
  {ι : Type*} [Finite ι] (P : ι → Submodule k (SubLayer G F))
  (hP : ∀ x, ∀ g : R, ∀ y ∈ P x, subLayerHom ψ hG hF g y ∈ P x)

/-- The property `Orth` of the corner of a stable submodule `B` of the layer, over the quotient
`Rb` of the acting ring. A definition, so that statements about concrete layers do not
elaborate the module structure again. -/
def LayerPieceCornerSatisfies (B : Submodule k (SubLayer G F))
    (hB : ∀ g : R, ∀ y ∈ B, subLayerHom ψ hG hF g y ∈ B) : Prop :=
  letI := moduleOfKerKilled ρ hρ (endCornerSub (subLayerHom ψ hG hF)
    (subLayerHom ψ hG hF e) (subLayerHom_comm ψ hG hF e hcomm)
    (subLayerHom_one_mul ψ hG hF e hone) B hB)
    (ker_smul_submodule _ (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF))
  Orth (endCornerSub (subLayerHom ψ hG hF)
    (subLayerHom ψ hG hF e) (subLayerHom_comm ψ hG hF e hcomm)
    (subLayerHom_one_mul ψ hG hF e hone) B hB)

/-- The property `Orth` of the corner of the layer `G / F`, over the quotient `Rb` of the acting
ring. -/
def LayerCornerSatisfies : Prop :=
  letI := moduleOfKerKilled ρ hρ (LayerCorner ψ hG hF e hcomm hone)
    (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF)
  Orth (LayerCorner ψ hG hF e hcomm hone)

include he hOrth in
/-- **An extension-closed property holds for the corner of a layer when it holds for the corners
of its good pieces.** -/
theorem kerKilled_layerCorner_of_pieces (good : ι → Prop) (hind : iSupIndep P)
    (hεB : ∀ v, subLayerHom ψ hG hF e v ∈ ⨆ x, P x)
    (hkill : ∀ x, ¬ good x → ∀ y ∈ P x, subLayerHom ψ hG hF e y = 0)
    (hgood : ∀ x, good x →
      LayerPieceCornerSatisfies ψ e he hcomm hone ρ hρ hV (Orth := Orth) hG hF (P x) (hP x)) :
    LayerCornerSatisfies ψ e he hcomm hone ρ hρ hV (Orth := Orth) hG hF := by
  classical
  exact kerKilled_endCorner_of_iSupIndep (subLayerHom ψ hG hF) e he
    (subLayerHom_comm ψ hG hF e hcomm) (subLayerHom_one_mul ψ hG hF e hone) ρ hρ
    (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF) hOrth P hP hind hεB fun x =>
      if hx : good x then hgood x hx else
        kerKilled_endCornerSub_of_idem_eq_zero (subLayerHom ψ hG hF) e
          (subLayerHom_comm ψ hG hF e hcomm) (subLayerHom_one_mul ψ hG hF e hone) ρ hρ
          (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF) hOrth (P x) (hP x) (hkill x hx)

/-- The property of the corner of a piece depends only on the piece. -/
theorem layerPieceCornerSatisfies_congr {B B' : Submodule k (SubLayer G F)} (h : B = B')
    (hB : ∀ g : R, ∀ y ∈ B, subLayerHom ψ hG hF g y ∈ B)
    (hB' : ∀ g : R, ∀ y ∈ B', subLayerHom ψ hG hF g y ∈ B')
    (hBo : LayerPieceCornerSatisfies ψ e he hcomm hone ρ hρ hV (Orth := Orth) hG hF B hB) :
    LayerPieceCornerSatisfies ψ e he hcomm hone ρ hρ hV (Orth := Orth) hG hF B' hB' := by
  subst h
  exact hBo

/-- **The corner of the image of an intertwining map.** Let `u : J → G/F` intertwine maps
`a(g)` of `J` with the action. The corner of the image of `u` has the property `Orth` if every
surjective image `φ` of `J`, linear along `ρ` and with the kernel of `v ↦ e u(v)`, has it. -/
theorem layerPieceCornerSatisfies_range {J : Type*} [AddCommGroup J] [Module k J]
    (u : J →ₗ[k] SubLayer G F)
    (hB : ∀ g : R, ∀ y ∈ LinearMap.range u, subLayerHom ψ hG hF g y ∈ LinearMap.range u)
    (a : R → J → J) (hu : ∀ g v, subLayerHom ψ hG hF g (u v) = u (a g v))
    (hcrit : ∀ (P : Type u) [AddCommGroup P] [Module Rb P] (φ : J →+ P),
      Function.Surjective φ → (∀ g v, φ (a g v) = ρ g • φ v) →
      (∀ v, φ v = 0 ↔ u (a e v) = 0) → Orth P) :
    LayerPieceCornerSatisfies ψ e he hcomm hone ρ hρ hV (Orth := Orth) hG hF
      (LinearMap.range u) hB := by
  have hk : ∀ a, ρ a = 0 → ∀ x : endCornerSub (subLayerHom ψ hG hF)
      (subLayerHom ψ hG hF e) (subLayerHom_comm ψ hG hF e hcomm)
      (subLayerHom_one_mul ψ hG hF e hone) (LinearMap.range u) hB, a • x = 0 :=
    ker_smul_submodule _ (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF)
  let _ := moduleOfKerKilled ρ hρ (endCornerSub (subLayerHom ψ hG hF)
    (subLayerHom ψ hG hF e) (subLayerHom_comm ψ hG hF e hcomm)
    (subLayerHom_one_mul ψ hG hF e hone) (LinearMap.range u) hB) hk
  let φ := endCornerImageMap (subLayerHom ψ hG hF) e (subLayerHom_comm ψ hG hF e hcomm)
    (subLayerHom_one_mul ψ hG hF e hone) u hB he
  refine hcrit _ φ (endCornerImageMap_surjective _ _ _ _ u hB he) (fun g v => ?_) (fun v => ?_)
  · exact (endCornerImageMap_act _ _ _ _ u hB he a hu g v).trans
      (moduleOfKerKilled_smul ρ hρ _ hk g (φ v)).symm
  · exact (endCornerImageMap_eq_zero_iff _ _ _ _ u hB he v).trans (by rw [hu])

end Categorification
