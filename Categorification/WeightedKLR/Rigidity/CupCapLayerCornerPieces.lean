/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapCornerFiltrationOrthogonal
import Categorification.Algebra.EndCornerPieces

/-!
# Right orthogonality of a layer corner from pieces

Let `ψ` act on `V` with an idempotent `e`, and let `G ⊇ F` be `ψ`-stable. Suppose the layer
`G / F` contains independent `ψ`-stable pieces whose sum contains the image of `e`, and that `e`
kills the pieces that are not good. Then the corner of the layer is right orthogonal over a
quotient of the acting ring as soon as the corners of the good pieces are
(`kerKilled_layerCorner_of_pieces`). The two orthogonality statements are definitions
(`LayerPieceCornerOrthogonal`, `LayerCornerOrthogonal`) so that statements about concrete layers
do not elaborate the module structures again.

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
  {L : Type u} [AddCommGroup L] [Module Rb L]
  {G F : Submodule k V} (hG : ∀ g, ∀ v ∈ G, ψ g v ∈ G) (hF : ∀ g, ∀ v ∈ F, ψ g v ∈ F)
  {ι : Type*} [Finite ι] (P : ι → Submodule k (SubLayer G F))
  (hP : ∀ x, ∀ g : R, ∀ y ∈ P x, subLayerHom ψ hG hF g y ∈ P x)

/-- Right orthogonality of the corner of a stable submodule `B` of the layer, over the quotient
`Rb` of the acting ring. A definition, so that statements about concrete layers do not
elaborate the module structure again. -/
def LayerPieceCornerOrthogonal (B : Submodule k (SubLayer G F))
    (hB : ∀ g : R, ∀ y ∈ B, subLayerHom ψ hG hF g y ∈ B) : Prop :=
  letI := moduleOfKerKilled ρ hρ (endCornerSub (subLayerHom ψ hG hF)
    (subLayerHom ψ hG hF e) (subLayerHom_comm ψ hG hF e hcomm)
    (subLayerHom_one_mul ψ hG hF e hone) B hB)
    (ker_smul_submodule _ (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF))
  IsRightOrthogonal Rb L (endCornerSub (subLayerHom ψ hG hF)
    (subLayerHom ψ hG hF e) (subLayerHom_comm ψ hG hF e hcomm)
    (subLayerHom_one_mul ψ hG hF e hone) B hB)

/-- Right orthogonality of the corner of the layer `G / F`, over the quotient `Rb` of the acting
ring. -/
def LayerCornerOrthogonal : Prop :=
  letI := moduleOfKerKilled ρ hρ (LayerCorner ψ hG hF e hcomm hone)
    (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF)
  IsRightOrthogonal Rb L (LayerCorner ψ hG hF e hcomm hone)

include he in
/-- **The corner of a layer is right orthogonal when the corners of its good pieces are.** -/
theorem kerKilled_layerCorner_of_pieces (good : ι → Prop) (hind : iSupIndep P)
    (hεB : ∀ v, subLayerHom ψ hG hF e v ∈ ⨆ x, P x)
    (hkill : ∀ x, ¬ good x → ∀ y ∈ P x, subLayerHom ψ hG hF e y = 0)
    (hgood : ∀ x, good x →
      LayerPieceCornerOrthogonal ψ e he hcomm hone ρ hρ hV (L := L) hG hF (P x) (hP x)) :
    LayerCornerOrthogonal ψ e he hcomm hone ρ hρ hV (L := L) hG hF := by
  classical
  exact kerKilled_endCorner_of_iSupIndep (subLayerHom ψ hG hF) e he
    (subLayerHom_comm ψ hG hF e hcomm) (subLayerHom_one_mul ψ hG hF e hone) ρ hρ
    (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF) P hP hind hεB fun x =>
      if hx : good x then hgood x hx else
        kerKilled_endCornerSub_of_idem_eq_zero (subLayerHom ψ hG hF) e
          (subLayerHom_comm ψ hG hF e hcomm) (subLayerHom_one_mul ψ hG hF e hone) ρ hρ
          (layerCorner_ker_smul ψ e he hcomm hone ρ hV hG hF) (P x) (hP x) (hkill x hx)

end Categorification
