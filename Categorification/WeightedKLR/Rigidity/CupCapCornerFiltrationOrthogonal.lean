/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.CupCapTraceCutWindowTop
import Categorification.Algebra.ExtensionClosed

/-!
# Extension-closed properties of the corner of a filtered submodule

Let `ψ` act on `V` with an idempotent `e`, and let `H_0 ⊇ H_1 ⊇ ⋯ ⊇ H_n = 0` be submodules
preserved by `ψ`. Let `Orth` be a property of modules over a quotient of the acting ring that
kills the corner of `V`, closed under extensions. If the corners of the layers `H_c / H_{c+1}`
have it, so does the corner of `H_0` (`kerKilled_endCornerSub_of_filtration`).

In the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19, this passes from the
layers of the inner Mackey filtration of a suffix-fixed term to the window corner of the term.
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

include he hV in
/-- The kernel of `ρ` kills the corner of every layer of `ψ`-stable submodules. -/
theorem layerCorner_ker_smul {G F : Submodule k V} (hG : ∀ g, ∀ v ∈ G, ψ g v ∈ G)
    (hF : ∀ g, ∀ v ∈ F, ψ g v ∈ F) (a : R) (ha : ρ a = 0)
    (y : LayerCorner ψ hG hF e hcomm hone) : a • y = 0 := by
  obtain ⟨x, rfl⟩ := (endCornerLayerEquiv ψ hG hF e he hcomm hone).surjective y
  rw [← map_smul, ker_smul_layer ρ _ _ hV a ha x, map_zero]

variable {Orth : ∀ (G : Type u) [AddCommGroup G] [Module Rb G], Prop}
  (hOrth : ExtensionClosed Rb Orth)

include he hOrth in
/-- **An extension-closed property holds for the corner of a filtered submodule when it holds
for the corners of the layers.** -/
theorem kerKilled_endCornerSub_of_filtration (H : ℕ → Submodule k V)
    (hH : ∀ c, ∀ g, ∀ v ∈ H c, ψ g v ∈ H c) (hanti : ∀ c, H (c + 1) ≤ H c) (n : ℕ)
    (hn : H n = ⊥)
    (hlay : ∀ c, c < n →
      letI := moduleOfKerKilled ρ hρ (LayerCorner ψ (hH c) (hH (c + 1)) e hcomm hone)
        (layerCorner_ker_smul ψ e he hcomm hone ρ hV (hH c) (hH (c + 1)))
      Orth (LayerCorner ψ (hH c) (hH (c + 1)) e hcomm hone)) :
    letI := moduleOfKerKilled ρ hρ (endCornerSub ψ (ψ e) hcomm hone (H 0) (hH 0))
      (ker_smul_submodule _ hV)
    Orth (endCornerSub ψ (ψ e) hcomm hone (H 0) (hH 0)) := by
  refine hOrth.kerKilled_of_filtration_zero hV
    (fun c => endCornerSub ψ (ψ e) hcomm hone (H c) (hH c))
    (fun c => endCornerSub_mono ψ (ψ e) hcomm hone (hanti c)) n ?_ fun c hc => ?_
  · ext x
    rw [mem_endCornerSub, hn, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => EndCornerPart.ext h, fun h => by rw [h]; rfl⟩
  · exact hOrth.kerKilled_of_linearEquiv _ _
      (endCornerLayerEquiv ψ (hH c) (hH (c + 1)) e he hcomm hone).symm (hlay c hc)

end Categorification
