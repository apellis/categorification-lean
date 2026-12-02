/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.AddRed
import Categorification.WeightedKLR.RedStrands.CyclotomicProjection
import Categorification.WeightedKLR.RedStrands.OrderProjection

/-!
# The wrapped label-two divided idempotent

Webster, arXiv:1309.3796v3, §7.1, Lemma 7.3 and (7.23). Inserting the first red strand
and appending the second changes the index of the first black position from zero to one.
The reflection used for right projectives reverses the dot and crossing.
-/

noncomputable section

namespace Categorification.Stendhal.TwoRedErase

open KLR KLRAlgebra
open StendhalAlgebraAllOrders

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

variable {k I : Type} [Field k] [DecidableEq I]
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin 2 → I →₀ ℕ) (ν : Multiset I)

local notation "Λ₀" => (Λ ∘ Fin.castSucc : Fin 1 → I →₀ ℕ)
local notation "A₁" => StendhalAlgebraAllOrders k Q Λ ν
local notation "E₁" => redOrderedIdem k Q Λ ν
local notation "proj₀" => SingleRed.mk Q Λ₀ ν
local notation "proj₁" => (AlgHom.comp (TensorProductAlgebra.mk Q Λ ν) (orderProjection Q Λ ν))

private theorem appendRed_projected_cross_dot_idem
    (s : Seq (stendhalWeight 1 ν))
    (a : Fin (Multiset.card (stendhalWeight 1 ν))) (j : ℕ)
    (hj : j + 1 < Multiset.card (stendhalWeight 1 ν)) :
    (appendRed Q Λ ν (proj₀ (StendhalAlgebraAllOrders.ψ j *
        StendhalAlgebraAllOrders.x a * StendhalAlgebraAllOrders.e s))).val =
      proj₁ (StendhalAlgebraAllOrders.ψ j *
        StendhalAlgebraAllOrders.x (appendRedPosition a) * StendhalAlgebraAllOrders.e (appendRedLoading s)) := by
  let f := appendRedAllOrders Q Λ ν
  let s' := appendRedLoading s
  let a' := appendRedPosition (ℓ := 1) a
  let t : A₁ := (f 1).val
  have hx : Commute (StendhalAlgebraAllOrders.x a' : A₁) (StendhalAlgebraAllOrders.e s') :=
    (show Commute (KLRAlgebra.x a' : KLRAlgebra k (stendhalQ Q Λ) (stendhalWeight 2 ν))
        (KLRAlgebra.e s') from KLRAlgebra.x_mul_e a' s').map (StendhalAlgebraAllOrders.ofKLR k Q Λ ν)
  have hp₁ : ((StendhalAlgebraAllOrders.ψ j *
      StendhalAlgebraAllOrders.x a' * StendhalAlgebraAllOrders.e s' : A₁)) * E₁ =
      StendhalAlgebraAllOrders.ψ j * StendhalAlgebraAllOrders.x a' *
        StendhalAlgebraAllOrders.e s' := by
    rw [mul_assoc, e_mul_redOrderedIdem, ite_eq_left ((appendRedLoading_ordered_iff s).2 (SingleRed.ordered ν s))]
  change TensorProductAlgebra.mk Q Λ ν
    (appendRedStendhalValue Q Λ ν (SingleRed.orderedEquiv Q Λ₀ ν _)) =
      TensorProductAlgebra.mk Q Λ ν (orderProjection Q Λ ν _)
  congr 1
  apply Subtype.ext
  rw [appendRedStendhalValue_val]
  change (f _).val = _ * E₁
  rw [hp₁]
  change (appendRedAllOrders Q Λ ν (StendhalAlgebraAllOrders.ψ j *
    StendhalAlgebraAllOrders.x a * StendhalAlgebraAllOrders.e s)).val =
      StendhalAlgebraAllOrders.ψ j * StendhalAlgebraAllOrders.x a' * StendhalAlgebraAllOrders.e s'
  rw [map_mul, map_mul, KLR.Corner.val_mul, KLR.Corner.val_mul,
    appendRedAllOrders_e, appendRedAllOrders_ψ Q Λ ν j hj, appendRedAllOrders_x]
  have he : t * (StendhalAlgebraAllOrders.e s' : A₁) =
      StendhalAlgebraAllOrders.e s' := by
    rw [← appendRedAllOrders_e]
    change (f 1).val * (f (StendhalAlgebraAllOrders.e s)).val = _
    rw [← KLR.Corner.val_mul, ← map_mul, one_mul]
  change (StendhalAlgebraAllOrders.ψ j * t) *
    (StendhalAlgebraAllOrders.x a' * t) * StendhalAlgebraAllOrders.e s' = _
  rw [mul_assoc, mul_assoc (StendhalAlgebraAllOrders.x a'), he, hx.eq,
    mul_assoc (StendhalAlgebraAllOrders.ψ j), ← mul_assoc t, he, ← hx.eq, ← mul_assoc]

section LabelTwo
variable (q : Unit → Unit → MvPolynomial (Fin 2) k) (w : Fin 2 → Unit →₀ ℕ)

local notation "d₂" => ([((), 2)] : List (Unit × ℕ))
local notation "ν₂" => (expandDiv d₂ : Multiset Unit)
local notation "s₂" => KLRAlgebra.Seq.ofList (expandDiv d₂) rfl
local notation "π" => CycKLR.mk k q (fun i => Polynomial.X ^ w 0 i) ν₂
local notation "x₀" => (KLRAlgebra.x (⟨0, by decide⟩ : Fin (Multiset.card ν₂)) : KLRAlgebra k q ν₂)

/-- For the two-strand divided word of the label-two coevaluation, the wrapped projector
is represented by `ψ₁ x₁ e`, with `e` the idempotent of the wrap loading
(Webster, arXiv:1309.3796v3, §7.1, Lemma 7.3 and (7.23)). -/
theorem wrapLabelTwoIdem_eq_cross_dot :
    (appendRed q w ν₂ (SingleRed.cyclotomicProjection q (w ∘ Fin.castSucc) ν₂
      (π (hflip (divIdem s₂ (blocksDiv d₂ 0)))))).val =
      (TensorProductAlgebra.mk q w ν₂) (orderProjection q w ν₂
        (StendhalAlgebraAllOrders.ψ 1 * (StendhalAlgebraAllOrders.x ⟨1, by decide⟩ *
           StendhalAlgebraAllOrders.e (appendRedLoading (SingleRed.insertWord ν₂ s₂))))) := by
  have hB : (divIdem s₂ (blocksDiv d₂ 0) : KLRAlgebra k q ν₂) = (x₀ * KLRAlgebra.ψ 0) * KLRAlgebra.e s₂ := by
    change divIdem s₂ [(0,2)] = _
    rw [divIdem, blocksElt_cons, blocksElt_nil, mul_one, blockElt_two (by decide : 0 + 1 < Multiset.card ν₂)]
  have hswap : (KLRAlgebra.e s₂ : KLRAlgebra k q ν₂) * KLRAlgebra.ψ 0 =
      KLRAlgebra.ψ 0 * KLRAlgebra.e s₂ :=
    KLRAlgebra.e_mul_ψ_of_eq (by decide) (Subsingleton.elim _ _)
  rw [hB, hflip_mul, hflip_mul, hflip_e, hflip_x, hflip_ψ,
    ← mul_assoc, hswap, mul_assoc, KLRAlgebra.e_mul_x, ← mul_assoc]
  rw [show SingleRed.cyclotomicProjection q (w ∘ Fin.castSucc) ν₂
    (π (KLRAlgebra.ψ 0 * x₀ * KLRAlgebra.e s₂)) =
      SingleRed.insertRed q (w ∘ Fin.castSucc) ν₂ (KLRAlgebra.ψ 0 * x₀ * KLRAlgebra.e s₂) from
      CycKLR.lift_mk _ _ _]
  simp only [map_mul (SingleRed.insertRed q (w ∘ Fin.castSucc) ν₂)]
  rw [SingleRed.insertRed_ψ q (w ∘ Fin.castSucc) ν₂ 0 (by decide),
    SingleRed.insertRed_x, SingleRed.insertRed_e, ← map_mul, ← map_mul]
  have h := appendRed_projected_cross_dot_idem q w ν₂
    (SingleRed.insertWord ν₂ s₂) (SingleRed.blackPos ν₂ ⟨0, by decide⟩) 1 (by decide)
  have ha : appendRedPosition (ℓ := 1) (SingleRed.blackPos ν₂ ⟨0, by decide⟩) =
      (⟨1, by decide⟩ : Fin (Multiset.card (stendhalWeight 2 ν₂))) := Fin.ext rfl
  simpa only [AlgHom.comp_apply, mul_assoc, Nat.zero_add, ha] using h
end LabelTwo

end Categorification.Stendhal.TwoRedErase
