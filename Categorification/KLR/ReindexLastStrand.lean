/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Reindex
import Categorification.KLR.CyclotomicAction.Induction
import Categorification.KLR.ConcatAssoc
import Categorification.Algebra.TensorNonUnitalMap

/-!
# Reindexing and the last-strand inclusion

For an injection of labels `f : J → I`, the reindexing `R(β) ≅ R(β.map f)` of KLR algebras
(`KLRAlgebra.reindexEquiv`) takes the last-strand inclusion of colour `i` to the last-strand
inclusion of colour `f i` (`KLRAlgebra.reindexEquiv_lastIncl`), and likewise for the cyclotomic
quotients (`CycKLR.reindexEquiv_lastEmb`; Kang–Kashiwara, arXiv:1102.4677v4, §4.2). This is used
to move induction functors along the reindexings of the copies of `g^{⊕n}` (Webster,
arXiv:1309.3796v3, Corollary 5.27).
-/

namespace Categorification.KLR

open CyclotomicAction

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {k : Type*} [CommRing k] {f : J → I}
  (hf : Function.Injective f) (Q : I → I → MvPolynomial (Fin 2) k)

namespace KLRAlgebra

/-- **Reindexing takes the last-strand inclusion of colour `i` to that of colour `f i`.** -/
theorem reindexEquiv_lastIncl (i : J) {β δ : Multiset J} (h : {i} + β = δ)
    (h' : {f i} + β.map f = δ.map f) (r : KLRAlgebra k (fun a b => Q (f a) (f b)) β) :
    reindexEquiv hf Q δ (lastIncl _ i h r) = lastIncl Q (f i) h' (reindexEquiv hf Q β r) := by
  let F : KLRAlgebra k (fun a b => Q (f a) (f b)) β →ₗ[k] KLRAlgebra k Q (δ.map f) :=
    (reindexEquiv hf Q δ).toLinearMap ∘ₗ (lastIncl (fun a b => Q (f a) (f b)) i h).linear
  let G : KLRAlgebra k (fun a b => Q (f a) (f b)) β →ₗ[k] KLRAlgebra k Q (δ.map f) :=
    (lastIncl Q (f i) h').linear ∘ₗ (reindexEquiv hf Q β).toLinearMap
  have hF : ∀ r, F r = reindexEquiv hf Q δ (lastIncl (fun a b => Q (f a) (f b)) i h r) :=
    fun _ => rfl
  have hG : ∀ r, G r = lastIncl Q (f i) h' (reindexEquiv hf Q β r) := fun _ => rfl
  have he : ∀ s, F (e s) = G (e s) := fun s => by
    obtain ⟨t, ht, hl⟩ := (isLeftBlock_lastIncl (Q := (fun a b => Q (f a) (f b))) i h).e_eq s
    obtain ⟨t', ht', hl'⟩ := (isLeftBlock_lastIncl (Q := Q) (f i) h').e_eq (Seq.map f s)
    rw [hF, hG, ht, reindexEquiv_e, reindexEquiv_e, ht']
    congr 1
    refine Labels.unique (fun c => ?_) hl'
    change f (t.1 (Fin.cast _ c)) = _
    rw [hl (Fin.cast _ c)]
    simp only [Fin.val_cast, Multiset.card_map]
    split_ifs <;> rfl
  have h1 : F 1 = G 1 := by
    rw [← sum_e, map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => he s
  have key : F = G := by
    refine ext_of_mul F G (fun a b => by rw [hF, hF, hF, map_mul, map_mul])
      (fun a b => by rw [hG, hG, hG, map_mul, map_mul]) h1 he (fun a => ?_) (fun l hl => ?_)
    · rw [hF, (isLeftBlock_lastIncl (Q := fun a b => Q (f a) (f b)) i h).x_eq, map_mul, ← hF,
        h1, hG (x a), hG 1, map_one, reindexEquiv_x, reindexEquiv_x,
        (isLeftBlock_lastIncl (Q := Q) (f i) h').x_eq]
      congr 2
    · rw [hF, (isLeftBlock_lastIncl (Q := fun a b => Q (f a) (f b)) i h).ψ_eq l hl, map_mul,
        ← hF, h1, hG (ψ l), hG 1, map_one, reindexEquiv_ψ, reindexEquiv_ψ,
        (isLeftBlock_lastIncl (Q := Q) (f i) h').ψ_eq l (by rw [Multiset.card_map]; exact hl)]
  exact LinearMap.congr_fun key r

end KLRAlgebra

namespace CycKLR

/-- **Reindexing cyclotomic quotients takes `lastEmb` of colour `i` to `lastEmb` of colour
`f i`.** -/
theorem reindexEquiv_lastEmb (a : I → Polynomial k) (i : J) {β δ : Multiset J}
    (h : {i} + β = δ) (h' : {f i} + β.map f = δ.map f)
    (z : CycKLR k (fun a b => Q (f a) (f b)) (a ∘ f) β) :
    reindexEquiv hf Q δ a (lastEmb _ (a ∘ f) i h z) =
      lastEmb Q a (f i) h' (reindexEquiv hf Q β a z) := by
  obtain ⟨r, rfl⟩ := mk_surjective z
  rw [lastEmb_mk, reindexEquiv_mk, reindexEquiv_mk, lastEmb_mk,
    KLRAlgebra.reindexEquiv_lastIncl]

end CycKLR

end Categorification.KLR
