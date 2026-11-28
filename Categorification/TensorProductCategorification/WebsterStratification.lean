/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.IdempotentStandardStratification
import Categorification.TensorProductCategorification.WebsterStratumMono
import Categorification.WeightedKLR.RedStrands.PhiStandardLayers

/-!
# The standard stratification of `T^λ_ν`-modules

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Corollary 5.27, in the form of I. Losev, B. Webster, arXiv:1303.1336v3, Definition 2.1: the
category of `T^λ_ν`-modules is stratified by the loading idempotents `e(s)` of the red-ordered
loadings `s`, labelled by their black counts (Webster's order, §5.1).

* `hasStandardQuotients_leftStandard`: hypothesis (K) of `IdempotentStratification.lean` holds
  with the left standard modules `S_s = T^λ e(s) / U_s` (Webster, Definition 5.1): a simple module
  `L` with `e(s) L ≠ 0` and the black count of `s` maximal in the label support of `L` is a
  quotient of `S_s`. Hence every simple module has a greatest label.
* `websterSimpleLabelling`: the labelling of the simple `T^λ_ν`-modules.
* `websterStandardStratification`: the `StandardStratification` of Definition 2.1. The exactness
  of `Δ_ξ` is `preservesMonomorphisms_standardizationOfStratum` (Webster, Proposition 5.7). The
  remaining inputs are the finiteness of the set of simple modules, the projective covers
  `P(λ) ⟶ L(λ)` and `P_ξ(λ) ⟶ π_ξ L(λ)`, and the condition on projectives (`exists_epi`, the
  standard filtration of `P(λ)` in Webster's proof of Corollary 5.27).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open Stendhal StendhalAlgebra KLR CategoryTheory Limits

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {ν : Multiset I}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)

local notation "A" => TensorProductAlgebra k Q Λ ν

/-- The left standard module `S_s` of a red-ordered loading, as an object of `T^λ_ν`-mod. -/
abbrev loadingStandard (s : {s : Seq (stendhalWeight ℓ ν) // IsRedOrdered s}) :
    ModuleCat.{0} A :=
  ModuleCat.of A (leftStandard Q Λ s.1 s.2)

/-- **Hypothesis (K) for `T^λ_ν`** (Webster, arXiv:1309.3796v3, §5.1–5.2): `S_s` is supported
in the black counts `≤ β(s)`, and a simple module `L` with `e(s) L ≠ 0` and `β(s)` maximal in
its label support is a quotient of `S_s` (by the universal property of `S_s`,
`leftStandardLift`). -/
theorem hasStandardQuotients_leftStandard :
    HasStandardQuotients (loadingIdem Q Λ (ν := ν)) loadingCount (loadingStandard Q Λ) where
  supportedIn_Iic s := supportedIn_iff.2 fun t ht m =>
    seqIdem_smul_leftStandard_eq_zero_of_not_stendhalLE s.2 t.2 (fun h => ht fun r i => h r i) m
  exists_epi s L hL hm hmax := by
    have : IsSimpleModule A L := (simple_iff_isSimpleModule' L).1 hL
    obtain ⟨m, hm⟩ := hm
    have hkill : ∀ (t : Seq (stendhalWeight ℓ ν)) (ht : IsRedOrdered t) (a : A),
        StendhalLT s.1 t → (seqIdem Q Λ t ht * a) • (loadingIdem Q Λ s • m) = 0 := by
      intro t ht a hst
      rw [mul_smul]
      by_contra hne
      exact hst.2 (hmax.2 ⟨⟨t, ht⟩, rfl, _, hne⟩ fun r i => hst.1 r i)
    have hez : seqIdem Q Λ s.1 s.2 • (loadingIdem Q Λ s • m) = loadingIdem Q Λ s • m := by
      rw [← mul_smul]
      exact congrArg (· • m) (seqIdem_mul_self Q Λ s.1 s.2)
    let f := leftStandardLift (Z := L) s.1 s.2 (loadingIdem Q Λ s • m) hkill
    refine ⟨ModuleCat.ofHom f, (ModuleCat.epi_iff_surjective _).2 ?_⟩
    have hr : LinearMap.range f = ⊤ := by
      refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun h => hm ?_
      have : f (leftStandardUnit Q Λ s.1 s.2) ∈ LinearMap.range f := LinearMap.mem_range_self _ _
      rw [h, Submodule.mem_bot, leftStandardLift_unit s.1 s.2 _ hez hkill] at this
      exact this
    exact LinearMap.range_eq_top.1 hr

/-- The idempotents of the red-ordered loadings sum to one. -/
theorem sum_loadingIdem :
    ∑ s, loadingIdem Q Λ (ν := ν) s = 1 :=
  sum_seqIdem_eq_one ℓ ν Q Λ

/-- **The labelling of the simple `T^λ_ν`-modules** by the greatest black count of their
support, from hypothesis (K) (`hasStandardQuotients_leftStandard`); `hfin` is the finiteness of
the set of simple modules. -/
abbrev websterSimpleLabelling (hfin : Finite (SimpleLabel A)) :=
  simpleLabelling (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) hfin

/-- **The standard stratification of `T^λ_ν`-modules** (Webster, arXiv:1309.3796v3,
Corollary 5.27; Losev–Webster, arXiv:1303.1336v3, Definition 2.1), for `Q` satisfying
`KLRSymm`. The functors `π_ξ`, `Δ_ξ ⊣ π_ξ` and the exactness of `Δ_ξ`
(`preservesMonomorphisms_standardizationOfStratum`, Webster's Proposition 5.7) are proved; the
inputs are the finiteness of the set of simple modules (`hfin`), the projective covers and the
condition on projectives (`exists_epi`). -/
def websterStandardStratification (hQ : KLRSymm Q) (hfin : Finite (SimpleLabel A))
    (proj : SimpleLabel A → ModuleCat.{0} A) (projCover : ∀ l, proj l ⟶ l.simple)
    (isProjectiveCover : ∀ l, IsProjectiveCover (projCover l))
    (subProj : ∀ l, ModuleCat.{0} (StratumCorner (loadingCount (ν := ν))
      (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l).1
      (orthogonalIdempotents_loadingIdem Q Λ)))
    (subProjCover : ∀ l, subProj l ⟶ (labelStratumQuotient (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) hfin (orthogonalIdempotents_loadingIdem Q Λ) _).obj
        ⟨l.simple, (websterSimpleLabelling Q Λ hfin).le_simple l⟩)
    (isSubProjectiveCover : ∀ l, IsProjectiveCover (subProjCover l))
    (exists_epi : ∀ l, ∃ f : proj l ⟶ ((labelStandardization (sum_loadingIdem Q Λ)
        (hasStandardQuotients_leftStandard Q Λ) hfin (orthogonalIdempotents_loadingIdem Q Λ)
        (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l)).obj
          (subProj l)).obj,
      Epi f ∧ HasFiltration (fun X => ∃ l',
        greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l <
          greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ) l' ∧
        Nonempty (X ≅ ((labelStandardization (sum_loadingIdem Q Λ)
          (hasStandardQuotients_leftStandard Q Λ) hfin (orthogonalIdempotents_loadingIdem Q Λ)
          (greatestLabel (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
            l')).obj (subProj l')).obj)) (kernel f)) :
    haveI := isSerreClass_simpleLabelling_le (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) hfin (orthogonalIdempotents_loadingIdem Q Λ).idem
    haveI := fun ξ => isSerreClass_simpleLabelling_ltIn (sum_loadingIdem Q Λ)
      (hasStandardQuotients_leftStandard Q Λ) hfin (orthogonalIdempotents_loadingIdem Q Λ).idem ξ
    StandardStratification (websterSimpleLabelling Q Λ hfin) :=
  haveI := isSerreClass_simpleLabelling_le (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) hfin (orthogonalIdempotents_loadingIdem Q Λ).idem
  haveI := fun ξ => isSerreClass_simpleLabelling_ltIn (sum_loadingIdem Q Λ)
    (hasStandardQuotients_leftStandard Q Λ) hfin (orthogonalIdempotents_loadingIdem Q Λ).idem ξ
  idempotentStandardStratification (sum_loadingIdem Q Λ) (hasStandardQuotients_leftStandard Q Λ)
    hfin (orthogonalIdempotents_loadingIdem Q Λ)
    (fun ξ => preservesMonomorphisms_standardizationOfStratum Λ hQ ν ξ.1)
    proj projCover isProjectiveCover subProj subProjCover isSubProjectiveCover exists_epi

end Categorification.TensorProductCategorification
