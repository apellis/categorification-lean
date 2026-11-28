/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.WebsterWeightStratification
import Categorification.WeightedKLR.RedStrands.Vacuum

/-!
# The vacuum stratum of Webster's tensor product categorification

I. Losev, B. Webster, *On uniqueness of tensor products of irreducible categorifications*,
arXiv:1303.1336v3, §3.2, condition (TPC2): the stratum of the root tuple `0` at the weight
`ν = 0` (no black strands) is equivalent to finite-dimensional vector spaces. For Webster's
algebras (B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Corollary 5.22 for the stratification) this is the statement that `T^λ_0 ≅ k`
(`tensorProductAlgebraZeroEquiv`) and that at `ν = 0` every label is the root tuple `0`, so
that the stratum of `0` is the whole category.

## Main definitions and results

* `SimpleLabelling.isZero_of_lt`, `SimpleLabelling.isoModSerre_le_isomorphisms`: if no label
  lies strictly below `ξ` and every nonzero object has a simple subquotient, then `C_{<ξ}` is
  zero and the isomorphisms modulo `C_{<ξ}` are isomorphisms.
* `StandardStratification.subEquivLe`: then the stratum `C_ξ` is `C_{≤ξ}`.
* `StandardStratification.subEquivOfForallEq`: if every label is `ξ`, the stratum `C_ξ` is `C`.
* `exists_isSimpleSubquotient_fg`: a nonzero finitely generated module has a simple
  subquotient.
* `countTuple_zero`, `websterTupleLabelling_rho_eq_zero`: at `ν = 0` every label is `0`.
* `websterVacuumStratumEquiv`: the stratum of `0` of `websterTupleStratification` at `ν = 0` is
  equivalent to `FGModuleCat k`.
* `websterVacuumWeightSpaceEquiv`: a weight space whose only block has no black strands is
  equivalent to `FGModuleCat k`.
* `websterWeightVacuumStratumEquiv`: the same for the weight-space stratification
  `websterWeightStratification` at a weight whose block is `0`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TensorProductCategorification

open CategoryTheory Limits Stendhal StendhalAlgebra KLR

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe w v u v' u'

/-! ### Strata with no smaller labels -/

namespace SimpleLabelling

variable {C : Type u} [Category.{v} C] [Abelian C] {Ξ : Type w} [PartialOrder Ξ]
  (σ : SimpleLabelling C Ξ)

/-- If no label lies strictly below `ξ` and every nonzero object has a simple subquotient,
then every object of `C_{<ξ}` is zero. -/
theorem isZero_of_lt (ξ : Ξ) (hlt : ∀ l, ¬ σ.ρ l < ξ)
    (hsimple : ∀ X : C, ¬ IsZero X → ∃ L, IsSimpleSubquotient L X) {X : C} (hX : σ.lt ξ X) :
    IsZero X := by
  by_contra h
  obtain ⟨L, hL⟩ := hsimple X h
  obtain ⟨l, hl, -⟩ := hX L hL
  exact hlt l hl

/-- If no label lies strictly below `ξ` and every nonzero object has a simple subquotient,
the isomorphisms modulo `C_{<ξ}` in `C_{≤ξ}` are the isomorphisms. -/
theorem isoModSerre_le_isomorphisms (ξ : Ξ) [(σ.le ξ).IsSerreClass] [(σ.ltIn ξ).IsSerreClass]
    (hlt : ∀ l, ¬ σ.ρ l < ξ)
    (hsimple : ∀ X : C, ¬ IsZero X → ∃ L, IsSimpleSubquotient L X) :
    (σ.ltIn ξ).isoModSerre ≤ MorphismProperty.isomorphisms _ := by
  intro X Y f hf
  have h0 : ∀ Z, σ.ltIn ξ Z → IsZero Z := fun Z hZ =>
    (isZero_fullSubcategory_iff _).2 (σ.isZero_of_lt ξ hlt hsimple hZ)
  have : Mono f := Preadditive.mono_of_isZero_kernel f (h0 _ hf.1)
  have : Epi f := Preadditive.epi_of_isZero_cokernel f (h0 _ hf.2)
  exact isIso_of_mono_of_epi f

/-- If every label is at most `ξ`, every object lies in `C_{≤ξ}`. -/
theorem le_of_forall_le (ξ : Ξ) (hle : ∀ l, σ.ρ l ≤ ξ) (X : C) : σ.le ξ X := by
  intro L hL
  obtain ⟨l, ⟨e⟩⟩ := σ.exists_iso L hL.1
  exact ⟨l, hle l, ⟨e⟩⟩

/-- If every label is at most `ξ`, the inclusion of `C_{≤ξ}` is essentially surjective. -/
theorem essSurj_ι_le (ξ : Ξ) (hle : ∀ l, σ.ρ l ≤ ξ) : (σ.le ξ).ι.EssSurj :=
  ⟨fun X => ⟨⟨X, σ.le_of_forall_le ξ hle X⟩, ⟨Iso.refl _⟩⟩⟩

/-- If every label is at most `ξ`, `C_{≤ξ}` is all of `C`. -/
def leEquivOfForallLe (ξ : Ξ) (hle : ∀ l, σ.ρ l ≤ ξ) : (σ.le ξ).FullSubcategory ≌ C :=
  haveI := σ.essSurj_ι_le ξ hle
  haveI : (σ.le ξ).ι.IsEquivalence := {}
  (σ.le ξ).ι.asEquivalence

end SimpleLabelling

namespace StandardStratification

variable {C : Type u} [Category.{v} C] [Abelian C] {Ξ : Type w} [PartialOrder Ξ]
  {σ : SimpleLabelling C Ξ} [∀ ξ, (σ.le ξ).IsSerreClass] [∀ ξ, (σ.ltIn ξ).IsSerreClass]
  (S : StandardStratification.{w, v, u, v', u'} σ)

/-- **A stratum with no smaller labels is `C_{≤ξ}`**: if no label lies strictly below `ξ` and
every nonzero object has a simple subquotient, the localization `π_ξ` of `C_{≤ξ}` at the
isomorphisms modulo `C_{<ξ}` (which are isomorphisms) is an equivalence. -/
def subEquivLe (ξ : Ξ) (hlt : ∀ l, ¬ σ.ρ l < ξ)
    (hsimple : ∀ X : C, ¬ IsZero X → ∃ L, IsSimpleSubquotient L X) :
    S.Sub ξ ≌ (σ.le ξ).FullSubcategory :=
  haveI := S.isLocalization ξ
  haveI := Functor.IsLocalization.for_id _ (σ.isoModSerre_le_isomorphisms ξ hlt hsimple)
  Localization.uniq (S.π ξ) (𝟭 _) (σ.ltIn ξ).isoModSerre

/-- **If every label is `ξ`, the stratum `C_ξ` is `C`**, provided every nonzero object has a
simple subquotient. -/
def subEquivOfForallEq (ξ : Ξ) (hρ : ∀ l, σ.ρ l = ξ)
    (hsimple : ∀ X : C, ¬ IsZero X → ∃ L, IsSimpleSubquotient L X) : S.Sub ξ ≌ C :=
  (S.subEquivLe ξ (fun l => by rw [hρ l]; exact lt_irrefl ξ) hsimple).trans
    (σ.leEquivOfForallLe ξ fun l => (hρ l).le)

end StandardStratification

/-! ### Simple subquotients of finitely generated modules -/

section FG

variable {A : Type u} [Ring A] [IsNoetherianRing A]

attribute [local instance] preservesFiniteLimits_ι preservesFiniteColimits_ι

/-- **A nonzero finitely generated module has a simple subquotient**. -/
theorem exists_isSimpleSubquotient_fg (X : FGModuleCat A) (hX : ¬ IsZero X) :
    ∃ L, IsSimpleSubquotient L X := by
  have hX' : ¬ IsZero X.obj := fun h => hX ((isZero_fullSubcategory_iff _).2 h)
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hX'
  obtain ⟨m, hm⟩ := exists_ne (0 : X.obj)
  obtain ⟨L, hL, -⟩ := exists_simpleSubquotient_not_killed (IsIdempotentElem.one (M := A))
    (M := X.obj) (m := m) (by rwa [one_smul])
  obtain ⟨L', ⟨e⟩⟩ := exists_iso_of_isSimpleSubquotient (moduleFinite A).ι
    (fun f hf => exists_fg_of_mono f hf) (fun g hg => exists_fg_of_epi g hg)
    (X := X) hL
  exact ⟨L', (isSimpleSubquotient_map_iff (moduleFinite A).ι
    (fun f hf => exists_fg_of_mono f hf)).1 (hL.of_iso e.symm (Iso.refl _))⟩

/-- **Simple subquotients through an equivalence**: if every nonzero object of `C` has a simple
subquotient, so does every nonzero object of `D ≌ C`. -/
theorem exists_isSimpleSubquotient_of_equivalence {C : Type*} {D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] (E : C ≌ D)
    (h : ∀ X : C, ¬ IsZero X → ∃ L, IsSimpleSubquotient L X) (Y : D) (hY : ¬ IsZero Y) :
    ∃ L, IsSimpleSubquotient L Y := by
  have hY' : ¬ IsZero (E.inverse.obj Y) := fun h0 =>
    hY ((E.functor.map_isZero h0).of_iso (E.counitIso.app Y).symm)
  obtain ⟨L, hL⟩ := h _ hY'
  refine ⟨E.functor.obj L, ?_⟩
  have := (isSimpleSubquotient_map_iff E.functor
    (fun {_ Y'} _ _ => ⟨E.inverse.obj Y', ⟨E.counitIso.app Y'⟩⟩)).2 hL
  exact this.of_iso (Iso.refl _) (E.counitIso.app Y)

end FG

/-! ### The vacuum stratum -/

section Vacuum

/-- The root tuple `0`, the zero of `Fin n → (I →₀ ℕ)`. -/
instance RootTuple.instZero {I : Type*} {n : ℕ} : Zero (RootTuple I n) :=
  inferInstanceAs (Zero (Fin n → I →₀ ℕ))

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
  {C : QuantumGroup.CartanDatum I} (hR : IsRouquierQ C Q)

/-- With no black strands, every root tuple of black counts is `0`. -/
theorem countTuple_zero (P : Fin ℓ → I → ℕ) : countTuple (0 : Multiset I) P = 0 := by
  funext j
  ext i
  simp [countTuple]
  rfl

/-- **At `ν = 0` every label of `websterTupleLabelling` is the root tuple `0`.** -/
theorem websterTupleLabelling_rho_eq_zero
    (l : haveI := isNoetherianRing_tensorProductAlgebra (ν := 0) Q Λ hR
      (websterTupleLabelling (ν := 0) Q Λ hR).Λ) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := 0) Q Λ hR
    (websterTupleLabelling (ν := 0) Q Λ hR).ρ l = 0 :=
  countTuple_zero _

/-- **The vacuum stratum** (Losev–Webster, arXiv:1303.1336v3, TPC2, for Webster's algebras,
arXiv:1309.3796v3, Corollary 5.22): the stratum of the root tuple `0` of
`websterTupleStratification` at `ν = 0` is equivalent to finitely generated `T^λ_0`-modules,
hence (`T^λ_0 ≅ k`, `tensorProductAlgebraZeroEquiv`) to finite-dimensional vector spaces. -/
def websterVacuumStratumEquiv (hQ : KLRSymm Q) :
    haveI := isNoetherianRing_tensorProductAlgebra (ν := 0) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_le (ν := 0) Q Λ hR
    haveI := isSerreClass_websterTupleLabelling_ltIn (ν := 0) Q Λ hR
    (websterTupleStratification (ν := 0) Q Λ hR hQ).Sub 0 ≌ FGModuleCat k :=
  haveI := isNoetherianRing_tensorProductAlgebra (ν := 0) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_le (ν := 0) Q Λ hR
  haveI := isSerreClass_websterTupleLabelling_ltIn (ν := 0) Q Λ hR
  ((websterTupleStratification (ν := 0) Q Λ hR hQ).subEquivOfForallEq 0
    (websterTupleLabelling_rho_eq_zero Q Λ hR) exists_isSimpleSubquotient_fg).trans
    (fgRingEquiv (tensorProductAlgebraZeroEquiv Q Λ).symm.toRingEquiv)

end Vacuum

/-! ### The vacuum stratum of a weight space -/

section WeightVacuum

open QuantumGroup CyclotomicAction

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I}
  (hR : IsRouquierQ C Q) {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  (RD : UDot.WeightDatum C X Y) (Λ₀ : X) {x : X}

/-- `T^λ_ν ≅ k` for `ν = 0` (`tensorProductAlgebraZeroEquiv`). -/
def tensorProductAlgebraRingEquivOfEqZero {ν : Multiset I} (hν : ν = 0) :
    k ≃+* TensorProductAlgebra k Q Λ ν := by
  subst hν
  exact (tensorProductAlgebraZeroEquiv Q Λ).symm.toRingEquiv

/-- **At a block `β` with no black strands every label of `websterWeightLabelling` is the root
tuple `0`.** -/
theorem websterWeightLabelling_rho_eq_zero [Subsingleton (WeightBlocks RD Λ₀ x)]
    (β : WeightBlocks RD Λ₀ x) (hβ : β.1 = 0)
    (l : haveI := fun β : WeightBlocks RD Λ₀ x =>
        isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
      (websterWeightLabelling Q Λ hR RD Λ₀ β).Λ) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    (websterWeightLabelling Q Λ hR RD Λ₀ β).ρ l = 0 := by
  obtain ⟨ν, hν⟩ := β
  dsimp only at hβ
  subst hβ
  exact countTuple_zero _

/-- **At a weight whose block `β₀` has no black strands every label of
`websterWeightStratification` is the root tuple `0`.** -/
theorem websterWeightStratification_rho_eq_zero [Fact (LinearIndependent ℤ RD.iX)]
    (hQ : KLRSymm Q) (β₀ : WeightBlocks RD Λ₀ x) (hβ₀ : β₀.1 = 0) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    ∀ l, (websterWeightStratification Q Λ hR RD Λ₀ x hQ).labelling.ρ l = 0 := by
  have h : Nonempty (WeightBlocks RD Λ₀ x) := ⟨β₀⟩
  rw [websterWeightStratification, dite_eq_left h]
  exact websterWeightLabelling_rho_eq_zero Q Λ hR RD Λ₀ h.some
    (by rw [Subsingleton.elim h.some β₀]; exact hβ₀)

/-- Every nonzero object of a weight space with a block has a simple subquotient. -/
theorem exists_isSimpleSubquotient_blackModFinite [Subsingleton (WeightBlocks RD Λ₀ x)]
    (β₀ : WeightBlocks RD Λ₀ x) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    ∀ M : (blackModFinite Q Λ RD Λ₀ x).FullSubcategory, ¬ IsZero M →
      ∃ L, IsSimpleSubquotient L M :=
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  haveI := isNoetherianRing_tensorProductAlgebra (ν := β₀.1) Q Λ hR
  exists_isSimpleSubquotient_of_equivalence (websterWeightSpaceEquivalence Q Λ RD Λ₀ β₀)
    exists_isSimpleSubquotient_fg

/-- **The vacuum weight space**: a weight space whose only block `β₀` has no black strands is
equivalent to finite-dimensional vector spaces, through `websterWeightSpaceEquivalence` and
`T^λ_0 ≅ k`. -/
def websterVacuumWeightSpaceEquiv [Subsingleton (WeightBlocks RD Λ₀ x)]
    (β₀ : WeightBlocks RD Λ₀ x) (hβ₀ : β₀.1 = 0) :
    (blackModFinite Q Λ RD Λ₀ x).FullSubcategory ≌ FGModuleCat k :=
  (websterWeightSpaceEquivalence Q Λ RD Λ₀ β₀).symm.trans
    (fgRingEquiv (tensorProductAlgebraRingEquivOfEqZero Q Λ hβ₀))

/-- **The vacuum stratum of a weight space** (Losev–Webster, arXiv:1303.1336v3, TPC2, for
Webster's algebras, arXiv:1309.3796v3, Corollary 5.22): at a weight whose block `β₀` has no
black strands, the stratum of the root tuple `0` of `websterWeightStratification` is equivalent
to finite-dimensional vector spaces. The stratum is the whole weight space
(`StandardStratification.subEquivOfForallEq`), which is finitely generated
`T^λ_0`-modules (`websterWeightSpaceEquivalence`), and `T^λ_0 ≅ k`. The hypothesis
`[Fact (LinearIndependent ℤ RD.iX)]` is the route hypothesis of `websterWeightStratification`;
it is not a hypothesis of the source. -/
def websterWeightVacuumStratumEquiv [Fact (LinearIndependent ℤ RD.iX)] (hQ : KLRSymm Q)
    (β₀ : WeightBlocks RD Λ₀ x) (hβ₀ : β₀.1 = 0) :
    haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
    (websterWeightStratification Q Λ hR RD Λ₀ x hQ).stratification.Sub 0 ≌ FGModuleCat k :=
  haveI := fun β : WeightBlocks RD Λ₀ x => isNoetherianRing_tensorProductAlgebra_op Λ hR β.1
  ((websterWeightStratification Q Λ hR RD Λ₀ x hQ).stratification.subEquivOfForallEq 0
    (websterWeightStratification_rho_eq_zero Q Λ hR RD Λ₀ hQ β₀ hβ₀)
    (exists_isSimpleSubquotient_blackModFinite Q Λ hR RD Λ₀ β₀)).trans
    (websterVacuumWeightSpaceEquiv Q Λ RD Λ₀ β₀ hβ₀)

end WeightVacuum

end Categorification.TensorProductCategorification

end
