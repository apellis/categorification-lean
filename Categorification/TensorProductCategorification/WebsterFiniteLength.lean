/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.RestrictAction
import Categorification.TensorProductCategorification.WebsterDotNilpotent
import Categorification.WeightedKLR.RedStrands.BlackModuleTowerFinite

/-!
# Finite-length modules in Webster's categorical action

Webster's categorical action on `T^λ`-modules (Webster, arXiv:1309.3796v3, §4.6) restricted to
the families of modules over the blocks of a weight in which every block is finitely generated
(equivalently finite-dimensional, `T^λ` being finite-dimensional) and only finitely many blocks
are nonzero. On these objects the dot acts locally nilpotently with no finiteness hypothesis on
the blocks of a weight (Losev–Webster, arXiv:1303.1336v3, §3.2).

## Main definitions

* `blockwiseFinite`: objects of a product of module categories with finitely generated
  components, finitely many of them nonzero; closed under subobjects, quotients and finite
  products over noetherian rings.
* `Stendhal.blackModFinite`: this property on the weight spaces of Webster's action.
* `Stendhal.blackModuleFiniteAction`: the restricted categorical action.

## Main results

* `Stendhal.blackModE_mem`, `Stendhal.blackModF_mem`: `Fᵢ` and `Eᵢ` preserve the property.
* `Stendhal.blackModuleFiniteAction_dotLocallyNilpotent`: the dot is locally nilpotent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MulOpposite


namespace Categorification.TensorProductCategorification

universe u w

section Blockwise

variable {J : Type w} (R : J → Type u) [∀ j, Ring (R j)]

/-- **Blockwise finite objects** of a product of module categories: every component is finitely
generated and only finitely many components are nonzero. -/
def blockwiseFinite : ObjectProperty (∀ j, ModuleCat.{u} (R j)) :=
  fun M => (∀ j, Module.Finite (R j) (M j)) ∧ {j | ¬ IsZero (M j)}.Finite

variable {R}

/-- Unfolding `blockwiseFinite`. -/
theorem blockwiseFinite_iff (M : ∀ j, ModuleCat.{u} (R j)) :
    blockwiseFinite R M ↔ (∀ j, Module.Finite (R j) (M j)) ∧ {j | ¬ IsZero (M j)}.Finite :=
  Iff.rfl

/-- A zero module is finitely generated. -/
theorem _root_.ModuleCat.finite_of_isZero {S : Type u} [Ring S] {N : ModuleCat.{u} S}
    (h : IsZero N) : Module.Finite S N := by
  have := (ModuleCat.isZero_iff_subsingleton.1 h)
  infer_instance

/-- An object of a product category with zero components is zero. -/
theorem isZero_pi_of_isZero {C : J → Type*} [∀ j, Category (C j)] {Z : ∀ j, C j}
    (h : ∀ j, IsZero (Z j)) : IsZero Z where
  unique_to Y := ⟨{ default := fun j => (h j).to_ (Y j)
                    uniq := fun _ => funext fun j => (h j).eq_of_src _ _ }⟩
  unique_from Y := ⟨{ default := fun j => (h j).from_ (Y j)
                      uniq := fun _ => funext fun j => (h j).eq_of_tgt _ _ }⟩

/-- The zero family is blockwise finite. -/
instance : (blockwiseFinite R).ContainsZero where
  exists_zero := by
    have hZ : ∀ j, IsZero (ModuleCat.of (R j) PUnit) := fun j =>
      ModuleCat.isZero_of_subsingleton _
    refine ⟨fun j => ModuleCat.of (R j) PUnit, isZero_pi_of_isZero hZ, fun j =>
      ModuleCat.finite_of_isZero (hZ j), ?_⟩
    convert Set.finite_empty
    ext j
    simpa using hZ j

variable [∀ j, IsNoetherianRing (R j)]

/-- Blockwise finiteness passes to subobjects over noetherian rings. -/
instance : (blockwiseFinite R).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    have hm : ∀ j, Mono (f j) := fun j => (Pi.eval (fun j => ModuleCat.{u} (R j)) j).map_mono f
    refine ⟨fun j => ?_, hY.2.subset fun j hj h => hj (h.of_mono (f j))⟩
    have := hY.1 j
    exact Module.Finite.of_injective (f j).hom ((ModuleCat.mono_iff_injective _).1 (hm j))

/-- Blockwise finiteness passes to quotients. -/
instance : (blockwiseFinite R).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    have he : ∀ j, Epi (f j) := fun j => (Pi.eval (fun j => ModuleCat.{u} (R j)) j).map_epi f
    refine ⟨fun j => ?_, hX.2.subset fun j hj h => hj (h.of_epi (f j))⟩
    have := hX.1 j
    exact Module.Finite.of_surjective (f j).hom ((ModuleCat.epi_iff_surjective _).1 (he j))

/-- Blockwise finiteness is closed under finite products over noetherian rings. -/
instance : (blockwiseFinite R).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape K _ := ⟨by
    rintro X ⟨h⟩
    have hl : ∀ j, IsLimit ((Pi.eval (fun j => ModuleCat.{u} (R j)) j).mapCone
        (Cone.mk X h.π)) := fun j => isLimitOfPreserves _ h.isLimit
    let ρ : ∀ j, X j →ₗ[R j] ∀ a : K, h.diag.obj ⟨a⟩ j := fun j =>
      LinearMap.pi fun a => (h.π.app ⟨a⟩ j).hom
    have hρ : ∀ j, Function.Injective (ρ j) := fun j x y hxy =>
      Concrete.isLimit_ext _ (hl j) x y fun ⟨a⟩ => congrFun hxy a
    refine ⟨fun j => ?_, ?_⟩
    · have := fun a => (h.prop_diag_obj ⟨a⟩).1 j
      exact Module.Finite.of_injective (ρ j) (hρ j)
    · refine (Set.finite_iUnion fun a : K => (h.prop_diag_obj ⟨a⟩).2).subset ?_
      intro j hj
      by_contra hn
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hn
      apply hj
      have : ∀ a, Subsingleton (h.diag.obj ⟨a⟩ j) := fun a =>
        ModuleCat.isZero_iff_subsingleton.1 (hn a)
      have : Subsingleton (X j) := (hρ j).subsingleton
      exact ModuleCat.isZero_of_subsingleton _⟩

/-- An element of a biproduct of modules is determined by its components. -/
theorem _root_.ModuleCat.biproduct_ext {S : Type u} [Ring S] {K : Type*} [Finite K]
    (f : K → ModuleCat.{u} S) {x y : (⨁ f : ModuleCat.{u} S)}
    (h : ∀ a, (biproduct.π f a).hom x = (biproduct.π f a).hom y) : x = y := by
  have e : ModuleCat.ofHom (LinearMap.toSpanSingleton S _ x) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton S _ y) :=
    biproduct.hom_ext _ _ fun a => ModuleCat.hom_ext (LinearMap.ext_ring (by simpa using h a))
  simpa using congrArg (fun g => g.hom (1 : S)) e

/-- The components of a biproduct of modules, as a linear map into the product. -/
def _root_.ModuleCat.biproductToPi {S : Type u} [Ring S] {K : Type*} [Finite K]
    (f : K → ModuleCat.{u} S) : (⨁ f : ModuleCat.{u} S) →ₗ[S] ∀ a, f a :=
  LinearMap.pi fun a => (biproduct.π f a).hom

/-- The components of a biproduct of modules are jointly injective. -/
theorem _root_.ModuleCat.biproductToPi_injective {S : Type u} [Ring S] {K : Type*} [Finite K]
    (f : K → ModuleCat.{u} S) : Function.Injective (ModuleCat.biproductToPi f) :=
  fun _ _ hxy => ModuleCat.biproduct_ext f fun a => congrFun hxy a

/-- A finite biproduct of finitely generated modules over a noetherian ring is finitely
generated. -/
theorem _root_.ModuleCat.finite_biproduct {S : Type u} [Ring S] [IsNoetherianRing S]
    {K : Type*} [Finite K] (f : K → ModuleCat.{u} S) (h : ∀ a, Module.Finite S (f a)) :
    Module.Finite S (⨁ f : ModuleCat.{u} S) :=
  Module.Finite.of_injective _ (ModuleCat.biproductToPi_injective f)

/-- A finite biproduct of zero modules is zero. -/
theorem _root_.ModuleCat.isZero_biproduct {S : Type u} [Ring S] {K : Type*} [Finite K]
    (f : K → ModuleCat.{u} S) (h : ∀ a, IsZero (f a)) : IsZero (⨁ f : ModuleCat.{u} S) := by
  have : ∀ a, Subsingleton (f a) := fun a => ModuleCat.isZero_iff_subsingleton.1 (h a)
  have : Subsingleton (⨁ f : ModuleCat.{u} S) :=
    (ModuleCat.biproductToPi_injective f).subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Blockwise

end Categorification.TensorProductCategorification

namespace Categorification.Stendhal

open InductionAlong KLR TwoRep CyclotomicAction QuantumGroup TensorProductCategorification

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

universe u u₁

section Blocks

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I}

variable (Q) in
/-- Appending a black strand along `{i} + μ = β` is `k`-linear. -/
theorem appendBlackOpOfEq_smul (i : I) {μ β : Multiset I} (h : ({i} : Multiset I) + μ = β)
    (c : k) (a : (TensorProductAlgebra k Q Λ μ)ᵐᵒᵖ) :
    appendBlackOpOfEq Q Λ i h (c • a) = c • appendBlackOpOfEq Q Λ i h a := by
  subst h
  exact appendBlackOp_smul Λ i μ c a

end Blocks

section Weights

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {ℓ : ℕ}
  (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ) {C : CartanDatum I}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] (RD : UDot.WeightDatum C X Y) (Λ₀ : X)

/-- **The finite-length objects of a weight space** of Webster's action on `T^λ`-modules: the
families of modules over the blocks of weight `x` with every block finitely generated (that
is, finite-dimensional, since `T^λ` is finite-dimensional) and only finitely many blocks
nonzero. -/
abbrev blackModFinite (x : X) : ObjectProperty (blackModWeightSpace Q Λ RD Λ₀ x) :=
  blockwiseFinite fun β : WeightBlocks RD Λ₀ x => (TensorProductAlgebra k Q Λ β.1)ᵐᵒᵖ

/-- **Induction `Fᵢ` preserves finite-length objects**: each block of `Fᵢ M` is a finite sum
of inductions of blocks of `M` (finitely generated, as `T^λ` is noetherian), and it is zero
unless it is the successor of a nonzero block. -/
theorem blackModE_mem (hQ : IsRouquierQ C Q) (i : I) {x y : X} (h : x + RD.iX i = y)
    (M : blackModWeightSpace Q Λ RD Λ₀ x) (hM : blackModFinite Q Λ RD Λ₀ x M) :
    blackModFinite Q Λ RD Λ₀ y ((blackModE Q Λ RD Λ₀ i h).obj.obj M) := by
  have := isNoetherianRing_tensorProductAlgebra_op Λ hQ
  refine ⟨fun δ => ?_, ?_⟩
  · refine ModuleCat.finite_biproduct _ fun p => ?_
    have := hM.1 p.1
    exact Ind.finite (N := M p.1) (φ := appendBlackOpOfEq Q Λ i (blockSucc_eq RD Λ₀ i p.2))
  · refine (hM.2.image (blockSucc RD Λ₀ i h)).subset fun δ hδ => ?_
    by_contra hn
    apply hδ
    refine ModuleCat.isZero_biproduct (fun p : {β // blockSucc RD Λ₀ i h β = δ} =>
      (moduleFBlock Q Λ RD Λ₀ i h p.1 δ p.2).obj (M p.1)) fun p => Functor.map_isZero _ ?_
    by_contra hp
    exact hn ⟨p.1, hp, p.2⟩

omit [DecidableEq I] in
/-- `blockSucc` is injective (as `CyclotomicAction.blockSucc_injective`, which lives in a module
not imported here). -/
private theorem blockSucc_injective' (i : I) {x y : X} (h : x + RD.iX i = y) :
    Function.Injective (blockSucc RD Λ₀ i h) := fun β β' hb =>
  congrArg Subtype.val
    (Subsingleton.elim (⟨β, rfl⟩ : {γ // blockSucc RD Λ₀ i h γ = blockSucc RD Λ₀ i h β})
      ⟨β', hb.symm⟩)

/-- **Restriction `Eᵢ` preserves finite-length objects**: each block of `Eᵢ N` is the
restriction of a block of `N`, finitely generated since `T^λ` is finite-dimensional. -/
theorem blackModF_mem (hQ : IsRouquierQ C Q) (i : I) {x y : X} (h : x + RD.iX i = y)
    (N : blackModWeightSpace Q Λ RD Λ₀ y) (hN : blackModFinite Q Λ RD Λ₀ y N) :
    blackModFinite Q Λ RD Λ₀ x ((blackModF Q Λ RD Λ₀ i h).obj.obj N) := by
  refine ⟨fun β => ?_, ?_⟩
  · have := hN.1 (blockSucc RD Λ₀ i h β)
    have := tensorProductAlgebra_op_finite Λ hQ (blockSucc RD Λ₀ i h β).1
    exact Res.finite k (M := N (blockSucc RD Λ₀ i h β))
      (appendBlackOpOfEq_smul Q Λ i (blockSucc_eq RD Λ₀ i rfl))
  · refine (hN.2.preimage (blockSucc_injective' RD Λ₀ i h).injOn).subset fun β hβ hn => ?_
    exact hβ ((moduleEBlock Q Λ RD Λ₀ i h β (blockSucc RD Λ₀ i h β) rfl).map_isZero hn)

/-- **The dot on `Fᵢ M` is nilpotent with exponent controlled by the nonzero blocks of `M`**:
if the dots on the newest black strand satisfy `y ^ n = 0` over the blocks where `M` is
nonzero, the dot on `Fᵢ M` has `(n + 1)`-st power zero. -/
theorem blackModDot_app_pow_eq_zero_of_support (i : I) {x y : X} (h : x + RD.iX i = y)
    {n : ℕ} (M : blackModWeightSpace Q Λ RD Λ₀ x)
    (hn : ∀ β : WeightBlocks RD Λ₀ x, ¬ IsZero (M β) → op (appendedDot Q Λ i β.1) ^ n = 0) :
    (show End ((blackModE Q Λ RD Λ₀ i h).obj.obj M) from
      (blackModDot Q Λ RD Λ₀ i h).hom.app M) ^ (n + 1) = 0 := by
  funext δ
  rw [pi_pow_apply]
  refine biproduct.hom_ext' _ _ fun p => ?_
  by_cases hp : IsZero (M p.1)
  · exact ((moduleFBlock Q Λ RD Λ₀ i h p.1 δ p.2).map_isZero hp).eq_of_src _ _
  refine (comp_pow_eq_pow_comp _ _ _
    (blockι_blockSumMap (blockSucc RD Λ₀ i h)
      (fun _ _ hβ => indDotOfEq Q Λ i (blockSucc_eq RD Λ₀ i hβ)) M p) (n + 1)).trans ?_
  refine (congrArg (· ≫ _) (indDotOfEq_app_pow_eq_zero Q Λ i _ (hn p.1 hp) _)).trans ?_
  exact zero_comp.trans comp_zero.symm

end Weights

section Family

open DoubleDiagram KL3.Diagram StringDiagrams

open scoped Classical

universe w

variable {I : Type u} {ℓ : ℕ} {C : CartanDatum I}
  {k : Type u} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] {RD : UDot.WeightDatum C X Y} {Λ₀ : X}
  {hQ : IsRouquierQ C Q} {P : Presentation.{u, u}
    (signature (coordinateDatum Λ C) (redWeight (cyclotomicCoverWeightDatum Λ C))) k}
  (hP : CoverRelsNegligible.{u, u, w} Λ C hQ (coverDotCentral Λ C hQ)
    (blockWeight (cyclotomicCoverWeightDatum Λ C)
      (cyclotomicCoverHighest (I := I) (ℓ := ℓ)) 0 : I ⊕ Fin ℓ → ℤ) P)
  (hwf : P.WFDom) (hsym : KLRSymm Q)
  (hΛ₀ : ∀ i, RD.pair (RD.iY i) Λ₀ = ∑ r : Fin ℓ, (Λ r i : ℤ))

/-- **Webster's categorical action on finite-length `T^λ`-modules** (Webster,
arXiv:1309.3796v3, §4.6; Losev–Webster, arXiv:1303.1336v3, §3.2): the restriction of
`blackModuleCategoricalAction` to the families of finite-dimensional modules with finitely many
nonzero blocks (`blackModFinite`). -/
def blackModuleFiniteAction : CategoricalAction k RD Q :=
  have := isNoetherianRing_tensorProductAlgebra_op Λ hQ
  let A := blackModuleCategoricalAction hP hwf hsym hΛ₀
  have : ∀ x, ObjectProperty.ContainsZero (C := A.fam.obj x) (blackModFinite Q Λ RD Λ₀ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).ContainsZero
  have : ∀ x, ObjectProperty.IsClosedUnderKernels (C := A.fam.obj x)
      (blackModFinite Q Λ RD Λ₀ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).IsClosedUnderKernels
  have : ∀ x, ObjectProperty.IsClosedUnderCokernels (C := A.fam.obj x)
      (blackModFinite Q Λ RD Λ₀ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).IsClosedUnderCokernels
  have : ∀ x, ObjectProperty.IsClosedUnderFiniteProducts (C := A.fam.obj x)
      (blackModFinite Q Λ RD Λ₀ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).IsClosedUnderFiniteProducts
  A.fullSub (blackModFinite Q Λ RD Λ₀)
    (fun i _ _ h M hM => blackModE_mem Q Λ RD Λ₀ hQ i h M hM)
    (fun i _ _ h N hN => blackModF_mem Q Λ RD Λ₀ hQ i h N hN)

/-- The weight spaces of `blackModuleFiniteAction` are the full subcategories of finite-length
objects. -/
theorem blackModuleFiniteAction_fam_obj (x : X) :
    (blackModuleFiniteAction hP hwf hsym hΛ₀).fam.obj x =
      LinearCat.of k (blackModFinite Q Λ RD Λ₀ x).FullSubcategory := rfl

/-- Powers of an endomorphism in a full subcategory are computed in the ambient category. -/
theorem _root_.CategoryTheory.ObjectProperty.FullSubcategory.pow_hom {𝒞 : Type*} [Category 𝒞]
    {Pr : ObjectProperty 𝒞} {Z : Pr.FullSubcategory} (f : End Z) (n : ℕ) :
    (f ^ n : End Z).hom = (show End Z.obj from f.hom) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← ih]; rfl

/-- **The dot acts locally nilpotently in Webster's action on finite-length modules**
(Losev–Webster, arXiv:1303.1336v3, §3.2): an object has only finitely many nonzero blocks,
so the nilpotency exponents of the dots on the newest black strand over those blocks
(`isNilpotent_appendedDot`) are bounded, and no finiteness of the blocks of a weight is
needed. -/
theorem blackModuleFiniteAction_dotLocallyNilpotent :
    (blackModuleFiniteAction hP hwf hsym hΛ₀).DotLocallyNilpotent := by
  intro i x y h M
  obtain ⟨-, hsupp⟩ := M.property
  choose m hm using fun β : WeightBlocks RD Λ₀ x =>
    (isNilpotent_appendedDot Q Λ i β.1 hQ).op
  let S := hsupp.toFinset
  have hn : ∀ β : WeightBlocks RD Λ₀ x, ¬ IsZero (M.obj β) →
      op (appendedDot Q Λ i β.1) ^ S.sup m = 0 := fun β hβ => by
    rw [← Nat.sub_add_cancel (Finset.le_sup (f := m) (hsupp.mem_toFinset.2 hβ)), pow_add,
      hm β, mul_zero]
  refine ⟨S.sup m + 1, ObjectProperty.hom_ext _ ?_⟩
  exact (ObjectProperty.FullSubcategory.pow_hom (Pr := blackModFinite Q Λ RD Λ₀ y) _ _).trans
    (blackModDot_app_pow_eq_zero_of_support Q Λ RD Λ₀ i h M.obj hn)

end Family

end Categorification.Stendhal
