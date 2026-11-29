/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TensorProductCategorification.StratumPowerEquivalence
import Categorification.TensorProductCategorification.WebsterWeightStratification
import Categorification.TensorProductCategorification.PowerCornerInduction
import Categorification.KLR.CyclotomicAction.Projective

/-!
# The cyclotomic categorical action on finitely generated modules

The cyclotomic categorical action (`cyclotomicCategoricalAction`) restricted to the families of
finitely generated modules over the blocks of a weight, only finitely many of them nonzero
(`blockwiseFinite`; Losev–Webster, arXiv:1303.1336v3, §3.1–3.2): cyclotomic induction is
induction along a map into a finite-dimensional algebra and restriction is to a corner of a
finite-dimensional algebra, so both preserve finite generation (`globalE_mem_cycFinite`,
`globalF_mem_cycFinite`). For `g^{⊕ℓ}` this is `powerCyclotomicFiniteAction`, and the corner of
a stratum of Webster's stratification has finitely generated modules equivalent to a weight
space of it (`stratumPowerFiniteActionEquivalence`; Webster, arXiv:1309.3796v3,
Corollary 5.27).
-/

namespace Categorification.TensorProductCategorification

open QuantumGroup QuantumGroup.UDot KLR KLR.CycKLR KLR.CyclotomicAction CategoryTheory
  CategoryTheory.Limits TwoRep Stendhal StendhalAlgebra
open scoped TensorProduct

universe u u₁

section Finite

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : WeightDatum C X Y) (Λ : X)

variable (Q a) in
/-- **The finitely generated objects of a cyclotomic weight space**: the families of finitely
generated modules over the blocks of weight `x`, only finitely many of them nonzero. -/
abbrev cycFinite (x : X) : ObjectProperty (weightSpace.{u, u, u} Q a RD Λ x) :=
  blockwiseFinite fun β : WeightBlocks RD Λ x => CycKLR k Q a β.1

/-- **Cyclotomic induction preserves finite generation**: each block of `F_i M` is a finite sum
of inductions of blocks of `M`, and it is zero unless it is the successor of a nonzero block. -/
theorem globalE_mem_cycFinite [∀ β : Multiset I, IsNoetherianRing (CycKLR k Q a β)] (i : I)
    {x y : X} (h : x + RD.iX i = y) (M : weightSpace.{u, u, u} Q a RD Λ x)
    (hM : cycFinite Q a RD Λ x M) :
    cycFinite Q a RD Λ y ((globalE.{u, u, u} Q a RD Λ i h).obj.obj M) := by
  refine ⟨fun δ => ?_, ?_⟩
  · refine ModuleCat.finite_biproduct _ fun p => ?_
    have := hM.1 p.1
    exact InductionAlong.Ind.finite (N := M p.1) (φ := lastEmb Q a i (blockSucc_eq RD Λ i p.2))
  · refine (hM.2.image (blockSucc RD Λ i h)).subset fun δ hδ => ?_
    by_contra hn
    apply hδ
    refine ModuleCat.isZero_biproduct (fun p : {β // blockSucc RD Λ i h β = δ} =>
      (indBlock Q a RD Λ i h p.1 δ p.2).obj (M p.1)) fun p => Functor.map_isZero _ ?_
    by_contra hp
    exact hn ⟨p.1, hp, p.2⟩

/-- **Cyclotomic restriction preserves finite generation**: each block of `E_i N` is the
restriction of a block of `N` to a corner of a finite-dimensional algebra. -/
theorem globalF_mem_cycFinite (hfin : ∀ β : Multiset I, Module.Finite k (CycKLR k Q a β))
    (i : I) {x y : X} (h : x + RD.iX i = y) (N : weightSpace.{u, u, u} Q a RD Λ y)
    (hN : cycFinite Q a RD Λ y N) :
    cycFinite Q a RD Λ x ((globalF.{u, u, u} Q a RD Λ i h).obj.obj N) := by
  refine ⟨fun β => ?_, ?_⟩
  · have := hN.1 (blockSucc RD Λ i h β)
    have := hfin (blockSucc RD Λ i h β).1
    exact InductionAlong.Res.finite k (M := N (blockSucc RD Λ i h β))
      (φ := lastEmb Q a i (blockSucc_eq RD Λ i rfl))
      (fun c z => map_smul (lastEmbAlg a i (blockSucc_eq RD Λ i (h := h) rfl)) c z)
  · refine (hN.2.preimage (blockSucc_injective RD Λ i h).injOn).subset fun β hβ hn => ?_
    exact hβ ((resBlock Q a RD Λ i h β (blockSucc RD Λ i h β) rfl).map_isZero hn)

variable (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

include hlead ha in
/-- The cyclotomic KLR algebras are finite-dimensional under Kang–Kashiwara's hypotheses. -/
theorem cycKLR_finite (β : Multiset I) : Module.Finite k (CycKLR k Q a β) :=
  CycKLR.module_finite (fun i j hij => by
    obtain ⟨c, hc, he⟩ := hlead i j hij
    rw [he]; exact hc.map Polynomial.C) ha

/-- **The cyclotomic categorical action on finitely generated modules** (Losev–Webster,
arXiv:1303.1336v3, §3.1–3.2): `cyclotomicCategoricalAction` restricted to the families of
finitely generated modules over the blocks of each weight, finitely many of them nonzero
(`cycFinite`). The hypotheses are those of `cyclotomicCategoricalAction`. -/
noncomputable def cyclotomicFiniteAction : CategoricalAction.{u, u, u + 1} k RD Q :=
  have := fun β : Multiset I =>
    haveI := cycKLR_finite hlead ha β
    IsNoetherianRing.of_finite k (CycKLR k Q a β)
  let A := cyclotomicCategoricalAction.{u, u, u} hQ hlead ha RD Λ hΛ hdeg
  have : ∀ x, ObjectProperty.ContainsZero (C := A.fam.obj x) (cycFinite Q a RD Λ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).ContainsZero
  have : ∀ x, ObjectProperty.IsClosedUnderKernels (C := A.fam.obj x)
      (cycFinite Q a RD Λ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).IsClosedUnderKernels
  have : ∀ x, ObjectProperty.IsClosedUnderCokernels (C := A.fam.obj x)
      (cycFinite Q a RD Λ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).IsClosedUnderCokernels
  have : ∀ x, ObjectProperty.IsClosedUnderFiniteProducts (C := A.fam.obj x)
      (cycFinite Q a RD Λ x) :=
    fun _ => inferInstanceAs (blockwiseFinite _).IsClosedUnderFiniteProducts
  A.fullSub (cycFinite Q a RD Λ)
    (fun i _ _ h M hM => globalE_mem_cycFinite RD Λ i h M hM)
    (fun i _ _ h N hN => globalF_mem_cycFinite RD Λ (cycKLR_finite hlead ha) i h N hN)

/-- The weight spaces of `cyclotomicFiniteAction` are the full subcategories of finitely
generated objects. -/
theorem cyclotomicFiniteAction_fam_obj (x : X) :
    (cyclotomicFiniteAction RD Λ hQ hlead ha hΛ hdeg).fam.obj x =
      LinearCat.of k (cycFinite Q a RD Λ x).FullSubcategory :=
  rfl

end Finite

section Power

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {C : CartanDatum I} {X Y : Type u₁}
  [AddCommGroup X] [AddCommGroup Y] {RD : WeightDatum C X Y} {n : ℕ}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
  {a : Fin n → I → Polynomial k} (ha : ∀ j i, (a j i).Monic) (Λ : Fin n → X)
  (hΛ : ∀ j i, ((a j i).natDegree : ℤ) = RD.pair (RD.iY i) (Λ j))

/-- **The cyclotomic categorical action of `g^{⊕n}` on finitely generated modules**
(Losev–Webster, arXiv:1303.1336v3, §3.2, TPC2; Webster, arXiv:1309.3796v3, Corollary 5.27):
`powerCyclotomicAction` restricted to the finitely generated objects of its weight spaces
(`cyclotomicFiniteAction` for `g^{⊕n}`). -/
noncomputable def powerCyclotomicFiniteAction :
    CategoricalAction.{u, u, u + 1} k (RD.power n) (powerQ Q n) :=
  cyclotomicFiniteAction (RD.power n) Λ (klrSymm_powerQ hQ) (powerQ_lead hlead)
    (fun c => ha c.1 c.2) (powerCyc_natDegree hΛ) (powerQ_deg hdeg)

/-- The weight spaces of `powerCyclotomicFiniteAction` are the finitely generated objects of
those of `powerCyclotomicAction`. -/
theorem powerCyclotomicFiniteAction_fam_obj (μ : Fin n → X) :
    (powerCyclotomicFiniteAction hQ hlead hdeg ha Λ hΛ).fam.obj μ =
      LinearCat.of k (cycFinite (powerQ Q n) (powerCyc a) (RD.power n) Λ μ).FullSubcategory :=
  rfl

end Power

/-! ### Finitely generated modules under the copy-sorted Morita equivalence -/

section Corner

variable (k : Type*) [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Module.Finite k B] (φ : A →ₙ+* B)

/-- **Induction along a corner preserves and reflects finite generation**: for an injective
`k`-linear `φ : A →ₙ+* B` onto the corner `φ(1) B φ(1)` of a finite `k`-algebra `B`, an
`A`-module `M` is finitely generated if and only if `B φ(1) ⊗_A M` is. -/
theorem moduleFinite_ind_iff_of_corner (hφ : Function.Injective φ)
    (hs : ∀ z : B, ∃ a, φ a = φ 1 * z * φ 1) (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a)
    (M : ModuleCat.{u} A) :
    Module.Finite B (InductionAlong.Ind M φ) ↔ Module.Finite A M := by
  refine ⟨fun _ => ?_, fun _ => InductionAlong.Ind.finite⟩
  have := InductionAlong.isIso_adjunction_unit.{u, u} φ hφ hs
  have : Module.Finite A ((InductionAlong.functor.{u, u} φ ⋙
      InductionAlong.resFunctor.{u, u} φ).obj M) :=
    InductionAlong.Res.finite (M := InductionAlong.Ind M φ) k hk
  exact Module.Finite.equiv
    (asIso ((InductionAlong.adjunction.{u, u} φ).unit.app M)).symm.toLinearEquiv

/-- **Finitely generated modules under induction along a full corner**: the equivalence
`InductionAlong.cornerEquivalence` restricted to finitely generated modules. -/
noncomputable def fgCornerEquivalence (hφ : Function.Injective φ)
    (hs : ∀ z : B, ∃ a, φ a = φ 1 * z * φ 1) (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a)
    {m : ℕ} (b c : Fin m → B) (hfull : ∑ l, b l * φ 1 * c l = 1) :
    FGModuleCat A ≌ FGModuleCat B :=
  (InductionAlong.cornerEquivalence.{u, u} φ hφ hs b c hfull).congrFullSubcategory
    (funext fun M => propext (moduleFinite_ind_iff_of_corner k φ hφ hs hk M))

end Corner

section Copy

variable {I : Type u} [DecidableEq I] {k : Type u} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}

/-- The copy-sorted corner map is onto the copy-sorted corner. -/
theorem copyCornerMap_corner (hP : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    (μ : Fin n → Multiset I) (z : CycKLR k (powerQ Q n)
      (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (assemble μ)) :
    ∃ x, copyCornerMap Λ μ x = copyCornerMap Λ μ 1 * z * copyCornerMap Λ μ 1 := by
  obtain ⟨x, hx⟩ := (isCopyCornerMap_copyCornerMap hP Λ μ).2 z
  exact ⟨x, by rw [hx, (isCopyCornerMap_copyCornerMap hP Λ μ).1]⟩

/-- **Webster, arXiv:1309.3796v3, Corollary 5.27 (finitely generated modules).** Finitely
generated modules over `⊗_j R^{Λ_j}(μ_j)` are equivalent to finitely generated modules over
`R^Λ(assemble μ)`: `copySortedEquivalence` restricted to finitely generated modules. -/
noncomputable def fgCopySortedEquivalence (hP : IsRouquierQ C Q) (Λ : Fin n → I → ℕ)
    (μ : Fin n → Multiset I) :
    FGModuleCat (CopyTensor Q Λ μ) ≌ FGModuleCat (CycKLR k (powerQ Q n)
      (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (assemble μ)) :=
  let hf := exists_sum_mul_sortedIdem_mul_eq_one (Q := Q) Λ (assemble μ)
  let hc := isCopyCornerMap_copyCornerMap (k := k) (Q := Q) hP Λ μ
  haveI : FiniteDimensional k (CycKLR k (powerQ Q n)
      (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) (assemble μ)) :=
    finiteDimensional_of_isRouquierQ (isRouquierQ_powerQ hP) (fun c => Λ c.1 c.2) _
  fgCornerEquivalence k
    ((copyCornerMap Λ μ : CopyTensor Q Λ μ →ₙₐ[k] _) : CopyTensor Q Λ μ →ₙ+* _)
    (copyCornerMap_injective hP Λ μ) (copyCornerMap_corner hP Λ μ)
    (fun c x => map_smul (copyCornerMap Λ μ) c x)
    (Classical.choose (Classical.choose_spec hf))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec hf)))
    (by
      change ∑ l, _ * copyCornerMap Λ μ 1 * _ = 1
      rw [hc.1]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hf)))

end Copy

/-! ### One stratum -/

section Stratum

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {C : CartanDatum I}
  {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  [Fact (LinearIndependent ℤ RD.iX)] (Λw : Fin ℓ → X)

/-- **Webster, arXiv:1309.3796v3, Corollary 5.27 (one stratum, finitely generated modules).**
With linearly independent simple roots, for a block `b` with `b 0 = 0`, finitely generated
modules over the corner `E_ξ` of the stratum `ξ = blockRoot b` are equivalent to the weight
space, at the weight of the block `assemble (rightBlock b)`, of the cyclotomic categorical action
of `g^{⊕ℓ}` on finitely generated modules (`powerCyclotomicFiniteAction`), with cyclotomic
polynomials `X^{λ_j(i)}` and highest weights `Λw`. This is `stratumPowerActionEquivalence`
restricted to finitely generated objects. -/
noncomputable def stratumPowerFiniteActionEquivalence (hQ : KLRSymm Q) (hP : IsRouquierQ C Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hΛ : ∀ j i, (((Polynomial.X : Polynomial k) ^ Λ j i).natDegree : ℤ) =
      RD.pair (RD.iY i) (Λw j))
    (b : Fin (ℓ + 1) → Multiset I) (hb0 : b 0 = 0)
    (he : OrthogonalIdempotents (loadingIdem Q Λ (ν := blockPrefix b (ℓ + 1)))) :
    FGModuleCat (StratumCorner (loadingCount (ν := blockPrefix b (ℓ + 1))) (blockRoot b) he) ≌
      (powerCyclotomicFiniteAction.{0} hQ hlead hdeg (fun _ _ => Polynomial.monic_X_pow _) Λw
        hΛ).fam.obj (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) :=
  (fgRingEquiv (stratumCornerBlockFlip hQ b hb0 he)).symm.trans
    ((fgRingEquiv (blockAlgebraEquivCopyTensor (Λ := Λ) hQ b hb0).toRingEquiv).symm.trans
      ((fgCopySortedEquivalence hP (fun r i => Λ r i) (rightBlock b)).trans
        (blockwiseFiniteEquivalence ⟨assemble (rightBlock b), rfl⟩
          fun β : WeightBlocks (RD.power ℓ) Λw
            (blockWeight (RD.power ℓ) Λw (assemble (rightBlock b))) =>
              CycKLR k (powerQ Q ℓ)
                (powerCyc fun j i => (Polynomial.X : Polynomial k) ^ Λ j i) β.1).symm))

end Stratum

end Categorification.TensorProductCategorification
