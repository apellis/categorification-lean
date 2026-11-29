/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.MapDerivedSigma
import Categorification.Algebra.BrundanInverseTransfer

/-!
# Functors commuting with Rouquier's data commute with the rightward crossing

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.6), (1.8) and
(1.9). Let `F₀ ⊣ E₀`, `F₁ ⊣ E₁` be consecutive adjunctions (`F` the functor whose right adjoint is
given, Brundan's `E_i`), with dots `x₀ : F₀ ⟶ F₀`, `x₁ : F₁ ⟶ F₁` and a crossing
`τ : F₀ ⋙ F₁ ⟶ F₀ ⋙ F₁`, and similarly primed data on other categories. Let functors `K₀`, `K₁`,
`K₂` commute with the `F`s and `E`s by isomorphisms which carry units to units, counits to
counits, dots to dots and the crossing to the crossing. Then:

* `TwoRep.functorSigma_transfer`: `K₁` carries Rouquier's rightward crossing
  `σ = NatTrans.functorSigma` (Brundan (1.6)) to the rightward crossing;
* `TwoRep.dottedCap_transfer`, `TwoRep.dottedCup_transfer`: `K₁` carries the dotted rightward
  caps and cups of (1.8), (1.9) to the dotted caps and cups.

With `TwoRep.BrundanInv.map_cupL` this shows that such functors commute with Brundan's leftward
cups and caps (1.14)–(1.18) (`TwoRep.cupL_transfer`, `TwoRep.capL_transfer`). In mate form
(`TwoRep.mateEquiv_eq_of_brundan`): for second adjunctions `E₀ ⊣ F₀`, `E₀' ⊣ F₀'` whose units are
Brundan's leftward cups, the mate of `pE₀⁻¹` is `pF₀`. The recognition of a mate by its units
is `TwoRep.mateEquiv_eq_of_unit`.
-/

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory

/-- The components of a power of a natural endomorphism (a private copy of
`TwoRep.powComp_natTrans_app` in `KLR.CyclotomicAction.VacuumBubble`, which this file does
not import). -/
private theorem powComp_app {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F : 𝒞 ⥤ 𝒟}
    (x : F ⟶ F) (X : 𝒞) (m : ℕ) : (powComp x m).app X = powComp (x.app X) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [powComp_succ, powComp_succ, NatTrans.comp_app, ih]

variable {𝒜₀ 𝒜₁ 𝒜₂ ℬ₀ ℬ₁ ℬ₂ : Type*} [Category 𝒜₀] [Category 𝒜₁] [Category 𝒜₂]
  [Category ℬ₀] [Category ℬ₁] [Category ℬ₂]
  {F₀ : 𝒜₀ ⥤ 𝒜₁} {E₀ : 𝒜₁ ⥤ 𝒜₀} (a₀ : F₀ ⊣ E₀)
  {F₁ : 𝒜₁ ⥤ 𝒜₂} {E₁ : 𝒜₂ ⥤ 𝒜₁} (a₁ : F₁ ⊣ E₁)
  {F₀' : ℬ₀ ⥤ ℬ₁} {E₀' : ℬ₁ ⥤ ℬ₀} (a₀' : F₀' ⊣ E₀')
  {F₁' : ℬ₁ ⥤ ℬ₂} {E₁' : ℬ₂ ⥤ ℬ₁} (a₁' : F₁' ⊣ E₁')
  {K₀ : 𝒜₀ ⥤ ℬ₀} {K₁ : 𝒜₁ ⥤ ℬ₁} {K₂ : 𝒜₂ ⥤ ℬ₂}
  (pF₀ : F₀ ⋙ K₁ ≅ K₀ ⋙ F₀') (pE₀ : E₀ ⋙ K₀ ≅ K₁ ⋙ E₀')
  (pF₁ : F₁ ⋙ K₂ ≅ K₁ ⋙ F₁') (pE₁ : E₁ ⋙ K₁ ≅ K₂ ⋙ E₁')

/-- The isomorphism `K₁ (F₀ E₀ M) ≅ F₀' E₀' (K₁ M)`. -/
def transferFE (M : 𝒜₁) : K₁.obj (F₀.obj (E₀.obj M)) ≅ F₀'.obj (E₀'.obj (K₁.obj M)) :=
  pF₀.app (E₀.obj M) ≪≫ F₀'.mapIso (pE₀.app M)

/-- The isomorphism `K₁ (E₁ F₁ M) ≅ E₁' F₁' (K₁ M)`. -/
def transferEF (M : 𝒜₁) : K₁.obj (E₁.obj (F₁.obj M)) ≅ E₁'.obj (F₁'.obj (K₁.obj M)) :=
  pE₁.app (F₁.obj M) ≪≫ E₁'.mapIso (pF₁.app M)

variable {a₀ a₁ a₀' a₁' pF₀ pE₀ pF₁ pE₁}

/-- **`K₁` carries Rouquier's rightward crossing to the rightward crossing** (Brundan,
arXiv:1501.00350v1, (1.6)), given that the isomorphisms carry the unit of `F₁ ⊣ E₁` (`hu`), the
counit of `F₀ ⊣ E₀` (`hc`) and the crossing (`hτ`) to those of the primed data. -/
theorem functorSigma_transfer {τ : F₀ ⋙ F₁ ⟶ F₀ ⋙ F₁} {τ' : F₀' ⋙ F₁' ⟶ F₀' ⋙ F₁'}
    (hu : ∀ Y, K₁.map (a₁.unit.app Y) ≫ pE₁.hom.app (F₁.obj Y) =
      a₁'.unit.app (K₁.obj Y) ≫ E₁'.map (pF₁.inv.app Y))
    (hc : ∀ N, F₀'.map (pE₀.hom.app N) ≫ a₀'.counit.app (K₁.obj N) =
      pF₀.inv.app (E₀.obj N) ≫ K₁.map (a₀.counit.app N))
    (hτ : ∀ X, K₂.map (τ.app X) ≫ pF₁.hom.app (F₀.obj X) ≫ F₁'.map (pF₀.hom.app X) =
      pF₁.hom.app (F₀.obj X) ≫ F₁'.map (pF₀.hom.app X) ≫ τ'.app (K₀.obj X))
    (M : 𝒜₁) :
    K₁.map ((NatTrans.functorSigma a₁.unit τ a₀.counit).app M) ≫
        (transferEF pF₁ pE₁ M).hom =
      (transferFE pF₀ pE₀ M).hom ≫
        (NatTrans.functorSigma a₁'.unit τ' a₀'.counit).app (K₁.obj M) := by
  simp only [NatTrans.functorSigma_app, transferEF, transferFE, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  -- move `pE₁` to the left through `E₁ (F₁ ε)` and `E₁ τ`
  have n1 := pE₁.hom.naturality (F₁.map (a₀.counit.app M))
  have n2 := pE₁.hom.naturality (τ.app (E₀.obj M))
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at n1 n2
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% (hu (F₀.obj (E₀.obj M)))]
  -- now everything after the unit is `E₁'` of a composite
  have n3 := a₁'.unit.naturality (pF₀.hom.app (E₀.obj M) ≫ F₀'.map (pE₀.hom.app M))
  simp only [Functor.id_map, Functor.comp_map, Functor.map_comp, Category.assoc] at n3
  rw [reassoc_of% n3]
  congr 1
  simp only [← E₁'.map_comp]
  congr 1
  -- inside `E₁'`
  have n4 := pF₁.hom.naturality (a₀.counit.app M)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at n4
  rw [n4]
  have hτX := hτ (E₀.obj M)
  have e1 : K₂.map (τ.app (E₀.obj M)) ≫ pF₁.hom.app (F₀.obj (E₀.obj M)) =
      pF₁.hom.app (F₀.obj (E₀.obj M)) ≫ F₁'.map (pF₀.hom.app (E₀.obj M)) ≫
        τ'.app (K₀.obj (E₀.obj M)) ≫ F₁'.map (pF₀.inv.app (E₀.obj M)) := by
    rw [← reassoc_of% hτX, ← F₁'.map_comp, Iso.hom_inv_id_app]; simp
  rw [reassoc_of% e1, Iso.inv_hom_id_app_assoc]
  have hcM := hc M
  have e2 : F₁'.map (pF₀.inv.app (E₀.obj M)) ≫ F₁'.map (K₁.map (a₀.counit.app M)) =
      F₁'.map (F₀'.map (pE₀.hom.app M)) ≫ F₁'.map (a₀'.counit.app (K₁.obj M)) := by
    rw [← F₁'.map_comp, ← F₁'.map_comp, hcM]
  rw [e2]
  have n5 := τ'.naturality (pE₀.hom.app M)
  simp only [Functor.comp_map] at n5
  rw [reassoc_of% n5]

/-- **`K₁` carries the dotted rightward caps of (1.8) to the dotted caps** (Brundan,
arXiv:1501.00350v1, (1.8)): `F₀ x₀^m` followed by the counit of `F₀ ⊣ E₀`. -/
theorem dottedCap_transfer {x₀ : F₀ ⟶ F₀} {x₀' : F₀' ⟶ F₀'}
    (hc : ∀ N, F₀'.map (pE₀.hom.app N) ≫ a₀'.counit.app (K₁.obj N) =
      pF₀.inv.app (E₀.obj N) ≫ K₁.map (a₀.counit.app N))
    (hx : ∀ X, K₁.map (x₀.app X) ≫ pF₀.hom.app X = pF₀.hom.app X ≫ x₀'.app (K₀.obj X))
    (M : 𝒜₁) (m : ℕ) :
    K₁.map ((powComp x₀ m).app (E₀.obj M) ≫ a₀.counit.app M) ≫ 𝟙 _ =
      (transferFE pF₀ pE₀ M).hom ≫ (powComp x₀' m).app (E₀'.obj (K₁.obj M)) ≫
        a₀'.counit.app (K₁.obj M) := by
  have hxm : ∀ X, K₁.map ((powComp x₀ m).app X) ≫ pF₀.hom.app X =
      pF₀.hom.app X ≫ (powComp x₀' m).app (K₀.obj X) := by
    intro X
    rw [powComp_app, powComp_app]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [powComp_succ, powComp_succ, K₁.map_comp, Category.assoc, hx, reassoc_of% ih]
  simp only [transferFE, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
    Category.comp_id]
  have n1 := (powComp x₀' m).naturality (pE₀.hom.app M)
  rw [reassoc_of% n1, hc M, ← reassoc_of% (hxm (E₀.obj M)), Iso.hom_inv_id_app_assoc,
    K₁.map_comp]

/-- **`K₁` carries the dotted rightward cups of (1.9) to the dotted cups** (Brundan,
arXiv:1501.00350v1, (1.9)): the unit of `F₁ ⊣ E₁` followed by `E₁ x₁^m`. -/
theorem dottedCup_transfer {x₁ : F₁ ⟶ F₁} {x₁' : F₁' ⟶ F₁'}
    (hu : ∀ Y, K₁.map (a₁.unit.app Y) ≫ pE₁.hom.app (F₁.obj Y) =
      a₁'.unit.app (K₁.obj Y) ≫ E₁'.map (pF₁.inv.app Y))
    (hx : ∀ X, K₂.map (x₁.app X) ≫ pF₁.hom.app X = pF₁.hom.app X ≫ x₁'.app (K₁.obj X))
    (M : 𝒜₁) (m : ℕ) :
    K₁.map (a₁.unit.app M ≫ E₁.map ((powComp x₁ m).app M)) ≫ (transferEF pF₁ pE₁ M).hom =
      𝟙 _ ≫ a₁'.unit.app (K₁.obj M) ≫ E₁'.map ((powComp x₁' m).app (K₁.obj M)) := by
  have hxm : ∀ X, K₂.map ((powComp x₁ m).app X) ≫ pF₁.hom.app X =
      pF₁.hom.app X ≫ (powComp x₁' m).app (K₁.obj X) := by
    intro X
    rw [powComp_app, powComp_app]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [powComp_succ, powComp_succ, K₂.map_comp, Category.assoc, hx, reassoc_of% ih]
  simp only [transferEF, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
    Category.id_comp, K₁.map_comp]
  have n1 := pE₁.hom.naturality ((powComp x₁ m).app M)
  simp only [Functor.comp_map] at n1
  rw [reassoc_of% n1, reassoc_of% (hu M), ← E₁'.map_comp, ← E₁'.map_comp, hxm M,
    Iso.inv_hom_id_app_assoc]

/-- **A mate is recognised by its compatibility with the units**: if
`G η₁ ≫ β_{L₁ c} = η₂ ≫ R₂ α_c` for every `c`, then `β` is the mate of `α`. -/
theorem mateEquiv_eq_of_unit {𝒞₁ 𝒞₂ 𝒞₃ 𝒞₄ : Type*} [Category 𝒞₁] [Category 𝒞₂] [Category 𝒞₃]
    [Category 𝒞₄] {G : 𝒞₁ ⥤ 𝒞₂} {H : 𝒞₃ ⥤ 𝒞₄} {L₁ : 𝒞₁ ⥤ 𝒞₃} {R₁ : 𝒞₃ ⥤ 𝒞₁}
    {L₂ : 𝒞₂ ⥤ 𝒞₄} {R₂ : 𝒞₄ ⥤ 𝒞₂} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ c, G.map (adj₁.unit.app c) ≫ β.natTrans.app (L₁.obj c) =
      adj₂.unit.app (G.obj c) ≫ R₂.map (α.natTrans.app c)) :
    mateEquiv adj₁ adj₂ α = β := by
  have key : ∀ (γ : TwoSquare R₁ H G R₂) d, γ.natTrans.app d =
      G.map (adj₁.unit.app (R₁.obj d)) ≫ γ.natTrans.app (L₁.obj (R₁.obj d)) ≫
        R₂.map (H.map (adj₁.counit.app d)) := by
    intro γ d
    have hn := γ.natTrans.naturality (adj₁.counit.app d)
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hn
    rw [← hn, ← G.map_comp_assoc, adj₁.right_triangle_components]
    simp
  ext d
  rw [key (mateEquiv adj₁ adj₂ α) d, key β d, ← Category.assoc, ← Category.assoc, h]
  congr 1
  exact unit_mateEquiv adj₁ adj₂ α _

section Leftward

variable [Preadditive 𝒜₁] [Preadditive ℬ₁] [K₁.Additive]
  {τ : F₀ ⋙ F₁ ⟶ F₀ ⋙ F₁} {τ' : F₀' ⋙ F₁' ⟶ F₀' ⋙ F₁'}
  {x₀ : F₀ ⟶ F₀} {x₀' : F₀' ⟶ F₀'} {x₁ : F₁ ⟶ F₁} {x₁' : F₁' ⟶ F₁'}
  (hu : ∀ Y, K₁.map (a₁.unit.app Y) ≫ pE₁.hom.app (F₁.obj Y) =
    a₁'.unit.app (K₁.obj Y) ≫ E₁'.map (pF₁.inv.app Y))
  (hc : ∀ N, F₀'.map (pE₀.hom.app N) ≫ a₀'.counit.app (K₁.obj N) =
    pF₀.inv.app (E₀.obj N) ≫ K₁.map (a₀.counit.app N))
  (hτ : ∀ X, K₂.map (τ.app X) ≫ pF₁.hom.app (F₀.obj X) ≫ F₁'.map (pF₀.hom.app X) =
    pF₁.hom.app (F₀.obj X) ≫ F₁'.map (pF₀.hom.app X) ≫ τ'.app (K₀.obj X))
  (hx₀ : ∀ X, K₁.map (x₀.app X) ≫ pF₀.hom.app X = pF₀.hom.app X ≫ x₀'.app (K₀.obj X))
  (hx₁ : ∀ X, K₂.map (x₁.app X) ≫ pF₁.hom.app X = pF₁.hom.app X ≫ x₁'.app (K₁.obj X))

include hu hc hτ hx₀ hx₁

/-- **Functors commuting with Rouquier's data commute with Brundan's leftward cup** (Brundan,
arXiv:1501.00350v1, (1.14), (1.18)). `L` is the inverse datum of (1.12) or (1.13) at `M` for the
rightward crossing, dotted caps and dotted cups of the unprimed data, `L₂` that at `K₁ M` of the
primed data; their weights `h`, `h₂` are arbitrary. -/
theorem cupL_transfer (M : 𝒜₁) {h h₂ : ℤ}
    (L : BrundanInv ((NatTrans.functorSigma a₁.unit τ a₀.counit).app M)
      (fun m => (powComp x₀ m).app (E₀.obj M) ≫ a₀.counit.app M)
      (fun m => a₁.unit.app M ≫ E₁.map ((powComp x₁ m).app M)) h)
    (L₂ : BrundanInv ((NatTrans.functorSigma a₁'.unit τ' a₀'.counit).app (K₁.obj M))
      (fun m => (powComp x₀' m).app (E₀'.obj (K₁.obj M)) ≫ a₀'.counit.app (K₁.obj M))
      (fun m => a₁'.unit.app (K₁.obj M) ≫ E₁'.map ((powComp x₁' m).app (K₁.obj M))) h₂) :
    K₁.map L.cupL ≫ (transferFE pF₀ pE₀ M).hom = L₂.cupL := by
  have := BrundanInv.map_cupL K₁ (transferFE pF₀ pE₀ M) (transferEF pF₁ pE₁ M)
    (Iso.refl _) (functorSigma_transfer hu hc hτ M) (dottedCap_transfer hc hx₀ M)
    (dottedCup_transfer hu hx₁ M) L L₂
  simpa using this

/-- **Functors commuting with Rouquier's data commute with Brundan's leftward cap** (Brundan,
arXiv:1501.00350v1, (1.15), (1.17)). -/
theorem capL_transfer (M : 𝒜₁) {h h₂ : ℤ}
    (L : BrundanInv ((NatTrans.functorSigma a₁.unit τ a₀.counit).app M)
      (fun m => (powComp x₀ m).app (E₀.obj M) ≫ a₀.counit.app M)
      (fun m => a₁.unit.app M ≫ E₁.map ((powComp x₁ m).app M)) h)
    (L₂ : BrundanInv ((NatTrans.functorSigma a₁'.unit τ' a₀'.counit).app (K₁.obj M))
      (fun m => (powComp x₀' m).app (E₀'.obj (K₁.obj M)) ≫ a₀'.counit.app (K₁.obj M))
      (fun m => a₁'.unit.app (K₁.obj M) ≫ E₁'.map ((powComp x₁' m).app (K₁.obj M))) h₂) :
    K₁.map L.capL = (transferEF pF₁ pE₁ M).hom ≫ L₂.capL := by
  have := BrundanInv.map_capL K₁ (transferFE pF₀ pE₀ M) (transferEF pF₁ pE₁ M)
    (Iso.refl _) (functorSigma_transfer hu hc hτ M) (dottedCap_transfer hc hx₀ M)
    (dottedCup_transfer hu hx₁ M) L L₂
  simpa using this

/-- **Functors commuting with Rouquier's data commute with any second adjunction given by
Brundan's formulas**, in mate form (Brundan, arXiv:1501.00350v1, Definition 1.2, (1.14) and
(1.18)): let `b : E₀ ⊣ F₀` and `b' : E₀' ⊣ F₀'` be adjunctions whose units are, at every object,
Brundan's leftward cups `BrundanInv.cupL` of the Rouquier data multiplied by an integer `s h`
that depends only on the weight `h` (for instance a sign normalisation such as Brundan's
`(-1)^{⟨hᵢ, λ⟩ + 1}`, or the sign change caused by a sign convention for the crossing). Then the
mate of the inverse of `pE₀ : E₀ ⋙ K₀ ≅ K₁ ⋙ E₀'` along `b` and `b'` is
`pF₀ : F₀ ⋙ K₁ ≅ K₀ ⋙ F₀'`. The weights `h M` and `h' (K₁ M)` may differ; then `K₁ M` is zero. -/
theorem mateEquiv_eq_of_brundan (b : E₀ ⊣ F₀) (b' : E₀' ⊣ F₀') {h : 𝒜₁ → ℤ} {h' : ℬ₁ → ℤ}
    (L : ∀ M, BrundanInv ((NatTrans.functorSigma a₁.unit τ a₀.counit).app M)
      (fun m => (powComp x₀ m).app (E₀.obj M) ≫ a₀.counit.app M)
      (fun m => a₁.unit.app M ≫ E₁.map ((powComp x₁ m).app M)) (h M))
    (L' : ∀ N, BrundanInv ((NatTrans.functorSigma a₁'.unit τ' a₀'.counit).app N)
      (fun m => (powComp x₀' m).app (E₀'.obj N) ≫ a₀'.counit.app N)
      (fun m => a₁'.unit.app N ≫ E₁'.map ((powComp x₁' m).app N)) (h' N))
    (s : ℤ → ℤ) (hb : ∀ M, b.unit.app M = s (h M) • (L M).cupL)
    (hb' : ∀ N, b'.unit.app N = s (h' N) • (L' N).cupL) :
    (mateEquiv b b' (TwoSquare.mk _ _ _ _ pE₀.inv)).natTrans = pF₀.hom := by
  refine congrArg TwoSquare.natTrans (mateEquiv_eq_of_unit b b' _ (TwoSquare.mk _ _ _ _ _)
    fun M => ?_)
  change K₁.map (b.unit.app M) ≫ pF₀.hom.app (E₀.obj M) =
    b'.unit.app (K₁.obj M) ≫ F₀'.map (pE₀.inv.app M)
  by_cases hw : h M = h' (K₁.obj M)
  · have e := cupL_transfer hu hc hτ hx₀ hx₁ M (L M) (L' (K₁.obj M))
    rw [transferFE, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at e
    rw [hb, hb', show s (h' (K₁.obj M)) = s (h M) by rw [hw], ← e, Functor.map_zsmul]
    simp
  · exact ((L M).transfer K₁ (transferFE pF₀ pE₀ M) (transferEF pF₁ pE₁ M) (Iso.refl _)
      (functorSigma_transfer hu hc hτ M) (dottedCap_transfer hc hx₀ M)
      (dottedCup_transfer hu hx₁ M)).isZero_of_ne (L' (K₁.obj M)) hw |>.eq_of_src _ _

end Leftward

end Categorification.TwoRep
