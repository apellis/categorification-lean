/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.Sl2Categorification.DividedPowerSocle
import Categorification.Sl2Categorification.DualNilHecke

/-!
# Divided powers as functors

Chuang–Rouquier, arXiv:math/0407205v2, §5.2.2: for an `𝔰𝔩₂`-categorification, the divided power
`E^{(n)}` is the image of the idempotent `e_n` of the nilHecke algebra `NH_n` acting on the
functor `Eⁿ`, and **Lemma 5.13** gives `Eⁿ ≃ n! · E^{(n)}`. Using an adjoint pair `(F, E)`, the
action of `NH_n` on `Eⁿ` gives an action of `NH_nᵒᵖ` on `Fⁿ`, and the same definitions apply to
`F` ("the definitions and results above have counterparts for `E` replaced by `F`").
`Categorification.Sl2Categorification.DividedPowers` treats `E^{(n)} M` object by object
(`NilHeckeData.divObj`); this file makes the divided powers functors.

For an endofunctor `G` of an abelian category and an idempotent `e ∈ End G`, `imageFunctor G e`
sends `M` to `image (e_M)`, with the inclusion `imageι` and the projection `imageπ`. It is a
retract of `G`, so it is additive, `k`-linear and exact when `G` is. Along an adjunction
`L ⊣ R`, the images of an idempotent of `End R` and of its conjugate in `End L` are adjoint
(`imageAdjunction`).

## Main definitions

* `NilHeckeData.divFunctor D k n`: the functor `E^{(n)}`, with objects `D.divObj k n M`.
* `NilHeckeData.leftPow F n`, `NilHeckeData.adjPow`: `Fⁿ ⊣ Eⁿ` from `F ⊣ E` (with `Fⁿ`
  composed in the order that makes the iterated adjunction definitional).
* `NilHeckeData.divFunctorLeft D adj k n`: the functor `F^{(n)}`, the image of the idempotent of
  `End (Fⁿ)` conjugate to `e_n` along `Fⁿ ⊣ Eⁿ`.
* `NilHeckeData.divFunctorRight D k adj' n`: for a right adjoint `G` of `E` (`adj' : E ⊣ G`),
  the functor `G^{(n)}`, the image of the idempotent of `End (Gⁿ)` conjugate to `e_n`.

## Main results

* `NilHeckeData.exists_divFunctorIso`: **Chuang–Rouquier, Lemma 5.13**, functor form:
  `(E^{(n)})^{⊕ n!} ≅ Eⁿ`; `NilHeckeData.exists_divFunctorLeftIso`: the same for `F`.
* `NilHeckeData.divAdjunction`: `F^{(n)} ⊣ E^{(n)}`; `NilHeckeData.divAdjunctionRight`:
  `E^{(n)} ⊣ G^{(n)}`, with `NilHeckeData.exists_divFunctorRightIso`: `(G^{(n)})^{⊕ n!} ≅ Gⁿ`.
* `imageFunctor_preservesFiniteLimits`, `imageFunctor_preservesFiniteColimits`: the divided powers
  of an exact functor are exact; `imageFunctor_linear`: they are `k`-linear.
-/

namespace Categorification.Sl2

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### The image of an idempotent natural endomorphism -/

section ImageFunctor

variable (G : C ⥤ C) (e : End G) (he : e * e = e)

omit [Abelian C] in
include he in
@[reassoc]
theorem app_idem (M : C) : e.app M ≫ e.app M = e.app M :=
  congrArg (fun t : End G => t.app M) he

include he in
@[reassoc]
theorem imageι_app_idem (M : C) : image.ι (e.app M) ≫ e.app M = image.ι (e.app M) := by
  rw [← cancel_epi (factorThruImage (e.app M)), image.fac_assoc, app_idem G e he, image.fac]

include he in
@[reassoc]
theorem app_idem_factorThruImage (M : C) :
    e.app M ≫ factorThruImage (e.app M) = factorThruImage (e.app M) := by
  rw [← cancel_mono (image.ι (e.app M)), Category.assoc, image.fac, app_idem G e he]

include he in
@[reassoc]
theorem imageι_factorThruImage (M : C) :
    image.ι (e.app M) ≫ factorThruImage (e.app M) = 𝟙 _ := by
  rw [← cancel_mono (image.ι (e.app M)), Category.assoc, image.fac, imageι_app_idem G e he,
    Category.id_comp]

/-- The functor `M ↦ image (e_M)` for an idempotent `e ∈ End G`. -/
noncomputable def imageFunctor : C ⥤ C where
  obj M := image (e.app M)
  map f := image.ι (e.app _) ≫ G.map f ≫ factorThruImage (e.app _)
  map_id M := by rw [G.map_id, Category.id_comp, imageι_factorThruImage G e he]
  map_comp f g := by
    simp only [Category.assoc, G.map_comp, image.fac_assoc, ← e.naturality_assoc,
      app_idem_factorThruImage G e he]

/-- The inclusion `image e ⟶ G`. -/
@[simps]
noncomputable def imageι : imageFunctor G e he ⟶ G where
  app M := image.ι (e.app M)
  naturality M M' f := by
    change (image.ι (e.app M) ≫ G.map f ≫ factorThruImage (e.app M')) ≫ image.ι _ = _
    rw [Category.assoc, Category.assoc, image.fac, e.naturality, imageι_app_idem_assoc G e he]
    rfl

/-- The projection `G ⟶ image e`. -/
@[simps]
noncomputable def imageπ : G ⟶ imageFunctor G e he where
  app M := factorThruImage (e.app M)
  naturality M M' f := by
    change G.map f ≫ factorThruImage (e.app M') =
      factorThruImage (e.app M) ≫ image.ι (e.app M) ≫ G.map f ≫ factorThruImage (e.app M')
    rw [image.fac_assoc, ← e.naturality_assoc, app_idem_factorThruImage G e he]

theorem imageπ_imageι : imageπ G e he ≫ imageι G e he = e := by
  ext M; exact image.fac _

theorem imageι_imageπ : imageι G e he ≫ imageπ G e he = 𝟙 _ := by
  ext M; exact imageι_factorThruImage G e he M

instance [G.Additive] : (imageFunctor G e he).Additive where
  map_add {M M'} f g := by
    change image.ι _ ≫ G.map (f + g) ≫ _ = image.ι _ ≫ G.map f ≫ _ + image.ι _ ≫ G.map g ≫ _
    rw [G.map_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl

/-- The image of an idempotent endomorphism of a `k`-linear functor is `k`-linear. -/
instance imageFunctor_linear (k : Type*) [Semiring k] [Linear k C] [G.Linear k] :
    (imageFunctor G e he).Linear k where
  map_smul {M M'} f c := by
    change image.ι _ ≫ G.map (c • f) ≫ _ = c • (image.ι _ ≫ G.map f ≫ _)
    rw [G.map_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

/-- A retract of an exact functor maps exact sequences to exact sequences. -/
theorem imageFunctor_map_exact [G.Additive] [G.PreservesHomology] (S : ShortComplex C)
    (hS : S.Exact) : (S.map (imageFunctor G e he)).Exact := by
  have hG : (S.map G).Exact := hS.map G
  rw [ShortComplex.exact_iff_isZero_homology] at hG ⊢
  let i : S.map (imageFunctor G e he) ⟶ S.map G := S.mapNatTrans (imageι G e he)
  let p : S.map G ⟶ S.map (imageFunctor G e he) := S.mapNatTrans (imageπ G e he)
  have hip : i ≫ p = 𝟙 _ := by
    ext <;> exact imageι_factorThruImage G e he _
  have : IsSplitMono (ShortComplex.homologyMap i) :=
    IsSplitMono.mk' ⟨ShortComplex.homologyMap p, by
      rw [← ShortComplex.homologyMap_comp, hip, ShortComplex.homologyMap_id]⟩
  exact IsZero.of_mono (ShortComplex.homologyMap i) hG

instance [G.Additive] [G.PreservesHomology] : (imageFunctor G e he).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (imageFunctor_map_exact G e he)

/-- The image of an idempotent endomorphism of an exact functor is exact. -/
instance imageFunctor_preservesFiniteLimits [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : PreservesFiniteLimits (imageFunctor G e he) :=
  (imageFunctor G e he).preservesFiniteLimits_of_preservesHomology

/-- The image of an idempotent endomorphism of an exact functor is exact. -/
instance imageFunctor_preservesFiniteColimits [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : PreservesFiniteColimits (imageFunctor G e he) :=
  (imageFunctor G e he).preservesFiniteColimits_of_preservesHomology

end ImageFunctor

/-! ### Splittings through copies of an idempotent -/

section Splitting

variable {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [HasFiniteBiproducts 𝒟]

/-- If `1 ∈ End Y` splits through copies of the idempotent `e = p ≫ i`, where `i ≫ p = 𝟙 Z`
(`b_j a_{j'} = δ_{j j'} e`, `∑ a_j b_j = 1`), then `Y ≅ Z^{⊕ J}`. -/
noncomputable def isoBiproductOfIsSplitting {Y Z : 𝒟} (i : Z ⟶ Y) (p : Y ⟶ Z) (hip : i ≫ p = 𝟙 Z)
    {e : End Y} (hpi : p ≫ i = e) {J : Type} [Fintype J] [DecidableEq J] {a b : J → End Y}
    (h : Graded.IsSplitting 1 (fun _ => e) a b) : (⨁ fun _ : J => Z) ≅ Y := by
  have heb : ∀ j, b j ≫ p ≫ i = b j := fun j => by
    have : e * b j = b j := by
      conv_rhs => rw [← mul_one (b j), ← h.sum_eq, Finset.mul_sum]
      simp_rw [← mul_assoc, h.mul_eq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    rw [hpi]; exact this
  let B : Bicone (fun _ : J => Z) :=
    { pt := Y
      π := fun j => b j ≫ p
      ι := fun j => i ≫ a j
      ι_π := fun j j' => by
        split_ifs with hjj
        · subst hjj
          have hab : a j ≫ b j = p ≫ i := by rw [hpi]; simpa using h.mul_eq j j
          rw [eqToHom_refl, Category.assoc, reassoc_of% hab, reassoc_of% hip, hip]
        · have hab : a j ≫ b j' = 0 := by simpa [Ne.symm hjj] using h.mul_eq j' j
          rw [Category.assoc, reassoc_of% hab, zero_comp, comp_zero] }
  have total : ∑ j, B.π j ≫ B.ι j = 𝟙 B.pt := by
    have : ∀ j, B.π j ≫ B.ι j = a j * b j := fun j => by
      change (b j ≫ p) ≫ i ≫ a j = _
      rw [Category.assoc, ← Category.assoc p, ← Category.assoc, heb]
      rfl
    simp_rw [this]
    exact h.sum_eq
  exact (biproduct.uniqueUpToIso _ (isBilimitOfTotal B total)).symm

end Splitting

/-! ### Adjoint images of conjugate idempotents -/

section Adjunction

variable {L R : C ⥤ C} (adj : L ⊣ R)

omit [Abelian C] in
/-- The conjugate of `ε ∈ End L` along `L ⊣ R` is compatible with the hom-equivalence:
`(g ≫ ε^∨_Y)^♭ = ε_X ≫ g^♭`. -/
theorem homEquiv_symm_comp_mateEnd (ε : End L) {X Y : C} (g : X ⟶ R.obj Y) :
    (adj.homEquiv X Y).symm (g ≫ (mateEnd adj ε).app Y) = ε.app X ≫ (adj.homEquiv X Y).symm g := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, L.map_comp, Category.assoc,
    mateEnd, conjugateEquiv_counit, ← ε.naturality_assoc]

variable (ε : End L) (hε : ε * ε = ε)

omit [Abelian C] in
include hε in
theorem mateEnd_idem : mateEnd adj ε * mateEnd adj ε = mateEnd adj ε := by
  rw [← mateEnd_mul, hε]

omit [Abelian C] in
theorem homEquiv_mateEnd (ε : End L) {X Y : C} (f : L.obj X ⟶ Y) :
    adj.homEquiv X Y (ε.app X ≫ f) = adj.homEquiv X Y f ≫ (mateEnd adj ε).app Y := by
  apply (adj.homEquiv X Y).symm.injective
  rw [Equiv.symm_apply_apply, homEquiv_symm_comp_mateEnd, Equiv.symm_apply_apply]

/-- **Images of conjugate idempotents are adjoint**: for an idempotent `ε ∈ End L` and its
conjugate `e = ε^∨ ∈ End R` along `L ⊣ R`, `image ε ⊣ image e`. -/
noncomputable def imageAdjunction {e : End R} (he : e * e = e) (hεe : mateEnd adj ε = e) :
    imageFunctor L ε hε ⊣ imageFunctor R e he := by
  subst hεe
  exact Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := adj.homEquiv X Y (factorThruImage (ε.app X) ≫ f) ≫
            factorThruImage ((mateEnd adj ε).app Y)
          invFun g := image.ι (ε.app X) ≫
            (adj.homEquiv X Y).symm (g ≫ image.ι ((mateEnd adj ε).app Y))
          left_inv f := by
            dsimp only
            erw [Category.assoc, image.fac, homEquiv_symm_comp_mateEnd, Equiv.symm_apply_apply,
              imageι_app_idem_assoc L ε hε, imageι_factorThruImage_assoc L ε hε]
          right_inv g := by
            dsimp only
            erw [image.fac_assoc, ← homEquiv_symm_comp_mateEnd, Equiv.apply_symm_apply,
              Category.assoc, Category.assoc, imageι_app_idem_assoc R _ he,
              imageι_factorThruImage R _ he]
            exact Category.comp_id _ }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        change image.ι (ε.app X') ≫ (adj.homEquiv X' Y).symm ((f ≫ g) ≫ _) =
          (image.ι (ε.app X') ≫ L.map f ≫ factorThruImage (ε.app X)) ≫
            image.ι (ε.app X) ≫ _
        erw [Category.assoc, adj.homEquiv_naturality_left_symm, Category.assoc, Category.assoc,
          image.fac_assoc, ε.naturality_assoc, imageι_app_idem_assoc L ε hε]
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        revert f
        change ∀ f : image (ε.app X) ⟶ Y,
          adj.homEquiv X Y' (factorThruImage (ε.app X) ≫ f ≫ g) ≫ _ =
          (adj.homEquiv X Y (factorThruImage (ε.app X) ≫ f) ≫
            factorThruImage ((mateEnd adj ε).app Y)) ≫
            image.ι ((mateEnd adj ε).app Y) ≫ R.map g ≫ factorThruImage _
        intro f
        rw [← Category.assoc _ f g, adj.homEquiv_naturality_right, Category.assoc,
          Category.assoc, image.fac_assoc, ← (mateEnd adj ε).naturality_assoc,
          app_idem_factorThruImage R _ he] }

end Adjunction

/-! ### The divided powers `E^{(n)}` and `F^{(n)}` -/

/-- `Fⁿ` composed as `F ⋙ (F ⋙ ⋯)`, so that `F ⊣ E` gives `Fⁿ ⊣ Eⁿ` (`adjPow`) with
`Eⁿ⁺¹ = Eⁿ ⋙ E` as in `Epow`. -/
def leftPow (F : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => F ⋙ leftPow F n

/-- `Fⁿ ⊣ Eⁿ` from `F ⊣ E`. -/
def adjPow {F E : C ⥤ C} (adj : F ⊣ E) : (n : ℕ) → leftPow F n ⊣ Epow E n
  | 0 => Adjunction.id
  | n + 1 => adj.comp (adjPow adj n)

instance leftPow_additive (F : C ⥤ C) [F.Additive] : ∀ n, (leftPow F n).Additive
  | 0 => inferInstanceAs (𝟭 C).Additive
  | n + 1 => have := leftPow_additive F n; inferInstanceAs (F ⋙ leftPow F n).Additive

instance leftPow_linear (k : Type*) [Semiring k] [Linear k C] (F : C ⥤ C) [F.Linear k] :
    ∀ n, (leftPow F n).Linear k
  | 0 => inferInstanceAs ((𝟭 C).Linear k)
  | n + 1 => have := leftPow_linear k F n; inferInstanceAs ((F ⋙ leftPow F n).Linear k)

instance leftPow_preservesFiniteLimits (F : C ⥤ C) [PreservesFiniteLimits F] :
    ∀ n, PreservesFiniteLimits (leftPow F n)
  | 0 => inferInstanceAs (PreservesFiniteLimits (𝟭 C))
  | n + 1 => have := leftPow_preservesFiniteLimits F n
    inferInstanceAs (PreservesFiniteLimits (F ⋙ leftPow F n))

instance leftPow_preservesFiniteColimits (F : C ⥤ C) [PreservesFiniteColimits F] :
    ∀ n, PreservesFiniteColimits (leftPow F n)
  | 0 => inferInstanceAs (PreservesFiniteColimits (𝟭 C))
  | n + 1 => have := leftPow_preservesFiniteColimits F n
    inferInstanceAs (PreservesFiniteColimits (F ⋙ leftPow F n))

instance epow_additive (E : C ⥤ C) [E.Additive] : ∀ n, (Epow E n).Additive
  | 0 => inferInstanceAs (𝟭 C).Additive
  | n + 1 => have := epow_additive E n; inferInstanceAs (Epow E n ⋙ E).Additive

instance epow_linear (k : Type*) [Semiring k] [Linear k C] (E : C ⥤ C) [E.Linear k] :
    ∀ n, (Epow E n).Linear k
  | 0 => inferInstanceAs ((𝟭 C).Linear k)
  | n + 1 => have := epow_linear k E n; inferInstanceAs ((Epow E n ⋙ E).Linear k)

instance epow_preservesFiniteLimits (E : C ⥤ C) [PreservesFiniteLimits E] :
    ∀ n, PreservesFiniteLimits (Epow E n)
  | 0 => inferInstanceAs (PreservesFiniteLimits (𝟭 C))
  | n + 1 => have := epow_preservesFiniteLimits E n
    inferInstanceAs (PreservesFiniteLimits (Epow E n ⋙ E))

instance epow_preservesFiniteColimits (E : C ⥤ C) [PreservesFiniteColimits E] :
    ∀ n, PreservesFiniteColimits (Epow E n)
  | 0 => inferInstanceAs (PreservesFiniteColimits (𝟭 C))
  | n + 1 => have := epow_preservesFiniteColimits E n
    inferInstanceAs (PreservesFiniteColimits (Epow E n ⋙ E))

/-- `Eⁿ ⊣ Gⁿ` from `E ⊣ G`. -/
def adjPowRight {E G : C ⥤ C} (adj : E ⊣ G) : (n : ℕ) → Epow E n ⊣ leftPow G n
  | 0 => Adjunction.id
  | n + 1 => (adjPowRight adj n).comp adj

theorem hasFiniteBiproducts_functor : HasFiniteBiproducts (C ⥤ C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

attribute [local instance] hasFiniteBiproducts_functor

namespace NilHeckeData

open NilHecke

variable {E : C ⥤ C} [E.Additive] (D : NilHeckeData E) (k : Type*) [Field k] [Linear k C]

/-- The idempotent `e_n = x^δ ∂_{w_0}` of `NH_n`, acting on `Eⁿ`. -/
noncomputable abbrev idem (n : ℕ) : End (Epow E n) :=
  D.γ (k := k) n ⟨idemNH k n, idemNH_mem⟩

theorem idem_mul_idem (n : ℕ) : D.idem k n * D.idem k n = D.idem k n := by
  rw [← map_mul]
  exact congrArg _ (Subtype.ext isIdempotentElem_idemNH)

/-- **The divided power `E^{(n)}`** (Chuang–Rouquier, §5.2.2): the image of `e_n` acting on
`Eⁿ`. Its objects are `D.divObj k n M`. -/
noncomputable def divFunctor (n : ℕ) : C ⥤ C :=
  imageFunctor (Epow E n) (D.idem k n) (D.idem_mul_idem k n)

theorem divFunctor_obj (n : ℕ) (M : C) : (D.divFunctor k n).obj M = D.divObj k n M := rfl

instance (n : ℕ) : (D.divFunctor k n).Additive := inferInstanceAs (imageFunctor _ _ _).Additive

/-- `E^{(n)}` is `k`-linear when `E` is. -/
instance [E.Linear k] (n : ℕ) : (D.divFunctor k n).Linear k :=
  inferInstanceAs ((imageFunctor _ _ _).Linear k)

/-- `E^{(n)}` is exact when `E` is. -/
instance [PreservesFiniteLimits E] [PreservesFiniteColimits E] (n : ℕ) :
    PreservesFiniteLimits (D.divFunctor k n) :=
  inferInstanceAs (PreservesFiniteLimits (imageFunctor _ _ _))

/-- `E^{(n)}` is exact when `E` is. -/
instance [PreservesFiniteLimits E] [PreservesFiniteColimits E] (n : ℕ) :
    PreservesFiniteColimits (D.divFunctor k n) :=
  inferInstanceAs (PreservesFiniteColimits (imageFunctor _ _ _))

/-- **Chuang–Rouquier, Lemma 5.13**, functor form: `(E^{(n)})^{⊕ n!} ≅ Eⁿ`. -/
theorem exists_divFunctorIso (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n.factorial ∧
      Nonempty ((⨁ fun _ : J => D.divFunctor k n) ≅ Epow E n) := by
  obtain ⟨J, _, _, a, b, hc, hS⟩ := exists_isSplitting_one_idemNH k n
  have h := hS.map (D.γ (k := k) n)
  rw [map_one] at h
  exact ⟨J, inferInstance, inferInstance, hc,
    ⟨isoBiproductOfIsSplitting _ _ (imageι_imageπ _ _ _) (imageπ_imageι _ _ _) h⟩⟩

variable {F : C ⥤ C} (adj : F ⊣ E)

/-- The idempotent of `End (Fⁿ)` conjugate to `e_n` along `Fⁿ ⊣ Eⁿ`. -/
noncomputable def idemLeft (n : ℕ) : End (leftPow F n) :=
  (conjugateEquiv (adjPow adj n) (adjPow adj n)).symm (D.idem k n)

theorem mateEnd_idemLeft (n : ℕ) : mateEnd (adjPow adj n) (D.idemLeft k adj n) = D.idem k n :=
  Equiv.apply_symm_apply _ _

theorem idemLeft_mul_idemLeft (n : ℕ) :
    D.idemLeft k adj n * D.idemLeft k adj n = D.idemLeft k adj n := by
  apply (conjugateEquiv (adjPow adj n) (adjPow adj n)).injective
  change mateEnd _ (_ * _) = mateEnd _ _
  rw [mateEnd_mul, mateEnd_idemLeft, idem_mul_idem]

/-- **The divided power `F^{(n)}`** (Chuang–Rouquier, §5.2.2, via the adjoint pair `(F, E)`):
the image of the idempotent of `End (Fⁿ)` conjugate to `e_n`. -/
noncomputable def divFunctorLeft (n : ℕ) : C ⥤ C :=
  imageFunctor (leftPow F n) (D.idemLeft k adj n) (D.idemLeft_mul_idemLeft k adj n)

instance [F.Additive] (n : ℕ) : (D.divFunctorLeft k adj n).Additive :=
  inferInstanceAs (imageFunctor _ _ _).Additive

/-- `F^{(n)}` is `k`-linear when `F` is. -/
instance [F.Additive] [F.Linear k] (n : ℕ) : (D.divFunctorLeft k adj n).Linear k :=
  inferInstanceAs ((imageFunctor _ _ _).Linear k)

/-- `F^{(n)}` is exact when `F` is. -/
instance [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℕ) :
    PreservesFiniteLimits (D.divFunctorLeft k adj n) :=
  inferInstanceAs (PreservesFiniteLimits (imageFunctor _ _ _))

/-- `F^{(n)}` is exact when `F` is. -/
instance [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℕ) :
    PreservesFiniteColimits (D.divFunctorLeft k adj n) :=
  inferInstanceAs (PreservesFiniteColimits (imageFunctor _ _ _))

/-- **`F^{(n)} ⊣ E^{(n)}`**. -/
noncomputable def divAdjunction (n : ℕ) : D.divFunctorLeft k adj n ⊣ D.divFunctor k n :=
  imageAdjunction (adjPow adj n) _ (D.idemLeft_mul_idemLeft k adj n) (D.idem_mul_idem k n)
    (D.mateEnd_idemLeft k adj n)

/-- **Chuang–Rouquier, Lemma 5.13**, for `F`: `(F^{(n)})^{⊕ n!} ≅ Fⁿ`. -/
theorem exists_divFunctorLeftIso [F.Additive] (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n.factorial ∧
      Nonempty ((⨁ fun _ : J => D.divFunctorLeft k adj n) ≅ leftPow F n) := by
  obtain ⟨J, _, _, a, b, hc, hS⟩ := exists_isSplitting_one_idemNH k n
  have h := hS.map (D.γ (k := k) n)
  rw [map_one] at h
  let σ := (conjugateEquiv (adjPow adj n) (adjPow adj n)).symm
  have hσ : ∀ x, mateEnd (adjPow adj n) (σ x) = x := fun x => Equiv.apply_symm_apply _ _
  have inj : Function.Injective (mateEnd (adjPow adj n)) :=
    (conjugateEquiv (adjPow adj n) (adjPow adj n)).injective
  have h' : Graded.IsSplitting (1 : End (leftPow F n)) (fun _ => D.idemLeft k adj n)
      (fun j => σ (D.γ (k := k) n (b j))) (fun j => σ (D.γ (k := k) n (a j))) :=
    { mul_eq := fun i j => by
        apply inj
        rw [mateEnd_mul, hσ, hσ]
        rw [h.mul_eq j i]
        by_cases hij : i = j
        · subst hij; simp [mateEnd_idemLeft]
        · simp [hij, Ne.symm hij, mateEnd_zero]
      sum_eq := by
        apply inj
        change mateEndAdd (adjPow adj n) _ = _
        rw [map_sum, mateEnd_one]
        change ∑ j, mateEnd (adjPow adj n) (_ * _) = _
        simp only [mateEnd_mul, hσ]
        exact h.sum_eq }
  exact ⟨J, inferInstance, inferInstance, hc,
    ⟨isoBiproductOfIsSplitting _ _ (imageι_imageπ _ _ _) (imageπ_imageι _ _ _) h'⟩⟩

/-! ### A nilHecke action on a left adjoint -/

variable {G : C ⥤ C} (adj' : E ⊣ G)

/-- The idempotent of `End (Gⁿ)` conjugate to `e_n` along `Eⁿ ⊣ Gⁿ`. -/
noncomputable def idemRight (n : ℕ) : End (leftPow G n) :=
  mateEnd (adjPowRight adj' n) (D.idem k n)

theorem idemRight_mul_idemRight (n : ℕ) :
    D.idemRight k adj' n * D.idemRight k adj' n = D.idemRight k adj' n := by
  rw [idemRight, ← mateEnd_mul, idem_mul_idem]

/-- **The divided power `G^{(n)}`** of the right adjoint `G` of `E` (Chuang–Rouquier, §5.2.2,
via the adjoint pair `(E, G)`): the image of the idempotent of `End (Gⁿ)` conjugate to `e_n`. -/
noncomputable def divFunctorRight (n : ℕ) : C ⥤ C :=
  imageFunctor (leftPow G n) (D.idemRight k adj' n) (D.idemRight_mul_idemRight k adj' n)

instance [G.Additive] (n : ℕ) : (D.divFunctorRight k adj' n).Additive :=
  inferInstanceAs (imageFunctor _ _ _).Additive

/-- `G^{(n)}` is `k`-linear when `G` is. -/
instance [G.Additive] [G.Linear k] (n : ℕ) : (D.divFunctorRight k adj' n).Linear k :=
  inferInstanceAs ((imageFunctor _ _ _).Linear k)

/-- `G^{(n)}` is exact when `G` is. -/
instance [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (n : ℕ) :
    PreservesFiniteLimits (D.divFunctorRight k adj' n) :=
  inferInstanceAs (PreservesFiniteLimits (imageFunctor _ _ _))

/-- `G^{(n)}` is exact when `G` is. -/
instance [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (n : ℕ) :
    PreservesFiniteColimits (D.divFunctorRight k adj' n) :=
  inferInstanceAs (PreservesFiniteColimits (imageFunctor _ _ _))

/-- **`E^{(n)} ⊣ G^{(n)}`**. -/
noncomputable def divAdjunctionRight (n : ℕ) : D.divFunctor k n ⊣ D.divFunctorRight k adj' n :=
  imageAdjunction (adjPowRight adj' n) _ (D.idem_mul_idem k n) (D.idemRight_mul_idemRight k adj' n)
    rfl

/-- **Chuang–Rouquier, Lemma 5.13**, for the right adjoint `G`: `(G^{(n)})^{⊕ n!} ≅ Gⁿ`. -/
theorem exists_divFunctorRightIso (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = n.factorial ∧
      Nonempty ((⨁ fun _ : J => D.divFunctorRight k adj' n) ≅ leftPow G n) := by
  obtain ⟨J, _, _, a, b, hc, hS⟩ := exists_isSplitting_one_idemNH k n
  have h := hS.map (D.γ (k := k) n)
  rw [map_one] at h
  have h' : Graded.IsSplitting (1 : End (leftPow G n)) (fun _ => D.idemRight k adj' n)
      (fun j => mateEnd (adjPowRight adj' n) (D.γ (k := k) n (b j)))
      (fun j => mateEnd (adjPowRight adj' n) (D.γ (k := k) n (a j))) :=
    { mul_eq := fun i j => by
        rw [← mateEnd_mul, h.mul_eq j i]
        by_cases hij : i = j
        · subst hij; simp [idemRight]
        · simp [hij, Ne.symm hij, mateEnd_zero]
      sum_eq := by
        rw [← mateEnd_one (adjPowRight adj' n), ← h.sum_eq]
        change _ = mateEndAdd (adjPowRight adj' n) _
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => (mateEnd_mul _ _ _).symm }
  exact ⟨J, inferInstance, inferInstance, hc,
    ⟨isoBiproductOfIsSplitting _ _ (imageι_imageπ _ _ _) (imageπ_imageι _ _ _) h'⟩⟩

end NilHeckeData

end Categorification.Sl2
