/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.RouqTransDataMate
import Categorification.TwoRep.SumInvPointwise
import Categorification.Algebra.RouquierDataTransfer
import Categorification.TwoRep.LinFunBiproduct

/-!
# Generator data compatible with Rouquier's data is compatible with the left adjunctions

J. Brundan, *On the definition of Kac–Moody 2-category*, arXiv:1501.00350v1, (1.8), (1.9),
(1.14)–(1.18) and Theorem 4.3. The left adjunctions `F_i ⊣ E_i` of a Rouquier family
(`RouqFamily.adjL`) are built from the inverses of Rouquier's maps (1.8), (1.9): their units and
counits are Brundan's leftward cups and caps (`RouqLoc.cupL`, `RouqLoc.capL`). In `LinearCat k`
these are computed objectwise (`RouqLoc.cupL_hom_app`, `RouqLoc.capL_hom_app`), from inverse
data of Rouquier's map at each object (`RouqLoc.brundanInvApp`). Functors commuting with the
dots, the crossings and the units and counits of `E_i ⊣ F_i` commute with Brundan's leftward
cups and caps (`TwoRep.cupL_transfer`, `TwoRep.capL_transfer`), so generator data of a strong
transformation between two Rouquier families that is compatible with the dots, the same-colour
crossings and the units and counits of `E_i ⊣ F_i` is compatible with the units and counits of
the left adjunctions (`RouqFamily.RouqTransData.unitL_of_compat`,
`RouqFamily.RouqTransData.counitL_of_compat`).

In the proof of B. Webster, *Knot invariants and higher representation theory*,
arXiv:1309.3796v3, Proposition 7.22, this gives the fields `unitL` and `counitL` of
`RouqTransData.Compat` for the functors of Proposition 7.21 without identifying the left
adjunctions with the derived adjunctions `𝔈_i ⊣ 𝔉_i` of Theorem 4.31.

## Main results

* `LinearCat.toAdjunction`, `RouqLoc.brundanInvApp`, `RouqLoc.cupL_hom_app`,
  `RouqLoc.capL_hom_app`.
* `RouqLoc.cupL_transfer_linearCat`, `RouqLoc.capL_transfer_linearCat`.
* `RouqFamily.RouqTransData.unitL_of_compat`, `RouqFamily.RouqTransData.counitL_of_compat`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Categorification.TwoRep

open CategoryTheory CategoryTheory.Bicategory Diagrams.BicatInterp

universe w v u u₁

namespace LinearCat

variable {k : Type w} [CommRing k]

/-- Evaluation of 2-morphisms of `LinearCat k` at an object. -/
abbrev evalAtObj {C D : LinearCat.{w, v, u} k} (M : (C : Type u)) : (C ⟶ D) ⥤ (D : Type u) :=
  homForget C D ⋙ (evaluation C D).obj M

/-- The functor isomorphism underlying an isomorphism of 1-morphisms of `LinearCat k`. -/
abbrev isoObj {C D : LinearCat.{w, v, u} k} {F G : C ⟶ D} (e : F ≅ G) : F.obj ≅ G.obj :=
  (homForget C D).mapIso e

end LinearCat

open LinearCat

variable {k : Type w} [CommRing k]

namespace RouqLoc

variable {a b c : LinearCat.{w, v, u} k} {E₁ : a ⟶ b} {R₁ : b ⟶ a} {E₂ : b ⟶ c}
  {R₂ : c ⟶ b} {adj₁ : Bicategory.Adjunction E₁ R₁} {adj₂ : Bicategory.Adjunction E₂ R₂}
  {x₁ : E₁ ⟶ E₁} {x₂ : E₂ ⟶ E₂} {τ : E₁ ≫ E₂ ⟶ E₁ ≫ E₂} {h : ℤ}

theorem evalAt_sigma (M : (b : Type u)) :
    (evalAtObj M).map (RightwardCrossing.sigma adj₂.unit τ adj₁.counit) =
      (NatTrans.functorSigma (toAdjunction adj₂).unit τ.hom (toAdjunction adj₁).counit).app M := by
  change (RightwardCrossing.sigma adj₂.unit τ adj₁.counit).hom.app M = _
  rw [sigma_hom, NatTrans.functorSigma_app]
  rfl

theorem evalAt_capD (M : (b : Type u)) :
    (fun m => (evalAtObj M).map (R₁ ◁ powComp x₁ m ≫ adj₁.counit)) =
      fun m => (powComp x₁.hom m).app (R₁.obj.obj M) ≫ (toAdjunction adj₁).counit.app M := by
  funext m
  change (R₁ ◁ powComp x₁ m).hom.app M ≫ adj₁.counit.hom.app M = _
  rw [whiskerLeft_hom, Functor.whiskerLeft_app, powComp_hom]
  rfl

theorem evalAt_cupD (M : (b : Type u)) :
    (fun m => (evalAtObj M).map (adj₂.unit ≫ powComp x₂ m ▷ R₂)) =
      fun m => (toAdjunction adj₂).unit.app M ≫ R₂.obj.map ((powComp x₂.hom m).app M) := by
  funext m
  change adj₂.unit.hom.app M ≫ (powComp x₂ m ▷ R₂).hom.app M = _
  rw [whiskerRight_hom, Functor.whiskerRight_app, powComp_hom]
  rfl

/-- **Rouquier's inverse data at one object** of `LinearCat k` (Brundan, arXiv:1501.00350v1,
(1.8), (1.9)): the inverses of `RouqLoc` evaluated at `M`, in the form of
`TwoRep.BrundanInv` for the rightward crossing, dotted caps and dotted cups of the underlying
functors. -/
def brundanInvApp (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (M : (b : Type u)) :
    BrundanInv
      ((NatTrans.functorSigma (toAdjunction adj₂).unit τ.hom (toAdjunction adj₁).counit).app M)
      (fun m => (powComp x₁.hom m).app (R₁.obj.obj M) ≫ (toAdjunction adj₁).counit.app M)
      (fun m => (toAdjunction adj₂).unit.app M ≫ R₂.obj.map ((powComp x₂.hom m).app M)) h where
  invPos hh := ((L.invPos hh).map (evalAtObj M)).congr (evalAt_sigma M) (evalAt_capD M) rfl
  invNeg hh := ((L.invNeg hh).map (evalAtObj M)).congr (evalAt_sigma M) (evalAt_cupD M) rfl

theorem sigL_hom_app (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (M : (b : Type u)) :
    L.sigL.hom.app M = (L.brundanInvApp M).sigL := by
  unfold RouqLoc.sigL BrundanInv.sigL
  split_ifs <;> rfl

/-- **Brundan's leftward cup at an object** (Brundan, arXiv:1501.00350v1, (1.14), (1.18)): the
component of `RouqLoc.cupL` at `M` is the leftward cup of the inverse data at `M`. -/
theorem cupL_hom_app (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (M : (b : Type u)) :
    L.cupL.hom.app M = (L.brundanInvApp M).cupL := by
  unfold RouqLoc.cupL BrundanInv.cupL
  split_ifs with hh
  · unfold RouqLoc.cupN
    rw [dite_eq_left_of_eq_true (eq_true hh.le)]
    rfl
  · change (L.cupD (-h).toNat).hom.app M ≫ L.sigL.hom.app M = _
    rw [sigL_hom_app]
    exact congrArg (· ≫ _) (congrFun (evalAt_cupD (x₂ := x₂) (adj₂ := adj₂) M) _)

/-- **Brundan's leftward cap at an object** (Brundan, arXiv:1501.00350v1, (1.15), (1.17)): the
component of `RouqLoc.capL` at `M` is the leftward cap of the inverse data at `M`. -/
theorem capL_hom_app (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (M : (b : Type u)) :
    L.capL.hom.app M = (L.brundanInvApp M).capL := by
  unfold RouqLoc.capL BrundanInv.capL
  split_ifs with hh
  · unfold RouqLoc.capN
    rw [dite_eq_left_of_eq_true (eq_true hh.le)]
    rfl
  · change -(L.sigL.hom.app M ≫ (L.capD h.toNat).hom.app M) = _
    rw [sigL_hom_app]
    exact congrArg (fun t => -(_ ≫ t)) (congrFun (evalAt_capD (x₁ := x₁) (adj₁ := adj₁) M) _)

section Transfer

variable {a' b' c' : LinearCat.{w, v, u} k} {E₁' : a' ⟶ b'} {R₁' : b' ⟶ a'} {E₂' : b' ⟶ c'}
  {R₂' : c' ⟶ b'} {adj₁' : Bicategory.Adjunction E₁' R₁'}
  {adj₂' : Bicategory.Adjunction E₂' R₂'} {x₁' : E₁' ⟶ E₁'} {x₂' : E₂' ⟶ E₂'}
  {τ' : E₁' ≫ E₂' ⟶ E₁' ≫ E₂'} {h' : ℤ}
  {Ka : a ⟶ a'} {Kb : b ⟶ b'} {Kc : c ⟶ c'}
  {eE₁ : E₁ ≫ Kb ≅ Ka ≫ E₁'} {eR₁ : R₁ ≫ Ka ≅ Kb ≫ R₁'}
  {eE₂ : E₂ ≫ Kc ≅ Kb ≫ E₂'} {eR₂ : R₂ ≫ Kb ≅ Kc ≫ R₂'}
  (hu : adj₂.unit ▷ Kb ≫ (pasteIso eE₂ eR₂).hom = (unitIso Kb).hom ≫ Kb ◁ adj₂'.unit)
  (hc : adj₁.counit ▷ Kb ≫ (unitIso Kb).hom = (pasteIso eR₁ eE₁).hom ≫ Kb ◁ adj₁'.counit)
  (hτ : τ ▷ Kc ≫ (pasteIso eE₁ eE₂).hom = (pasteIso eE₁ eE₂).hom ≫ Ka ◁ τ')
  (hx₁ : x₁ ▷ Kb ≫ eE₁.hom = eE₁.hom ≫ Ka ◁ x₁')
  (hx₂ : x₂ ▷ Kc ≫ eE₂.hom = eE₂.hom ≫ Kb ◁ x₂')

include hu in
theorem transfer_hu (Y : (b : Type u)) :
    Kb.obj.map ((toAdjunction adj₂).unit.app Y) ≫ (isoObj eR₂).hom.app (E₂.obj.obj Y) =
      (toAdjunction adj₂').unit.app (Kb.obj.obj Y) ≫ R₂'.obj.map ((isoObj eE₂).inv.app Y) := by
  have hY := congrArg (fun η : 𝟙 b ≫ Kb ⟶ Kb ≫ (E₂' ≫ R₂') => η.hom.app Y) hu
  change Kb.obj.map (adj₂.unit.hom.app Y) ≫
      (𝟙 _ ≫ eR₂.hom.hom.app (E₂.obj.obj Y) ≫ 𝟙 _ ≫ R₂'.obj.map (eE₂.hom.hom.app Y) ≫ 𝟙 _) =
    (𝟙 _ ≫ 𝟙 _) ≫ adj₂'.unit.hom.app (Kb.obj.obj Y) at hY
  simp only [Category.id_comp, Category.comp_id] at hY
  have hinv : eE₂.hom.hom.app Y ≫ eE₂.inv.hom.app Y = 𝟙 _ :=
    congrArg (fun η : E₂ ≫ Kc ⟶ E₂ ≫ Kc => η.hom.app Y) eE₂.hom_inv_id
  change Kb.obj.map (adj₂.unit.hom.app Y) ≫ eR₂.hom.hom.app (E₂.obj.obj Y) =
    adj₂'.unit.hom.app (Kb.obj.obj Y) ≫ R₂'.obj.map (eE₂.inv.hom.app Y)
  have h2 := hY =≫ R₂'.obj.map (eE₂.inv.hom.app Y)
  rw [Category.assoc, Category.assoc, ← R₂'.obj.map_comp, hinv] at h2
  erw [R₂'.obj.map_id, Category.comp_id] at h2
  exact h2

include hc in
theorem transfer_hc (N : (b : Type u)) :
    E₁'.obj.map ((isoObj eR₁).hom.app N) ≫ (toAdjunction adj₁').counit.app (Kb.obj.obj N) =
      (isoObj eE₁).inv.app (R₁.obj.obj N) ≫ Kb.obj.map ((toAdjunction adj₁).counit.app N) := by
  have hN := congrArg (fun η : (R₁ ≫ E₁) ≫ Kb ⟶ Kb ≫ 𝟙 b' => η.hom.app N) hc
  change Kb.obj.map (adj₁.counit.hom.app N) ≫ (𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ eE₁.hom.hom.app (R₁.obj.obj N) ≫ 𝟙 _ ≫ E₁'.obj.map (eR₁.hom.hom.app N) ≫ 𝟙 _) ≫
      adj₁'.counit.hom.app (Kb.obj.obj N) at hN
  simp only [Category.id_comp, Category.comp_id] at hN
  have hinv : eE₁.inv.hom.app (R₁.obj.obj N) ≫ eE₁.hom.hom.app (R₁.obj.obj N) = 𝟙 _ :=
    congrArg (fun η : Ka ≫ E₁' ⟶ Ka ≫ E₁' => η.hom.app (R₁.obj.obj N)) eE₁.inv_hom_id
  change E₁'.obj.map (eR₁.hom.hom.app N) ≫ adj₁'.counit.hom.app (Kb.obj.obj N) =
    eE₁.inv.hom.app (R₁.obj.obj N) ≫ Kb.obj.map (adj₁.counit.hom.app N)
  rw [hN, Category.assoc, reassoc_of% hinv]

include hτ in
theorem transfer_hτ (X : (a : Type u)) :
    Kc.obj.map (τ.hom.app X) ≫ (isoObj eE₂).hom.app (E₁.obj.obj X) ≫
        E₂'.obj.map ((isoObj eE₁).hom.app X) =
      (isoObj eE₂).hom.app (E₁.obj.obj X) ≫ E₂'.obj.map ((isoObj eE₁).hom.app X) ≫
        τ'.hom.app (Ka.obj.obj X) := by
  have hX := congrArg (fun η : (E₁ ≫ E₂) ≫ Kc ⟶ Ka ≫ (E₁' ≫ E₂') => η.hom.app X) hτ
  change Kc.obj.map (τ.hom.app X) ≫
      (𝟙 _ ≫ eE₂.hom.hom.app (E₁.obj.obj X) ≫ 𝟙 _ ≫ E₂'.obj.map (eE₁.hom.hom.app X) ≫ 𝟙 _) =
    (𝟙 _ ≫ eE₂.hom.hom.app (E₁.obj.obj X) ≫ 𝟙 _ ≫ E₂'.obj.map (eE₁.hom.hom.app X) ≫ 𝟙 _) ≫
      τ'.hom.app (Ka.obj.obj X) at hX
  simp only [Category.id_comp, Category.comp_id, Category.assoc] at hX
  exact hX

include hx₁ in
theorem transfer_hx₁ (X : (a : Type u)) :
    Kb.obj.map (x₁.hom.app X) ≫ (isoObj eE₁).hom.app X =
      (isoObj eE₁).hom.app X ≫ x₁'.hom.app (Ka.obj.obj X) :=
  congrArg (fun η : E₁ ≫ Kb ⟶ Ka ≫ E₁' => η.hom.app X) hx₁

include hx₂ in
theorem transfer_hx₂ (X : (b : Type u)) :
    Kc.obj.map (x₂.hom.app X) ≫ (isoObj eE₂).hom.app X =
      (isoObj eE₂).hom.app X ≫ x₂'.hom.app (Kb.obj.obj X) :=
  congrArg (fun η : E₂ ≫ Kc ⟶ Kb ≫ E₂' => η.hom.app X) hx₂

variable (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (L' : RouqLoc adj₁' adj₂' x₁' x₂' τ' h')

include hu hc hτ hx₁ hx₂ in
/-- **Generator data compatible with Rouquier's data carries the leftward cup to the leftward
cup** (Brundan, arXiv:1501.00350v1, (1.14), (1.18)), in `LinearCat k`: if `Ka`, `Kb`, `Kc`
commute with `E`, `R` by isomorphisms carrying the unit of `E₂ ⊣ R₂`, the counit of
`E₁ ⊣ R₁`, the crossing and the dots to the primed ones, they carry `L.cupL` to `L'.cupL`. -/
theorem cupL_transfer_linearCat :
    L.cupL ▷ Kb ≫ (pasteIso eR₁ eE₁).hom = (unitIso Kb).hom ≫ Kb ◁ L'.cupL := by
  apply ObjectProperty.hom_ext
  ext M
  have e := TwoRep.cupL_transfer (a₀ := toAdjunction adj₁) (a₁ := toAdjunction adj₂)
    (a₀' := toAdjunction adj₁') (a₁' := toAdjunction adj₂') (pF₀ := isoObj eE₁)
    (pE₀ := isoObj eR₁) (pF₁ := isoObj eE₂) (pE₁ := isoObj eR₂) (τ := τ.hom) (τ' := τ'.hom)
    (x₀ := x₁.hom) (x₀' := x₁'.hom) (x₁ := x₂.hom) (x₁' := x₂'.hom)
    (transfer_hu hu) (transfer_hc hc) (transfer_hτ hτ) (transfer_hx₁ hx₁) (transfer_hx₂ hx₂) M
    (L.brundanInvApp M) (L'.brundanInvApp (Kb.obj.obj M))
  rw [← cupL_hom_app, ← cupL_hom_app] at e
  change Kb.obj.map (L.cupL.hom.app M) ≫
      (𝟙 _ ≫ eE₁.hom.hom.app (R₁.obj.obj M) ≫ 𝟙 _ ≫ E₁'.obj.map (eR₁.hom.hom.app M) ≫ 𝟙 _) =
    (𝟙 _ ≫ 𝟙 _) ≫ L'.cupL.hom.app (Kb.obj.obj M)
  simp only [Category.id_comp, Category.comp_id]
  exact e

include hu hc hτ hx₁ hx₂ in
/-- **Generator data compatible with Rouquier's data carries the leftward cap to the leftward
cap** (Brundan, arXiv:1501.00350v1, (1.15), (1.17)), in `LinearCat k`. -/
theorem capL_transfer_linearCat :
    L.capL ▷ Kb ≫ (unitIso Kb).hom = (pasteIso eE₂ eR₂).hom ≫ Kb ◁ L'.capL := by
  apply ObjectProperty.hom_ext
  ext M
  have e := TwoRep.capL_transfer (a₀ := toAdjunction adj₁) (a₁ := toAdjunction adj₂)
    (a₀' := toAdjunction adj₁') (a₁' := toAdjunction adj₂') (pF₀ := isoObj eE₁)
    (pE₀ := isoObj eR₁) (pF₁ := isoObj eE₂) (pE₁ := isoObj eR₂) (τ := τ.hom) (τ' := τ'.hom)
    (x₀ := x₁.hom) (x₀' := x₁'.hom) (x₁ := x₂.hom) (x₁' := x₂'.hom)
    (transfer_hu hu) (transfer_hc hc) (transfer_hτ hτ) (transfer_hx₁ hx₁) (transfer_hx₂ hx₂) M
    (L.brundanInvApp M) (L'.brundanInvApp (Kb.obj.obj M))
  rw [← capL_hom_app, ← capL_hom_app] at e
  change Kb.obj.map (L.capL.hom.app M) ≫ (𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ eR₂.hom.hom.app (E₂.obj.obj M) ≫ 𝟙 _ ≫ R₂'.obj.map (eE₂.hom.hom.app M) ≫ 𝟙 _) ≫
      L'.capL.hom.app (Kb.obj.obj M)
  simp only [Category.id_comp, Category.comp_id]
  simpa [transferEF] using e

end Transfer

end RouqLoc

namespace RouqFamily

variable {I : Type*} {C : QuantumGroup.CartanDatum I} {X Y : Type u₁} [AddCommGroup X]
  [AddCommGroup Y] {RD : QuantumGroup.UDot.WeightDatum C X Y}
  {S S' : RouqFamily (B := LinearCat.{w, v, u} k) RD} (D : RouqTransData S S')

variable {D}
  (hdot : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    S.dot i h ▷ D.app y ≫ (D.isoE i h).hom = (D.isoE i h).hom ≫ D.app x ◁ S'.dot i h)
  (hcross : ∀ (i : I) {a b c : X} (h₁ : a + RD.iX i = b) (h₂ : b + RD.iX i = c),
    S.cross i i h₁ h₂ h₁ h₂ ▷ D.app c ≫ (pasteIso (D.isoE i h₁) (D.isoE i h₂)).hom =
      (pasteIso (D.isoE i h₁) (D.isoE i h₂)).hom ≫ D.app a ◁ S'.cross i i h₁ h₂ h₁ h₂)
  (hunit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    (S.adj i h).unit ▷ D.app x ≫ (pasteIso (D.isoE i h) (D.isoF i h)).hom =
      (unitIso (D.app x)).hom ≫ D.app x ◁ (S'.adj i h).unit)
  (hcounit : ∀ (i : I) {x y : X} (h : x + RD.iX i = y),
    (S.adj i h).counit ▷ D.app y ≫ (unitIso (D.app y)).hom =
      (pasteIso (D.isoF i h) (D.isoE i h)).hom ≫ D.app y ◁ (S'.adj i h).counit)

include hdot hcross hunit hcounit

/-- **Compatibility with the units of the left adjunctions** (Brundan, arXiv:1501.00350v1,
(1.14), (1.18), Theorem 4.3): generator data compatible with the dots, the same-colour
crossings and the units and counits of `E_i ⊣ F_i` is compatible with the units of the left
adjunctions `F_i ⊣ E_i` (`RouqFamily.adjL`), whose units are Brundan's leftward cups. This is
the field `unitL` of `RouqTransData.Compat`. -/
theorem RouqTransData.unitL_of_compat (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S.adjL i h).unit ▷ D.app y ≫ (pasteIso (D.isoF i h) (D.isoE i h)).hom =
      (unitIso (D.app y)).hom ≫ D.app y ◁ (S'.adjL i h).unit :=
  RouqLoc.cupL_transfer_linearCat (hunit i rfl) (hcounit i h) (hcross i h rfl) (hdot i h)
    (hdot i rfl) (S.loc i h rfl) (S'.loc i h rfl)

/-- **Compatibility with the counits of the left adjunctions** (Brundan, arXiv:1501.00350v1,
(1.15), (1.17), Theorem 4.3): generator data compatible with the dots, the same-colour
crossings and the units and counits of `E_i ⊣ F_i` is compatible with the counits of the left
adjunctions `F_i ⊣ E_i` (`RouqFamily.adjL`), whose counits are Brundan's leftward caps. This is
the field `counitL` of `RouqTransData.Compat`. -/
theorem RouqTransData.counitL_of_compat (i : I) {x y : X} (h : x + RD.iX i = y) :
    (S.adjL i h).counit ▷ D.app x ≫ (unitIso (D.app x)).hom =
      (pasteIso (D.isoE i h) (D.isoF i h)).hom ≫ D.app x ◁ (S'.adjL i h).counit :=
  RouqLoc.capL_transfer_linearCat (hunit i h) (hcounit i (sub_add_cancel x (RD.iX i)))
    (hcross i (sub_add_cancel x (RD.iX i)) h) (hdot i (sub_add_cancel x (RD.iX i))) (hdot i h)
    (S.loc i (sub_add_cancel x (RD.iX i)) h) (S'.loc i (sub_add_cancel x (RD.iX i)) h)

end RouqFamily

end Categorification.TwoRep
