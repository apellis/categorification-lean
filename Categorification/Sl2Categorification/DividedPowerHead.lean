/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ellis
-/
import Categorification.Sl2Categorification.SimpleHead
import Categorification.KLR.BarDivided

/-!
# The head of `E^{(i)} U` for a simple object `U`

Chuang–Rouquier, arXiv:math/0407205v2, **Proposition 5.20 (b)**, head part: for `U` simple and
`i ≤ h₊([U])`, the head of `E^{(i)} U` is simple, and likewise for `F`. The case `i = 1` is
`WeakSl2.exists_iso_of_epi_E`. Chuang–Rouquier say that the proof for the head is similar to
the one for the socle; as for `i = 1`, we obtain it from the socle statement
(`WeakSl2.subobject_mk_eq_of_simple`) in the opposite category, with the opposite
categorification (`WeakSl2.op`) and the opposite nil-Hecke action (`NilHeckeData.op`).

For `i > 1` the divided powers in `C` and in `Cᵒᵖ` have to be compared. The action of `NH_i`
on `(Eᵒᵖ)ⁱ` is the action on `Eⁱ` composed with the anti-automorphism of `NH_i` fixing the
generators, so the idempotent `e_i = x^δ ∂_{w_0}` of `Cᵒᵖ` corresponds to the idempotent
`∂_{w_0} x^δ` of `C` (`unop_opEndAlgHom_γ_idemNH`, using that `∂_{w_0}` does not depend on
the reduced word). The images of the conjugate idempotents `x^δ ∂_{w_0}` and `∂_{w_0} x^δ`
are isomorphic (`imageIsoOfIdem`), which gives `E^{(i)} U ≅ (Eᵒᵖ)^{(i)} U`
(`NilHeckeData.opDivObjIso`).

## Main definitions

* `epowOpIso E n`: `(Eᵒᵖ)ⁿ ≅ (Eⁿ)ᵒᵖ`.
* `opEndAlgHom k E n`: the induced algebra map `End((Eᵒᵖ)ⁿ) → End(Eⁿ)ᵐᵒᵖ`.
* `NilHeckeData.opDivObjIso`: `op (E^{(n)} M) ≅ (Eᵒᵖ)^{(n)} (op M)`.

## Main results

* `WeakSl2.exists_iso_of_epi_divObj`, `WeakSl2.exists_iso_of_epi_divObj_F`:
  **Chuang–Rouquier, Proposition 5.20 (b)**, head part, for `E` and for `F`.
-/

namespace Categorification.Sl2

open CategoryTheory Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C]

/-- `(Eᵒᵖ)ⁿ ≅ (Eⁿ)ᵒᵖ`, with identity components. -/
def epowOpIso (E : C ⥤ C) : ∀ n, Epow E.op n ≅ (Epow E n).op
  | 0 => Iso.refl _
  | n + 1 => NatIso.ofComponents (fun M => E.op.mapIso ((epowOpIso E n).app M))
      (fun {M M'} f => by
        change E.op.map ((Epow E.op n).map f) ≫ E.op.map ((epowOpIso E n).hom.app M') =
          E.op.map ((epowOpIso E n).hom.app M) ≫ E.op.map ((Epow E n).op.map f)
        rw [← E.op.map_comp, ← E.op.map_comp, (epowOpIso E n).hom.naturality])

/-- The components of `epowOpIso` in degree `n + 1`. -/
theorem epowOpIso_succ_hom_app (E : C ⥤ C) (n : ℕ) (M : Cᵒᵖ) :
    (epowOpIso E (n + 1)).hom.app M = E.op.map ((epowOpIso E n).hom.app M) :=
  rfl

/-- The components of `epowOpIso⁻¹` in degree `n + 1`. -/
theorem epowOpIso_succ_inv_app (E : C ⥤ C) (n : ℕ) (M : Cᵒᵖ) :
    (epowOpIso E (n + 1)).inv.app M = E.op.map ((epowOpIso E n).inv.app M) :=
  rfl

/-- Transport of endomorphisms of `(Eᵒᵖ)ⁿ` to the opposite of the endomorphism ring of
`Eⁿ`. -/
def opEndHom (E : C ⥤ C) (n : ℕ) : End (Epow E.op n) →* (End (Epow E n))ᵐᵒᵖ where
  toFun a := MulOpposite.op (NatTrans.removeOp ((epowOpIso E n).inv ≫ a ≫ (epowOpIso E n).hom))
  map_one' := by
    apply MulOpposite.unop_injective
    refine NatTrans.ext (funext fun M => ?_)
    simp [End.one_def]
  map_mul' a b := by
    apply MulOpposite.unop_injective
    refine NatTrans.ext (funext fun M => ?_)
    simp [End.mul_def]

/-- The components of `opEndHom`. -/
theorem opEndHom_apply_app (E : C ⥤ C) (n : ℕ) (a : End (Epow E.op n)) (M : C) :
    ((opEndHom E n a).unop).app M =
      ((epowOpIso E n).inv.app (op M) ≫ a.app (op M) ≫ (epowOpIso E n).hom.app (op M)).unop :=
  rfl

/-- `opEndHom` commutes with right whiskering by `E`. -/
theorem opEndHom_sR (E : C ⥤ C) (n : ℕ) (a : End (Epow E.op n)) :
    opEndHom E (n + 1) (sR n a) = MulOpposite.op (sR n (opEndHom E n a).unop) := by
  apply MulOpposite.unop_injective
  refine NatTrans.ext (funext fun M => ?_)
  change (E.op.map ((epowOpIso E n).inv.app (op M)) ≫ E.op.map (a.app (op M)) ≫
    E.op.map ((epowOpIso E n).hom.app (op M))).unop =
      E.map (((epowOpIso E n).inv.app (op M) ≫ a.app (op M) ≫
        (epowOpIso E n).hom.app (op M)).unop)
  rw [← E.op.map_comp, ← E.op.map_comp]
  rfl

/-- `opEndHom` sends the left whiskering of `bᵒᵖ` to that of `b`. -/
theorem opEndHom_sL (E : C ⥤ C) (n : ℕ) (b : End E) :
    opEndHom E (n + 1) (sL n (NatTrans.op b)) = MulOpposite.op (sL n b) := by
  apply MulOpposite.unop_injective
  refine NatTrans.ext (funext fun M => ?_)
  have key : E.op.map ((epowOpIso E n).inv.app (op M)) ≫
      (NatTrans.op b).app ((Epow E.op n).obj (op M)) ≫
        E.op.map ((epowOpIso E n).hom.app (op M)) =
      (NatTrans.op b).app ((Epow E n).op.obj (op M)) := by
    rw [← Category.assoc, (NatTrans.op b).naturality, Category.assoc, ← E.op.map_comp,
      Iso.inv_hom_id_app, E.op.map_id, Category.comp_id]
  exact congrArg Quiver.Hom.unop key

/-- `opEndHom` sends the left whiskering of `bᵒᵖ ∈ End(E²)ᵒᵖ` to that of `b`. -/
theorem opEndHom_sL₂ (E : C ⥤ C) (n : ℕ) (b : End (E ⋙ E)) :
    opEndHom E (n + 2) (sL₂ n (NatTrans.op b : End (E.op ⋙ E.op))) =
      MulOpposite.op (sL₂ n b) := by
  apply MulOpposite.unop_injective
  refine NatTrans.ext (funext fun M => ?_)
  have key : (E.op ⋙ E.op).map ((epowOpIso E n).inv.app (op M)) ≫
      (NatTrans.op b : E.op ⋙ E.op ⟶ E.op ⋙ E.op).app ((Epow E.op n).obj (op M)) ≫
        (E.op ⋙ E.op).map ((epowOpIso E n).hom.app (op M)) =
      (NatTrans.op b : E.op ⋙ E.op ⟶ E.op ⋙ E.op).app ((Epow E n).op.obj (op M)) := by
    have hn : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), (E.op ⋙ E.op).map f ≫
        (NatTrans.op b : E.op ⋙ E.op ⟶ E.op ⋙ E.op).app Y =
          (NatTrans.op b : E.op ⋙ E.op ⟶ E.op ⋙ E.op).app X ≫ (E.op ⋙ E.op).map f :=
      fun f => (NatTrans.op b).naturality f
    rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact congrArg Quiver.Hom.unop key

section Preadditive

variable [Preadditive C] (k : Type*) [Field k] [Linear k C]

/-- `opEndHom` as a `k`-algebra map. -/
def opEndAlgHom (E : C ⥤ C) (n : ℕ) :
    End (Epow E.op n) →ₐ[k] (End (Epow E n))ᵐᵒᵖ where
  __ := opEndHom E n
  map_zero' := by
    apply MulOpposite.unop_injective
    refine NatTrans.ext (funext fun M => ?_)
    simp [opEndHom]
  map_add' a b := by
    apply MulOpposite.unop_injective
    refine NatTrans.ext (funext fun M => ?_)
    simp only [opEndHom, MulOpposite.unop_op, MulOpposite.unop_add]
    rw [NatTrans.app_add]
    simp only [NatTrans.removeOp_app, NatTrans.comp_app, unop_comp]
    erw [NatTrans.app_add]
    rw [unop_add, Preadditive.comp_add, Preadditive.add_comp]
  commutes' c := by
    apply MulOpposite.unop_injective
    refine NatTrans.ext (funext fun M => ?_)
    simp only [opEndHom, MulOpposite.unop_op,
      Algebra.algebraMap_eq_smul_one]
    simp only [NatTrans.removeOp_app, NatTrans.comp_app, unop_comp]
    erw [NatTrans.app_smul, NatTrans.app_smul]
    simp

/-- The underlying map of `opEndAlgHom`. -/
theorem opEndAlgHom_apply (E : C ⥤ C) (n : ℕ) (a : End (Epow E.op n)) :
    opEndAlgHom k E n a = opEndHom E n a := rfl

variable {E : C ⥤ C} (D : NilHeckeData E)

/-- The dots of the opposite nil-Hecke action correspond to those of `E`. -/
theorem opEndAlgHom_xE : ∀ (n a : ℕ),
    opEndAlgHom k E n (D.op.xE n a) = MulOpposite.op (D.xE n a)
  | 0, a => by rw [NilHeckeData.xE_zero, NilHeckeData.xE_zero, map_zero, MulOpposite.op_zero]
  | n + 1, a => by
    rcases lt_trichotomy a n with h | rfl | h
    · rw [NilHeckeData.xE_succ_of_lt _ h, NilHeckeData.xE_succ_of_lt _ h, opEndAlgHom_apply,
        opEndHom_sR, ← opEndAlgHom_apply k, opEndAlgHom_xE n a, MulOpposite.unop_op]
    · rw [NilHeckeData.xE_succ_self, NilHeckeData.xE_succ_self, opEndAlgHom_apply]
      exact opEndHom_sL E a D.X
    · rw [NilHeckeData.xE_of_le _ (by omega), NilHeckeData.xE_of_le _ (by omega), map_zero,
        MulOpposite.op_zero]

/-- The crossings of the opposite nil-Hecke action correspond to those of `E`. -/
theorem opEndAlgHom_τE : ∀ (n j : ℕ),
    opEndAlgHom k E n (D.op.τE n j) = MulOpposite.op (D.τE n j)
  | 0, j => by
    rw [NilHeckeData.τE_of_le _ (by omega), NilHeckeData.τE_of_le _ (by omega), map_zero,
      MulOpposite.op_zero]
  | 1, j => by
    rw [NilHeckeData.τE_of_le _ (by omega), NilHeckeData.τE_of_le _ (by omega), map_zero,
      MulOpposite.op_zero]
  | n + 2, j => by
    rcases lt_trichotomy j n with h | rfl | h
    · rw [NilHeckeData.τE_succ_succ_of_lt _ h, NilHeckeData.τE_succ_succ_of_lt _ h,
        opEndAlgHom_apply, opEndHom_sR, ← opEndAlgHom_apply k, opEndAlgHom_τE (n + 1) j,
        MulOpposite.unop_op]
    · rw [NilHeckeData.τE_succ_succ_self, NilHeckeData.τE_succ_succ_self, opEndAlgHom_apply]
      exact opEndHom_sL₂ E j D.T
    · rw [NilHeckeData.τE_of_le _ (by omega), NilHeckeData.τE_of_le _ (by omega), map_zero,
        MulOpposite.op_zero]

variable [E.Additive]

/-- `∂_ρ` acts on `Eⁿ` as the product of the crossings along the word `ρ`. -/
theorem NilHeckeData.γ_ddw (n : ℕ) (ρ : List ℕ) :
    D.γ (k := k) n ⟨NilHecke.ddw ρ, NilHecke.ddw_mem ρ⟩ = (ρ.map (D.τE n)).prod := by
  induction ρ with
  | nil =>
    have : (⟨NilHecke.ddw [], NilHecke.ddw_mem []⟩ : NilHecke.nilHecke k n) = 1 := rfl
    rw [this, map_one]; rfl
  | cons j ρ ih =>
    have : (⟨NilHecke.ddw (j :: ρ), NilHecke.ddw_mem _⟩ : NilHecke.nilHecke k n) =
        ⟨NilHecke.dd k n j, NilHecke.dd_mem j⟩ * ⟨NilHecke.ddw ρ, NilHecke.ddw_mem ρ⟩ :=
      Subtype.ext (NilHecke.ddw_cons j ρ)
    rw [this, map_mul, ih, NilHeckeData.γ_dd, List.map_cons, List.prod_cons]

/-- The polynomial part of `NH_n`, as an algebra map. -/
noncomputable def polyNH (n : ℕ) : MvPolynomial (Fin n) k →ₐ[k] NilHecke.nilHecke k n :=
  (NilHecke.mulPoly k n).codRestrict _ NilHecke.mulPoly_mem

/-- Polynomials act compatibly on `(Eᵒᵖ)ⁿ` and on `Eⁿ`. -/
theorem opEndAlgHom_γ_mulPoly (n : ℕ) (p : MvPolynomial (Fin n) k) :
    opEndAlgHom k E n (D.op.γ (k := k) n (polyNH k n p)) =
      MulOpposite.op (D.γ (k := k) n (polyNH k n p)) := by
  let f₁ := ((opEndAlgHom k E n).comp (D.op.γ (k := k) n)).comp (polyNH k n)
  let f₂ := ((D.γ (k := k) n).comp (polyNH k n)).toOpposite (fun x y => by
    simp only [AlgHom.comp_apply]
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm])
  have h : f₁ = f₂ := by
    refine MvPolynomial.algHom_ext fun a => ?_
    have ha : polyNH k n (MvPolynomial.X a) =
        ⟨NilHecke.mulX k n a, NilHecke.mulX_mem a⟩ := rfl
    simp only [f₁, f₂, AlgHom.comp_apply, AlgHom.toOpposite_apply, ha, NilHeckeData.γ_mulX,
      Function.comp_apply]
    exact opEndAlgHom_xE k D n a
  exact DFunLike.congr_fun h p

/-- The idempotent `e_n` of the nilHecke action of `Eᵒᵖ` corresponds to the idempotent
`ψ(e_n) = ∂_{w_0} x^δ` of the action on `E`. -/
theorem unop_opEndAlgHom_γ_idemNH (n : ℕ) :
    (opEndAlgHom k E n (D.op.γ (k := k) n ⟨NilHecke.idemNH k n, NilHecke.idemNH_mem⟩)).unop =
      D.γ (k := k) n ⟨NilHecke.idemNH' k n, NilHecke.idemNH'_mem⟩ := by
  have h₁ : (⟨NilHecke.idemNH k n, NilHecke.idemNH_mem⟩ : NilHecke.nilHecke k n) =
      polyNH k n (NilHecke.xDelta n) * ⟨NilHecke.ddw (NilHecke.w0Word n), NilHecke.ddw_mem _⟩ :=
    rfl
  have h₂ : (⟨NilHecke.idemNH' k n, NilHecke.idemNH'_mem⟩ : NilHecke.nilHecke k n) =
      ⟨NilHecke.ddw (NilHecke.w0Word n), NilHecke.ddw_mem _⟩ * polyNH k n (NilHecke.xDelta n) :=
    rfl
  rw [h₁, h₂, map_mul, map_mul, map_mul, opEndAlgHom_γ_mulPoly, MulOpposite.unop_mul,
    MulOpposite.unop_op, NilHeckeData.γ_ddw, NilHeckeData.γ_ddw, map_list_prod,
    MulOpposite.unop_list_prod, List.map_map, List.map_map]
  congr 1
  have : ((MulOpposite.unop ∘ ⇑(opEndAlgHom k E n)) ∘ D.op.τE n) = D.τE n := by
    funext j
    simp only [Function.comp_apply, opEndAlgHom_τE, MulOpposite.unop_op]
  rw [this, ← List.map_reverse]
  exact (D.isNilHeckeFamily n).prod_reverse_w0Word

/-- Object form of `unop_opEndAlgHom_γ_idemNH`. -/
theorem γ_op_idemNH_app (n : ℕ) (M : C) :
    (D.op.γ (k := k) n ⟨NilHecke.idemNH k n, NilHecke.idemNH_mem⟩).app (op M) =
      (epowOpIso E n).hom.app (op M) ≫
        ((D.γ (k := k) n ⟨NilHecke.idemNH' k n, NilHecke.idemNH'_mem⟩).app M).op ≫
          (epowOpIso E n).inv.app (op M) := by
  have h := congrArg (fun a : End (Epow E n) => a.app M) (unop_opEndAlgHom_γ_idemNH k D n)
  simp only [opEndAlgHom_apply, opEndHom_apply_app] at h
  have h' : (epowOpIso E n).inv.app (op M) ≫
      (D.op.γ (k := k) n ⟨NilHecke.idemNH k n, NilHecke.idemNH_mem⟩).app (op M) ≫
        (epowOpIso E n).hom.app (op M) =
      ((D.γ (k := k) n ⟨NilHecke.idemNH' k n, NilHecke.idemNH'_mem⟩).app M).op := by
    rw [← h]; rfl
  rw [← h']
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]

end Preadditive

section Abelian

variable [Abelian C]

/-- For an idempotent `f`, the inclusion of `image f` followed by the projection onto it is
the identity. -/
theorem image_ι_factorThruImage_of_idem {Y : C} (f : Y ⟶ Y) [HasImage f] (hf : f ≫ f = f) :
    image.ι f ≫ factorThruImage f = 𝟙 _ := by
  refine (cancel_epi (factorThruImage f)).1 ((cancel_mono (image.ι f)).1 ?_)
  simp [hf]

/-- For morphisms `p, q` with `p ≫ q` and `q ≫ p` idempotent, the images of `q ≫ p` and of
`p ≫ q` are isomorphic. -/
noncomputable def imageIsoOfIdem {Y : C} (p q : Y ⟶ Y) (h₁ : (p ≫ q) ≫ (p ≫ q) = p ≫ q)
    (h₂ : (q ≫ p) ≫ (q ≫ p) = q ≫ p) : image (p ≫ q) ≅ image (q ≫ p) := by
  have h₀ := image_ι_factorThruImage_of_idem (p ≫ q) h₁
  have hι : image.ι (p ≫ q) ≫ (p ≫ q) = image.ι (p ≫ q) := by
    calc image.ι (p ≫ q) ≫ (p ≫ q)
        = image.ι (p ≫ q) ≫ (factorThruImage (p ≫ q) ≫ image.ι (p ≫ q)) := by
          rw [image.fac]
      _ = image.ι (p ≫ q) := by rw [← Category.assoc, h₀, Category.id_comp]
  have hs : (image.ι (p ≫ q) ≫ p) ≫ (q ≫ factorThruImage (p ≫ q)) = 𝟙 _ := by
    calc (image.ι (p ≫ q) ≫ p) ≫ (q ≫ factorThruImage (p ≫ q))
        = (image.ι (p ≫ q) ≫ (p ≫ q)) ≫ factorThruImage (p ≫ q) := by
          simp only [Category.assoc]
      _ = 𝟙 _ := by rw [hι, h₀]
  have : IsSplitMono (image.ι (p ≫ q) ≫ p) := IsSplitMono.mk' ⟨_, hs⟩
  have : IsSplitEpi (q ≫ factorThruImage (p ≫ q)) := IsSplitEpi.mk' ⟨_, hs⟩
  refine image.isoStrongEpiMono (q ≫ factorThruImage (p ≫ q)) (image.ι (p ≫ q) ≫ p) ?_
  calc (q ≫ factorThruImage (p ≫ q)) ≫ image.ι (p ≫ q) ≫ p
      = q ≫ (factorThruImage (p ≫ q) ≫ image.ι (p ≫ q)) ≫ p := by
        simp only [Category.assoc]
    _ = q ≫ p := by rw [image.fac]; simpa only [Category.assoc] using h₂

variable (k : Type*) [Field k] [Linear k C] {E : C ⥤ C} [E.Additive] (D : NilHeckeData E)

/-- The divided power `E^{(n)} M` in `C` and the divided power `(Eᵒᵖ)^{(n)}` of `op M` in
`Cᵒᵖ` correspond. -/
noncomputable def NilHeckeData.opDivObjIso (n : ℕ) (M : C) :
    Opposite.op (D.divObj k n M) ≅ D.op.divObj k n (Opposite.op M) := by
  set e := (D.γ (k := k) n ⟨NilHecke.idemNH k n, NilHecke.idemNH_mem⟩).app M
  set e' := (D.γ (k := k) n ⟨NilHecke.idemNH' k n, NilHecke.idemNH'_mem⟩).app M
  set p := (D.γ (k := k) n ⟨NilHecke.ddw (NilHecke.w0Word n), NilHecke.ddw_mem _⟩).app M
  set q := (D.γ (k := k) n (polyNH k n (NilHecke.xDelta n))).app M
  have he : p ≫ q = e := by
    change (_ ≫ _ : Epow E n ⟶ Epow E n).app M = _
    rw [← End.mul_def, ← map_mul]; rfl
  have he' : q ≫ p = e' := by
    change (_ ≫ _ : Epow E n ⟶ Epow E n).app M = _
    rw [← End.mul_def, ← map_mul]; rfl
  have hidem : ∀ x : NilHecke.nilHecke k n, x * x = x →
      (D.γ (k := k) n x).app M ≫ (D.γ (k := k) n x).app M = (D.γ (k := k) n x).app M := by
    intro x hx
    rw [← NatTrans.comp_app, ← End.mul_def, ← map_mul, hx]
  have h₁ : (p ≫ q) ≫ (p ≫ q) = p ≫ q := by
    rw [he]; exact hidem _ (Subtype.ext (NilHecke.isIdempotentElem_idemNH (k := k) (m := n)))
  have h₂ : (q ≫ p) ≫ (q ≫ p) = q ≫ p := by
    rw [he']; exact hidem _ (Subtype.ext (NilHecke.isIdempotentElem_idemNH' (k := k) (m := n)))
  -- `E^{(n)} M = image e ≅ image e'`
  let i₁ : D.divObj k n M ≅ image e' :=
    (eqToIso (show D.divObj k n M = image (p ≫ q) by rw [he]; rfl)).trans
      ((imageIsoOfIdem p q h₁ h₂).trans (eqToIso (by rw [he'])))
  -- `op (image e') ≅ image (e'.op)` conjugated by `epowOpIso`
  let Φ := epowOpIso E n
  have hc : (Φ.hom.app (Opposite.op M) ≫ (image.ι e').op) ≫
      ((factorThruImage e').op ≫ Φ.inv.app (Opposite.op M)) =
      (D.op.γ (k := k) n ⟨NilHecke.idemNH k n, NilHecke.idemNH_mem⟩).app (Opposite.op M) := by
    rw [γ_op_idemNH_app, Category.assoc, ← Category.assoc (image.ι e').op, ← op_comp,
      image.fac]
  have : Epi (Φ.hom.app (Opposite.op M) ≫ (image.ι e').op) := epi_comp _ _
  have := strongEpi_of_epi (Φ.hom.app (Opposite.op M) ≫ (image.ι e').op)
  exact i₁.op.symm.trans (image.isoStrongEpiMono _ _ hc)

end Abelian

namespace WeakSl2

open Module

variable [Abelian C]
variable {ι V : Type*} [AddCommGroup V] [Module ℚ V] (A : WeakSl2 C ι V)
variable [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]
variable [A.E.Additive] [A.F.Additive] (DE : NilHeckeData A.E) (DF : NilHeckeData A.F)
variable (k : Type*) [Field k] [Linear k C] [A.E.Linear k] [A.F.Linear k]

/-- **Chuang–Rouquier, Proposition 5.20 (b)**, head part, for `E`: for `U` simple and
`i ≤ h₊([U])`, any two simple quotients of `E^{(i)} U` are isomorphic compatibly with the
quotient maps, so the head of `E^{(i)} U` is simple.

The hypotheses `hX`, `hXF` are the nilpotence of the dots on `E` and `F` (Chuang–Rouquier,
§5.2.1, eigenvalue `0`), and `hEnd` is the condition `End(S) = k` for simple `S`. -/
theorem exists_iso_of_epi_divObj
    (hX : ∀ M, IsNilpotent (R := End (A.E.obj M)) (DE.X.app M))
    (hXF : ∀ M, IsNilpotent (R := End (A.F.obj M)) (DF.X.app M))
    (hEnd : ∀ S : C, Simple S → finrank k (S ⟶ S) = 1)
    {U : C} (hU : Simple U) {i : ℕ} (hi : i ≤ hPlus A.e (A.cls U)) {S₁ S₂ : C} [Simple S₁]
    [Simple S₂] (q₁ : DE.divObj k i U ⟶ S₁) (q₂ : DE.divObj k i U ⟶ S₂) [Epi q₁]
    [Epi q₂] :
    ∃ e : S₁ ≅ S₂, q₁ ≫ e.hom = q₂ := by
  have : ∀ X : Cᵒᵖ, IsArtinianObject X := fun X ↦ isArtinianObject_op X.unop
  have : ∀ X : Cᵒᵖ, IsNoetherianObject X := fun X ↦ isNoetherianObject_op X.unop
  have hEnd' : ∀ S : Cᵒᵖ, Simple S → finrank k (S ⟶ S) = 1 := fun S hS ↦ by
    rcases S with ⟨S⟩
    exact (TwoRep.finrank_op_hom k S S).trans (hEnd S ((simple_op_iff S).mp hS))
  have : Simple (Opposite.op S₁) := (simple_op_iff _).mpr inferInstance
  have : Simple (Opposite.op S₂) := (simple_op_iff _).mpr inferInstance
  have : A.op.E.Additive := (inferInstance : A.E.op.Additive)
  have : A.op.F.Additive := (inferInstance : A.F.op.Additive)
  have : A.op.E.Linear k := (inferInstance : A.E.op.Linear k)
  have : A.op.F.Linear k := (inferInstance : A.F.op.Linear k)
  let DE' : NilHeckeData A.op.E := DE.op
  let DF' : NilHeckeData A.op.F := DF.op
  let θ : Opposite.op (DE.divObj k i U) ≅ DE'.divObj k i (Opposite.op U) :=
    DE.opDivObjIso k i U
  let φ₁ : Opposite.op S₁ ⟶ DE'.divObj k i (Opposite.op U) := q₁.op ≫ θ.hom
  let φ₂ : Opposite.op S₂ ⟶ DE'.divObj k i (Opposite.op U) := q₂.op ≫ θ.hom
  have : Mono φ₁ := mono_comp _ _
  have : Mono φ₂ := mono_comp _ _
  have h := A.op.subobject_mk_eq_of_simple DE' DF' k
    (fun M ↦ NilHeckeData.isNilpotent_op (hX M.unop))
    (fun M ↦ NilHeckeData.isNilpotent_op (hXF M.unop)) hEnd'
    ((simple_op_iff U).mpr hU) hi φ₁ φ₂
  set g := Subobject.isoOfMkEqMk φ₁ φ₂ h
  have hg : g.hom ≫ q₂.op = q₁.op := by
    have h' : g.hom ≫ φ₂ = φ₁ := Subobject.ofMkLEMk_comp _
    exact (cancel_mono θ.hom).1 (by simpa [φ₁, φ₂] using h')
  refine ⟨g.unop.symm, ?_⟩
  change q₁ ≫ g.inv.unop = q₂
  rw [← Quiver.Hom.unop_op q₁, ← hg]
  change (g.inv ≫ g.hom ≫ q₂.op).unop = q₂
  rw [Iso.inv_hom_id_assoc]; rfl

/-- **Chuang–Rouquier, Proposition 5.20 (b)**, head part, for `F`: for `U` simple and
`i ≤ h₊([U])` for the `F`-string (`A.f`), the head of `F^{(i)} U` is simple. -/
theorem exists_iso_of_epi_divObj_F
    (hX : ∀ M, IsNilpotent (R := End (A.E.obj M)) (DE.X.app M))
    (hXF : ∀ M, IsNilpotent (R := End (A.F.obj M)) (DF.X.app M))
    (hEnd : ∀ S : C, Simple S → finrank k (S ⟶ S) = 1)
    {U : C} (hU : Simple U) {i : ℕ} (hi : i ≤ hPlus A.f (A.cls U)) {S₁ S₂ : C} [Simple S₁]
    [Simple S₂] (q₁ : DF.divObj k i U ⟶ S₁) (q₂ : DF.divObj k i U ⟶ S₂) [Epi q₁]
    [Epi q₂] :
    ∃ e : S₁ ≅ S₂, q₁ ≫ e.hom = q₂ :=
  A.swap.exists_iso_of_epi_divObj DF DE k hXF hX hEnd hU hi q₁ q₂

end WeakSl2

end Categorification.Sl2
