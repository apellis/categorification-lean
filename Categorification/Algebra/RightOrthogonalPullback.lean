/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.CornerCoinduced
import Mathlib.RingTheory.Ideal.Maps

/-!
# Right orthogonality along a surjective ring map

Let `ρ : R → R̄` be a surjective ring map and `L`, `G` two `R̄`-modules, viewed as `R`-modules
through `ρ`. Right orthogonality over `R̄` (`Hom_{R̄}(L, G) = 0` and every extension of `L` by
`G` splits over `R̄`) does not in general give right orthogonality over `R`: an extension over
`R` need not be an `R̄`-module (`k[x]/(x²)` is a nonsplit `k[x]`-extension of `k` by `k`). It does
when the kernel of `ρ` is controlled by elements of two kinds:

* idempotents `s` with `ρ s = 0`, and
* central elements `z` with `ρ z = 0`,

in the sense that every `R`-module killed by all these elements is killed by the whole kernel
(`hker`). Indeed, in an extension `P` of `L` by `G` an idempotent `s` of the kernel maps `P` into
`G` and kills `G`, so `s P = s s P ⊆ s G = 0`; a central `z` of the kernel gives an `R`-linear
map `P → P` that kills `G` and lands in `G`, hence a map `L → G`, which vanishes. So `P` is an
`R̄`-module, and the `R̄`-splitting applies (`IsRightOrthogonal.of_surjective`).

This is used in the trace half of B. Webster, *Knot invariants and higher representation
theory*, arXiv:1309.3796v3, proof of Lemma 7.19, to pass from the identity (IC) over Webster's
algebra `T̃` to the KLR algebra of the window, of which `T̃` is the quotient by red dots, red
crossings and the idempotents with the red strands out of order.

## Main results

* `Categorification.IsRightOrthogonal.of_surjective`.
-/

universe u

noncomputable section

namespace Categorification

variable {R Rb : Type u} [Ring R] [Ring Rb] (ρ : R →+* Rb)

/-- The ring map `R̄ → End(P)` through which an `R`-module `P` killed by the kernel of the
surjection `ρ` becomes an `R̄`-module. -/
def endOfKerAnnihilates (hρ : Function.Surjective ρ) (P : Type u) [AddCommGroup P]
    [Module R P] (hP : ∀ a, ρ a = 0 → ∀ p : P, a • p = 0) : Rb →+* AddMonoid.End P :=
  (RingHom.liftOfRightInverse ρ (Function.surjInv hρ) (Function.rightInverse_surjInv hρ))
    ⟨Module.toAddMonoidEnd R P, fun a ha => by
      rw [RingHom.mem_ker] at ha ⊢
      exact AddMonoidHom.ext fun p => hP a ha p⟩

theorem endOfKerAnnihilates_apply (hρ : Function.Surjective ρ) (P : Type u) [AddCommGroup P]
    [Module R P] (hP : ∀ a, ρ a = 0 → ∀ p : P, a • p = 0) (r : R) (p : P) :
    endOfKerAnnihilates ρ hρ P hP (ρ r) p = r • p := by
  have h := RingHom.liftOfRightInverse_comp_apply ρ (Function.surjInv hρ)
    (Function.rightInverse_surjInv hρ)
    ⟨Module.toAddMonoidEnd R P, fun a ha => by
      rw [RingHom.mem_ker] at ha ⊢
      exact AddMonoidHom.ext fun p => hP a ha p⟩ r
  exact congrArg (fun f : AddMonoid.End P => f p) h

variable {ρ}

variable {L G : Type u} [AddCommGroup L] [Module R L] [Module Rb L] [AddCommGroup G]
  [Module R G] [Module Rb G]

/-- Maps that are linear over `R` are linear over `R̄`. -/
def linearMapOfSurjective (hρ : Function.Surjective ρ) {M N : Type u} [AddCommGroup M]
    [Module R M] [Module Rb M] [AddCommGroup N] [Module R N] [Module Rb N]
    (hM : ∀ (r : R) (m : M), ρ r • m = r • m) (hN : ∀ (r : R) (n : N), ρ r • n = r • n)
    (f : M →ₗ[R] N) : M →ₗ[Rb] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c m := by
    obtain ⟨r, rfl⟩ := hρ c
    rw [hM, RingHom.id_apply, hN, f.map_smul]

/-- Maps that are linear over `R̄` are linear over `R`. -/
def linearMapOfRestrict {M N : Type u} [AddCommGroup M]
    [Module R M] [Module Rb M] [AddCommGroup N] [Module R N] [Module Rb N]
    (hM : ∀ (r : R) (m : M), ρ r • m = r • m) (hN : ∀ (r : R) (n : N), ρ r • n = r • n)
    (f : M →ₗ[Rb] N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r m := by
    rw [← hM, ← hN, RingHom.id_apply, f.map_smul]

section Pullback

variable (E : Type u) [AddCommGroup E] [Module R E] (F : Submodule R E) (g : L →ₗ[R] E ⧸ F)

/-- The pullback `P = E ×_{E/F} L` of an extension along `g : L → E / F`. -/
def extPullback : Submodule R (E × L) :=
  LinearMap.ker (F.mkQ ∘ₗ LinearMap.fst R E L - g ∘ₗ LinearMap.snd R E L)

theorem mem_extPullback {x : E × L} : x ∈ extPullback E F g ↔ F.mkQ x.1 = g x.2 := by
  rw [extPullback, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The projection `P → L`. -/
def extPullbackSnd : extPullback E F g →ₗ[R] L :=
  LinearMap.snd R E L ∘ₗ (extPullback E F g).subtype

theorem extPullbackSnd_surjective : Function.Surjective (extPullbackSnd E F g) := by
  intro l
  obtain ⟨x, hx⟩ := F.mkQ_surjective (g l)
  exact ⟨⟨(x, l), (mem_extPullback E F g).2 hx⟩, rfl⟩

theorem fst_mem_of_snd_eq_zero {p : extPullback E F g} (hp : p.1.2 = 0) : p.1.1 ∈ F := by
  have h := (mem_extPullback E F g).1 p.2
  rw [hp, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero F).1 h

end Pullback

/-- **Right orthogonality along a surjective ring map** (the step from Webster's algebra `T̃`
to the KLR algebra of the window in the trace half of Webster v3, Lemma 7.19). Let `ρ : R → R̄`
be surjective and `L`, `G` be `R̄`-modules regarded as `R`-modules through `ρ` (`hL`, `hG`).
Suppose that every `R`-module killed by a family of idempotents (`Pi`) and of central
elements (`Pz`) of the kernel of `ρ` is killed by the kernel (`hker`). If `G` is right
orthogonal to `L` over `R̄`, then it is right orthogonal to `L` over `R`. -/
theorem IsRightOrthogonal.of_surjective (hρ : Function.Surjective ρ)
    (hL : ∀ (r : R) (l : L), ρ r • l = r • l) (hG : ∀ (r : R) (y : G), ρ r • y = r • y)
    (Pi Pz : R → Prop) (hPi : ∀ s, Pi s → IsIdempotentElem s ∧ ρ s = 0)
    (hPz : ∀ z, Pz z → (∀ y, Commute z y) ∧ ρ z = 0)
    (hker : ∀ (P : Type u) [AddCommGroup P] [Module R P],
      (∀ s, Pi s → ∀ p : P, s • p = 0) → (∀ z, Pz z → ∀ p : P, z • p = 0) →
        ∀ a, ρ a = 0 → ∀ p : P, a • p = 0)
    (h : IsRightOrthogonal Rb L G) : IsRightOrthogonal R L G := by
  have hom0 : ∀ f : L →ₗ[R] G, f = 0 := fun f => by
    have := h.hom_eq_zero (linearMapOfSurjective hρ hL hG f)
    exact LinearMap.ext fun l => LinearMap.congr_fun this l
  refine ⟨hom0, ?_⟩
  intro E _ _ F eF g
  -- the pullback extension `P` of `L` by `F`
  set P := extPullback E F g
  set π := extPullbackSnd E F g
  -- elements of the kernel of `ρ` kill `L` and `F`
  have hkL : ∀ a, ρ a = 0 → ∀ l : L, a • l = 0 := fun a ha l => by rw [← hL, ha, zero_smul]
  have hkF : ∀ a, ρ a = 0 → ∀ f : F, a • f = 0 := fun a ha f => by
    apply eF.injective
    rw [map_smul, map_zero, ← hG, ha, zero_smul]
  -- an element of the kernel maps `P` into `F × 0`
  have hsnd : ∀ a, ρ a = 0 → ∀ p : P, (a • p).1.2 = 0 := fun a ha p => hkL a ha p.1.2
  -- elements `(f, 0)` of `P` are killed by the kernel
  have hkF0 : ∀ a, ρ a = 0 → ∀ p : P, p.1.2 = 0 → a • p = 0 := fun a ha p hp => by
    have hF := fst_mem_of_snd_eq_zero E F g hp
    have h1 := hkF a ha ⟨p.1.1, hF⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact congrArg Subtype.val h1
    · change a • p.1.2 = 0
      rw [hp, smul_zero]
  have hkill : ∀ a, ρ a = 0 → ∀ p : P, a • p = 0 := by
    refine hker P ?_ ?_
    · intro s hs p
      obtain ⟨hidem, hs0⟩ := hPi s hs
      rw [← hidem.eq, mul_smul]
      exact hkF0 s hs0 _ (hsnd s hs0 p)
    · intro z hz p
      obtain ⟨hcomm, hz0⟩ := hPz z hz
      -- multiplication by `z` as an `R`-linear map `P → P`
      let zP : P →ₗ[R] P :=
        { toFun := fun q => z • q
          map_add' := fun q q' => smul_add z q q'
          map_smul' := fun r q => by
            rw [RingHom.id_apply, ← mul_smul, ← mul_smul, (hcomm r).eq] }
      have hker' : LinearMap.ker π ≤ LinearMap.ker zP := fun q hq =>
        hkF0 z hz0 q hq
      -- the induced map `L → P`, landing in `F × 0`
      let e := π.quotKerEquivOfSurjective (extPullbackSnd_surjective E F g)
      let zL : L →ₗ[R] P := (LinearMap.ker π).liftQ zP hker' ∘ₗ e.symm.toLinearMap
      have hzL : ∀ l, (zL l).1.2 = 0 := fun l => by
        obtain ⟨q, hq⟩ := (LinearMap.ker π).mkQ_surjective (e.symm l)
        change ((LinearMap.ker π).liftQ zP hker' (e.symm l)).1.2 = 0
        rw [← hq, Submodule.mkQ_apply, Submodule.liftQ_apply]
        exact hsnd z hz0 q
      let zF : L →ₗ[R] F :=
        { toFun := fun l => ⟨(zL l).1.1, fst_mem_of_snd_eq_zero E F g (hzL l)⟩
          map_add' := fun l l' => Subtype.ext (by simp)
          map_smul' := fun r l => Subtype.ext (by simp) }
      have h0 := hom0 (eF.toLinearMap ∘ₗ zF)
      have hzF : zF = 0 := by
        ext l
        have := LinearMap.congr_fun h0 l
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.zero_apply] at this
        exact congrArg Subtype.val ((map_eq_zero_iff eF eF.injective).1 this)
      have hp : zL (π p) = z • p := by
        change (LinearMap.ker π).liftQ zP hker' (e.symm (π p)) = z • p
        have : e.symm (π p) = (LinearMap.ker π).mkQ p :=
          e.symm_apply_eq.2 rfl
        rw [this, Submodule.mkQ_apply, Submodule.liftQ_apply]
        rfl
      rw [← hp]
      apply Subtype.ext
      refine Prod.ext ?_ (hzL _)
      exact congrArg Subtype.val (LinearMap.congr_fun hzF (π p))
  -- `P` as an `R̄`-module
  let _ : Module Rb P := Module.compHom P (endOfKerAnnihilates ρ hρ P hkill)
  have hPm : ∀ (r : R) (p : P), ρ r • p = r • p := fun r p =>
    endOfKerAnnihilates_apply ρ hρ P hkill r p
  let πb : P →ₗ[Rb] L := linearMapOfSurjective hρ hPm hL π
  have hπb : Function.Surjective πb := extPullbackSnd_surjective E F g
  -- the kernel of `π` is `F`, hence `G`
  let eK : LinearMap.ker πb ≃ₗ[Rb] G :=
    { toFun := fun q => eF ⟨q.1.1.1, fst_mem_of_snd_eq_zero E F g (LinearMap.mem_ker.1 q.2)⟩
      invFun := fun y => ⟨⟨(((eF.symm y : F) : E), 0), (mem_extPullback E F g).2 (by
          rw [map_zero]
          exact (Submodule.Quotient.mk_eq_zero F).2 (eF.symm y).2)⟩,
        LinearMap.mem_ker.2 rfl⟩
      left_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext
        refine Prod.ext ?_ ?_
        · change ((eF.symm (eF _) : F) : E) = _
          rw [LinearEquiv.symm_apply_apply]
        · exact (LinearMap.mem_ker.1 q.2).symm
      right_inv := fun y => by
        change eF ⟨((eF.symm y : F) : E), _⟩ = y
        rw [Subtype.coe_eta, LinearEquiv.apply_symm_apply]
      map_add' := fun q q' => by
        rw [← map_add]
        rfl
      map_smul' := fun c q => by
        obtain ⟨r, rfl⟩ := hρ c
        rw [RingHom.id_apply, hG, ← map_smul]
        congr 1
        apply Subtype.ext
        exact congrArg (fun p : P => p.1.1) (hPm r q.1) }
  let gb : L →ₗ[Rb] P ⧸ LinearMap.ker πb :=
    (πb.quotKerEquivOfSurjective hπb).symm.toLinearMap
  obtain ⟨hb, hhb⟩ := h.exists_lift P (LinearMap.ker πb) eK gb
  -- `π ∘ hb = id`
  have hsec : ∀ l, π (hb l) = l := fun l => by
    have h1 := LinearMap.congr_fun hhb l
    have h2 := congrArg (πb.quotKerEquivOfSurjective hπb) h1
    rw [LinearMap.comp_apply] at h2
    exact h2.trans ((πb.quotKerEquivOfSurjective hπb).apply_symm_apply l)
  refine ⟨LinearMap.fst R E L ∘ₗ P.subtype ∘ₗ linearMapOfRestrict hL hPm hb, ?_⟩
  ext l
  change F.mkQ (hb l).1.1 = g l
  rw [(mem_extPullback E F g).1 (hb l).2]
  exact congrArg g (hsec l)

end Categorification
