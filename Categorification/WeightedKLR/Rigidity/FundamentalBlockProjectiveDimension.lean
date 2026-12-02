/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.FundamentalMiddleResolution
import Mathlib.RingTheory.FiniteLength

/-!
# Projective dimension in the one-black block for two fundamental labels

Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
§8.1, proof of Proposition 8.3, p. 84. For two fundamental type A₁ labels over
`ℚ`, the one-black block has two loading projectives. Their heads exhaust the
simple right modules, and their mixed-crossing resolutions bound the projective
dimension of every finite-length right module by two.
-/

noncomputable section

namespace Categorification.Stendhal.FundamentalCorner

open CategoryTheory MulOpposite

attribute [local instance 1100] IsIdempotentElem.instAlgebraCorner_categorification

local notation "T" => TensorProductAlgebra ℚ Q wt ({()} : Multiset Unit)
local notation "p" => terminalIdem
local notation "q" => middleIdem

private theorem loadingIdempotent (s : KLR.Seq (stendhalWeight 2 ({()} : Multiset Unit))) :
    IsIdempotentElem (project (StendhalAlgebraAllOrders.e s)) :=
  IsIdempotentElem.map (by simp [IsIdempotentElem, StendhalAlgebraAllOrders.e_mul_e]) project

private theorem headEquivOfSmulNeZero {A : Type} [Ring A] {e : A} (he : IsIdempotentElem e)
    {U : Submodule Aᵐᵒᵖ (rIdeal e)}
    (hU : ∀ N : Submodule Aᵐᵒᵖ (rIdeal e), N = U ↔ IsSimpleModule Aᵐᵒᵖ (rIdeal e ⧸ N))
    {M : Type} [AddCommGroup M] [Module Aᵐᵒᵖ M] [IsSimpleModule Aᵐᵒᵖ M]
    {z : M} (hz : op e • z ≠ 0) : Nonempty ((rIdeal e ⧸ U) ≃ₗ[Aᵐᵒᵖ] M) := by
  let f : rIdeal e →ₗ[Aᵐᵒᵖ] M :=
    { toFun := fun x => op x.val • z
      map_add' := fun x y => add_smul (op x.val) (op y.val) z
      map_smul' := fun c x => mul_smul c (op x.val) z }
  have hf : f ≠ 0 := fun h => hz (LinearMap.congr_fun h ⟨e, he.eq⟩)
  let α := f.quotKerEquivOfSurjective (LinearMap.surjective_of_ne_zero hf)
  have hker := (hU (LinearMap.ker f)).mpr (IsSimpleModule.congr α)
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans α⟩

/-- Every simple right module in the one-black block for two fundamental labels over
`ℚ` is a quotient at either the terminal loading or the middle loading. -/
theorem simple_equiv_terminal_or_middle (M : Type) [AddCommGroup M] [Module Tᵐᵒᵖ M]
    [IsSimpleModule Tᵐᵒᵖ M] :
    Nonempty ((rIdeal p ⧸ fundamentalCutTrace) ≃ₗ[Tᵐᵒᵖ] M) ∨
    Nonempty ((rIdeal q ⧸ middleCutTrace) ≃ₗ[Tᵐᵒᵖ] M) := by
  have := IsSimpleModule.nontrivial Tᵐᵒᵖ M
  obtain ⟨z, hz⟩ := exists_ne (0 : M)
  by_cases hp : op p • z = 0
  · right
    apply headEquivOfSmulNeZero (e := q) (z := z)
      (loadingIdempotent middle)
      middleCutTrace_eq_iff_simpleQuotient
    intro hq
    apply hz
    calc
      z = op (p + q) • z := by rw [terminalIdem_add_middleIdem, op_one, one_smul]
      _ = 0 := by rw [MulOpposite.op_add, add_smul, hp, hq, zero_add]
  · exact Or.inl (headEquivOfSmulNeZero
      (loadingIdempotent terminal)
      fundamentalCutTrace_eq_iff_simpleQuotient hp)

private theorem simple_projectiveDimension (M : Type) [AddCommGroup M] [Module Tᵐᵒᵖ M]
    [IsSimpleModule Tᵐᵒᵖ M] : HasProjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ M) 3 := by
  let : Module.Projective Tᵐᵒᵖ (rIdeal q) := middleProjectiveResolution.1
  let : Module.Projective Tᵐᵒᵖ (rIdeal p) := middleProjectiveResolution.2.1
  let : Projective fundamentalResolution.X₁ :=
    inferInstanceAs (Projective (ModuleCat.of Tᵐᵒᵖ (rIdeal q)))
  let : Projective fundamentalResolution.X₂ :=
    inferInstanceAs (Projective (ModuleCat.of Tᵐᵒᵖ (rIdeal p)))
  let : HasProjectiveDimensionLT fundamentalTerminalSimple 2 :=
    fundamentalResolution_shortExact.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
  rcases simple_equiv_terminal_or_middle M with h | h
  · obtain ⟨e⟩ := h
    let : HasProjectiveDimensionLT fundamentalTerminalSimple 3 :=
      hasProjectiveDimensionLT_of_ge _ 2 3 (by decide)
    exact hasProjectiveDimensionLT_of_iso e.toModuleIso 3
  · obtain ⟨e⟩ := h
    let : Projective middleTraceSequence.X₂ :=
      inferInstanceAs (Projective (ModuleCat.of Tᵐᵒᵖ (rIdeal q)))
    let : HasProjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ (rIdeal q ⧸ middleCutTrace)) 3 :=
      middleTraceSequence_shortExact.hasProjectiveDimensionLT_X₃ 2
        (inferInstanceAs (HasProjectiveDimensionLT fundamentalTerminalSimple 2)) inferInstance
    exact hasProjectiveDimensionLT_of_iso e.toModuleIso 3

/-- The finite homological dimension step of Webster, arXiv:1309.3796v3, proof of
Proposition 8.3, for the one-black block of two fundamental type A₁ labels over `ℚ`.
Every finite-length right module has projective dimension at most two. -/
theorem hasProjectiveDimensionLE_two_of_finiteLength
    (M : Type) [AddCommGroup M] [Module Tᵐᵒᵖ M] (h : IsFiniteLength Tᵐᵒᵖ M) :
    HasProjectiveDimensionLE (ModuleCat.of Tᵐᵒᵖ M) 2 := by
  induction h with
  | @of_subsingleton M _ _ _ =>
    let := (ModuleCat.isZero_of_subsingleton (ModuleCat.of Tᵐᵒᵖ M)).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 3 (by decide)
  | @of_simple_quotient M _ _ N _ _ ih =>
    apply (LinearMap.shortExact_shortComplexKer N.mkQ_surjective).hasProjectiveDimensionLT_X₂ 3
    · change HasProjectiveDimensionLT (ModuleCat.of Tᵐᵒᵖ (LinearMap.ker N.mkQ)) 3
      rwa [Submodule.ker_mkQ]
    · exact simple_projectiveDimension (M ⧸ N)

end Categorification.Stendhal.FundamentalCorner
