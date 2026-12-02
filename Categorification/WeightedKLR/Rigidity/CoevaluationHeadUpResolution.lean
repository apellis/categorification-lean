/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.UpResolutionRestrict
import Categorification.KLR.NilHeckeCornerPositivity
import Categorification.WeightedKLR.RedStrands.StandardHeadResolution
import Categorification.WeightedKLR.Rigidity.CoevaluationHeadClass

/-!
# Up-resolutions of the coevaluation head

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3,
Theorem 5.28 and the paragraph after Definition 7.4. Horizontal reflection carries
the resolutions in `C↑` of the two-red algebra to its right modules, including
the coevaluation head `L_μ`. The resolution of `L_μ` is used for the completed
trace in Proposition 7.20. In rank one the cyclotomic factors have resolutions
by the positive grading of the nilHecke corner.
-/

noncomputable section

namespace Categorification.Stendhal.CupCap

open DirectSum KLR CycKLR KLRAlgebra QuantumGroup QuantumGroup.UDot
open Categorification.Graded GProj

private theorem exists_upResolution_of_topsResolvable_of_algEquiv
    {k A B : Type} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] [Module.Finite k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B}
    (σ : B ≃ₐ[k] A)
    (hσ : ∀ ⦃d : ℤ⦄ ⦃b : B⦄, b ∈ ℬ d → σ b ∈ 𝒜 d)
    (hσ' : ∀ ⦃d : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 d → σ.symm a ∈ ℬ d)
    (htops : TopsResolvable 𝒜) (M : GFin ℬ) : ∃ c, Nonempty (GFin.UpResolution M c) := by
  let M' := M.restrict σ hσ'
  let := HasGdim.of_finiteDimensional 𝒜
  obtain ⟨c, ⟨R⟩⟩ : ∃ c, Nonempty (GFin.UpResolution M' c) := by
    apply GFin.exists_upResolution_of_isSubquotient
    intro L hL _
    obtain ⟨s, a, ⟨e⟩⟩ := IndecClass.exists_gradedEquiv_top_shift hL
    have hs : FiniteDimensional k s.top := Module.Finite.trans A s.top
    obtain ⟨c, ⟨Rs⟩⟩ := htops s hs
    exact ⟨_, ⟨(Rs.shift a).congr e.symm⟩⟩
  exact ⟨c, ⟨(R.restrict σ.symm hσ).congr (GFin.restrictSymmRestrictIso σ hσ' hσ M)⟩⟩

variable {I : Type} [Fintype I] [decEq : DecidableEq I] {k : Type} [Field k] {C : CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hP : IsRouquierQ C Q) (Λ : I → ℕ)
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (RD : WeightDatum C X Y)
  (highest : X) (dw : List (I × ℕ))

local notation "d" => (fun i => C.dot i i / 2 : I → ℤ)
set_option hygiene false in
local notation "ν" => (expandDiv dw : Multiset I)
set_option hygiene false in
local notation "Λ₂" => coevaluationLabels Λ RD highest ν
set_option hygiene false in
local notation "G" => stendhalGradingDatum Λ₂ hP.gradingDatum d (dotDegree C hP)

variable [Module.Finite k (TensorProductAlgebra k Q Λ₂ ν)ᵐᵒᵖ]

/-- The coevaluation head has a right projective resolution in `C↑`, using Theorem 5.28
of Webster, arXiv:1309.3796v3, for the trace in Proposition 7.20. The route hypothesis is
the one-red case of Theorem 5.28 for the two cyclotomic factors in Webster's grading. -/
theorem exists_upResolution_coevaluationHead_of_cyclotomic
    (hcyc : ∀ (r : Fin 2) (β : Multiset I), TopsResolvable (CycKLR.grade hP.gradingDatum (Λ₂ r) β)) :
    ∃ c, Nonempty (GFin.UpResolution (coevaluationHeadGFin hP Λ RD highest dw) c) := by
  obtain rfl : decEq = fun i j => Classical.propDecidable (i = j) := Subsingleton.elim _ _
  let : DecidableEq I := fun i j => Classical.propDecidable (i = j)
  let := tensorProductAlgebra_finite Λ₂ ν hP
  let ψ := FirstWeight.tensorReflectionG C hP Λ₂ ν
  refine exists_upResolution_of_topsResolvable_of_algEquiv ψ.unopAlgEquiv
    ψ.unopAlgEquiv_mem ψ.unopAlgEquiv_symm_mem ?_ (coevaluationHeadGFin hP Λ RD highest dw)
  refine topsResolvable_of_factors Λ₂ G hP ?_ ?_ (hcyc (Fin.last 1)) ν
  · rintro (i | r)
    · exact (C.dot_self_pos i).le
    · exact (by decide : (0 : ℤ) ≤ 2)
  · intro θ
    rw [restrictRedGrading_stendhalGradingDatum]
    intro s hs
    let labels : Fin 1 → I →₀ ℕ := Λ₂ ∘ Fin.castSucc
    let σ := SingleRed.cyclotomicEquiv Q labels θ
    let 𝓡 := CycKLR.grade hP.gradingDatum (labels 0) θ
    let 𝓣 := tensorProductGrade (stendhalGradingDatum labels hP.gradingDatum d (dotDegree C hP)) θ
    let := lastRedFinal_finite hP (labels 0) θ
    exact exists_upResolution_of_topsResolvable_of_algEquiv (𝒜 := 𝓡) (ℬ := 𝓣) σ.symm
      (fun _ _ ha => SingleRed.cyclotomicEquiv_symm_mem_grade labels hP.gradingDatum d (dotDegree C hP) θ ha)
      (fun _ _ ha => SingleRed.cyclotomicEquiv_mem_grade labels hP.gradingDatum d (dotDegree C hP) θ ha)
      (hcyc 0 θ) { toGMod := s.top, finiteDimensional := hs }

/-- The coevaluation head has a projective resolution in `C↑` in rank one by the
cyclotomic nilHecke corner case of Webster, arXiv:1309.3796v3, Theorem 5.28. -/
theorem exists_upResolution_coevaluationHead_rankOne [Unique I] :
    ∃ c, Nonempty (GFin.UpResolution (coevaluationHeadGFin hP Λ RD highest dw) c) := by
  apply exists_upResolution_coevaluationHead_of_cyclotomic hP Λ RD highest dw
  intro r β s hs
  let := lastRedFinal_finite hP (Λ₂ r) β
  exact CycKLR.exists_upResolution_of_forall hP.gradingDatum (Λ₂ r) (c := default)
    (fun i _ => Subsingleton.elim i _) (C.dot_self_pos default)
    { toGMod := s.top, finiteDimensional := hs }

end Categorification.Stendhal.CupCap
