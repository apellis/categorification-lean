/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.RedStrands.Stendhal
import Categorification.KLR.Symmetries

/-!
# A coupled right pivot at two black strands

Webster, arXiv:1309.3796v2, §6.1, Lemma 6.8 and the cut after (6.21).
The two outgoing maps at the right extreme share a right-red crossing.
At exponent zero, its return crossing gives an explicit dependence and
a marked replacement with the same product at that pivot.
-/

namespace Categorification.Stendhal.BraidedStendhalAlgebra
open KLR KLRAlgebra TypeA

variable {I k : Type} [DecidableEq I] [CommRing k] {ℓ : ℕ} {ν : Multiset I}
    (Q : I → I → MvPolynomial (Fin 2) k) (Λ : Fin ℓ → I →₀ ℕ)
local notation "μ" => stendhalWeight ℓ ν
local notation "n" => Multiset.card μ
variable {A : Type*} [Ring A] [Algebra k A]
    (π : KLRAlgebra k (stendhalQ Q Λ) (stendhalWeight ℓ ν) →ₐ[k] A)

/-- The return across a zero-weight red crossing gives the lower idempotent. -/
theorem rightRedLeg_return_product_of_zeroExponent (v : Seq μ) (p : ℕ) (hp : p+1 < n)
    (b : Fin ℓ) (i : I) (hb : v.lbl ⟨p,by omega⟩ = .inr b)
    (hi : v.lbl ⟨p+1,hp⟩ = .inl i) (hex : Λ b i = 0) :
    π (ψ p * e (sadj n p • v)) * π (ψ p * e v) = π (e v) := by
  have sq := ψ_sq (Q := stendhalQ Q Λ) p hp v
  rw [hb,hi] at sq
  simp only [reduceCtorEq, ↓reduceIte, stendhalQ_inr_inl, ncEval_x2,
    hex, pow_zero, map_one, one_mul] at sq
  have he : (ψ p * e v : KLRAlgebra k (stendhalQ Q Λ) μ) =
      e (sadj n p • v) * ψ p := ψ_mul_e _ _
  rw [← map_mul, mul_assoc, ← mul_assoc (e (sadj n p • v)), ← he,
    mul_assoc, e_mul_self, ← mul_assoc, sq]

/-- When the return exponent at the right pivot is zero, a single right
crossing and the same crossing preceded by the adjacent crossing cannot jointly
reflect marks at a surviving upper cut. The target algebra may in particular
be the globally violated quotient with its prescribed higher ideal. -/
theorem exists_unmarked_twoColumnRelation_of_zeroExponent
    (v : Seq μ) (p : ℕ) (hp : p+2 < n) (b : Fin ℓ) (i : I)
    (hb : v.lbl ⟨p,by omega⟩ = .inr b)
    (hi : v.lbl ⟨p+1,by omega⟩ = .inl i) (hex : Λ b i = 0)
    (J : TwoSidedIdeal A) :
    let u := sadj n p • v
    let e₀ := π (e u)
    let d := π (ψ p * e v)
    let τ := π (ψ (p+1) * e v)
    e₀ ∉ J → ∃ (x y : A), e₀*x*e₀=x ∧ e₀*y*e₀=y ∧ y ∉ J ∧
      x*d+y*(d*τ)=0 := by
  intro u e₀ d τ hJ
  let g := π (ψ p * e u)
  have hgd : g*d = π (e v) := rightRedLeg_return_product_of_zeroExponent Q Λ π v p (by omega) b i hb hi hex
  have hd : e₀*d=d := by
    simp only [e₀,d,← map_mul]
    rw [ψ_mul_e, ← mul_assoc, e_mul_self]
  have hg : g*e₀=g := by
    simp only [e₀,g,← map_mul,mul_assoc,e_mul_self]
  have hτ : τ*π (e v)=τ := by
    simp only [τ,← map_mul,mul_assoc,e_mul_self]
  have idem : e₀*e₀=e₀ := by simp only [e₀,← map_mul,e_mul_self]
  refine ⟨d*τ*g,-e₀,?_,?_,?_,?_⟩
  · simp only [← mul_assoc, hd]
    simp only [mul_assoc, hg]
  · simp only [mul_neg,neg_mul,idem]
  · intro h
    exact hJ (by simpa only [neg_neg] using J.neg_mem h)
  · rw [mul_assoc (d*τ) g, hgd, mul_assoc d τ, hτ, neg_mul, ← mul_assoc e₀, hd, add_neg_cancel]

/-- At a zero-exponent right pivot, two jointly marked columns can be replaced
at that pivot by a single marked coefficient with the same product. -/
theorem exists_marked_twoColumnPivotReplacement_of_zeroExponent
    (v : Seq μ) (p : ℕ) (hp : p+2 < n) (b : Fin ℓ) (i : I)
    (hb : v.lbl ⟨p,by omega⟩ = .inr b)
    (hi : v.lbl ⟨p+1,by omega⟩ = .inl i) (hex : Λ b i = 0)
    (J : TwoSidedIdeal A) (x y : A) :
    let u := sadj n p • v
    let e₀ := π (e u)
    let d := π (ψ p * e v)
    let τ := π (ψ (p+1) * e v)
    e₀*x=x → e₀*y=y → x*d+y*(d*τ) ∈ J →
      ∃ z ∈ J, e₀*z*e₀=z ∧ z*d=x*d+y*(d*τ) := by
  intro u e₀ d τ hx hy hm
  let z := x*d + y*(d*τ)
  let g := π (ψ p * e u)
  have hgd : g*d = π (e v) := rightRedLeg_return_product_of_zeroExponent Q Λ π v p (by omega) b i hb hi hex
  have hd : d*π (e v)=d := by simp only [d,← map_mul,mul_assoc,e_mul_self]
  have hτ : τ*π (e v)=τ := by simp only [τ,← map_mul,mul_assoc,e_mul_self]
  have hg : g*e₀=g := by simp only [e₀,g,← map_mul,mul_assoc,e_mul_self]
  have hleft : e₀*z=z := by simp only [z,mul_add,← mul_assoc,hx,hy]
  have hright : z*π (e v)=z := by simp only [z,add_mul,mul_assoc,hd,hτ]
  refine ⟨z*g, J.mul_mem_right z g hm, ?_, ?_⟩
  · rw [mul_assoc e₀ (z*g) e₀, mul_assoc z g e₀, hg, ← mul_assoc e₀ z, hleft]
  · rw [mul_assoc, hgd, hright]

/-- Once both coupled joint coefficients of a four-exit relation are marked,
the uncoupled arms detect the other two coefficients. This is the residual
cancellation after a cycle correction in Webster v3, Lemma 6.9 after (6.22). -/
theorem fourExit_uncoupledJoints_mem_of_marked_rightJoints
    {A : Type*} [Ring A] (J : TwoSidedIdeal A)
    (h cA cC a₁ b₁ c₃ d₃ xA xB xC xD : A)
    (cancelA : ∀ x, h * x * cA = x → x * a₁ ∈ J → x ∈ J)
    (cancelC : ∀ x, h * x * cC = x → x * c₃ ∈ J → x ∈ J)
    (supportA : h * xA * cA = xA) (supportC : h * xC * cC = xC)
    (mark₁ : xB * b₁ - xA * a₁ ∈ J) (mark₃ : xC * c₃ + xD * d₃ ∈ J)
    (markB : xB ∈ J) (markD : xD ∈ J) : xA ∈ J ∧ xC ∈ J := by
  refine ⟨cancelA _ supportA ?_, cancelC _ supportC ?_⟩
  · simpa only [sub_sub_cancel] using J.sub_mem (J.mul_mem_right xB b₁ markB) mark₁
  · simpa only [add_sub_cancel_right] using J.sub_mem mark₃ (J.mul_mem_right xD d₃ markD)

/-- Correct the coupled right pair by a common cycle, then mark the two
remaining joints by the uncoupled arms. This is the four-exit instance of
the marked joint step after (6.22) in Webster v3, proof of Lemma 6.9. -/
theorem exists_marked_fourExitCycle
    {A : Type*} [Ring A] (J : TwoSidedIdeal A)
    (h cA cC : A) (a₀ a₁ b₁ b₂ c₀ c₃ d₂ d₃ : A) (a b c d : A)
    (cycle₀ : a*a₀=c*c₀) (cycle₁ : a*a₁=b*b₁)
    (cycle₂ : b*b₂=d*d₂) (cycle₃ : c*c₃=d*d₃)
    (rightA : a*cA=a) (rightC : c*cC=c)
    (cancelA : ∀ x, h*x*cA=x → x*a₁ ∈ J → x ∈ J)
    (cancelC : ∀ x, h*x*cC=x → x*c₃ ∈ J → x ∈ J)
    (xA xB xC xD : A) (supportA : h*xA*cA=xA) (supportC : h*xC*cC=xC)
    (mark₁ : xB*b₁-xA*a₁ ∈ J) (mark₂ : xD*d₂-xB*b₂ ∈ J)
    (mark₃ : xC*c₃+xD*d₃ ∈ J)
    (pairLift : xD*d₂-xB*b₂ ∈ J → ∃ z, h*z=z ∧ xB-z*b ∈ J ∧ xD-z*d ∈ J) :
    ∃ z : A, h*z=z ∧
      let A' := xA-z*a
      let B' := xB-z*b
      let C' := xC+z*c
      let D' := xD-z*d
      A' ∈ J ∧ B' ∈ J ∧ C' ∈ J ∧ D' ∈ J ∧
      A'*a₀+C'*c₀=xA*a₀+xC*c₀ ∧
      B'*b₁-A'*a₁=xB*b₁-xA*a₁ ∧
      D'*d₂-B'*b₂=xD*d₂-xB*b₂ ∧
      C'*c₃+D'*d₃=xC*c₃+xD*d₃ := by
  obtain ⟨z,hz,mb,md⟩ := pairLift mark₂
  let A' := xA-z*a
  let B' := xB-z*b
  let C' := xC+z*c
  let D' := xD-z*d
  have e₀ : A'*a₀+C'*c₀=xA*a₀+xC*c₀ := by
    simp only [A',C',sub_mul,add_mul,mul_assoc,cycle₀]
    abel
  have e₁ : B'*b₁-A'*a₁=xB*b₁-xA*a₁ := by
    simp only [A',B',sub_mul,mul_assoc,cycle₁]
    abel
  have e₂ : D'*d₂-B'*b₂=xD*d₂-xB*b₂ := by
    simp only [B',D',sub_mul,mul_assoc,cycle₂]
    abel
  have e₃ : C'*c₃+D'*d₃=xC*c₃+xD*d₃ := by
    simp only [C',D',sub_mul,add_mul,mul_assoc,cycle₃]
    abel
  have aSupported : h*A'*cA=A' := by
    simp only [A',mul_sub,sub_mul,supportA,←mul_assoc h z,hz,mul_assoc z a,rightA]
  have cSupported : h*C'*cC=C' := by
    simp only [C',mul_add,add_mul,supportC,←mul_assoc h z,hz,mul_assoc z c,rightC]
  obtain ⟨ma, mc⟩ := fourExit_uncoupledJoints_mem_of_marked_rightJoints J h cA cC
    a₁ b₁ c₃ d₃ A' B' C' D' cancelA cancelC aSupported cSupported
    (e₁ ▸ mark₁) (e₃ ▸ mark₃) mb md
  exact ⟨z,hz,ma,mb,mc,md,e₀,e₁,e₂,e₃⟩

/-- If the tail from the second right joint splits, the right-leg test on
the first joint provides the coupled lift. This applies to the tail from
`ajbi` to `ajib` at zero return exponent. -/
theorem fourExitPairLift_of_leftInverse
    {A : Type*} [Ring A] (J : TwoSidedIdeal A)
    (h cB cD b₂ d₂ b d g xB xD : A)
    (cycle₂ : b*b₂=d*d₂) (inverse : g*d=cD)
    (rightB : b*cB=b) (supportB : h*xB*cB=xB)
    (leftD : h*xD=xD) (rightD : xD*cD=xD)
    (cancelB : ∀ x, h*x*cB=x → x*b₂ ∈ J → x ∈ J)
    (hm : xD*d₂-xB*b₂ ∈ J) :
    ∃ z, h*z=z ∧ xB-z*b ∈ J ∧ xD-z*d ∈ J := by
  let z := xD*g
  have hz : h*z=z := by
    change h*(xD*g)=xD*g
    rw [← mul_assoc, leftD]
  have heD : z*d=xD := by
    change (xD*g)*d=xD
    rw [mul_assoc,inverse,rightD]
  have heB : h*(xB-z*b)*cB=xB-z*b := by
    simp only [mul_sub,sub_mul,supportB,←mul_assoc h z,hz,mul_assoc z b,rightB]
  refine ⟨z,hz,cancelB _ heB ?_,?_⟩
  · rw [sub_mul,mul_assoc,cycle₂,←mul_assoc z d,heD]
    simpa only [neg_sub] using J.neg_mem hm
  · rw [heD,sub_self]
    exact J.zero_mem

end Categorification.Stendhal.BraidedStendhalAlgebra
