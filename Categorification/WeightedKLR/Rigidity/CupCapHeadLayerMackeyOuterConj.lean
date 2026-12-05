/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.EndCornerConj
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerWindowPrefix
import Categorification.WeightedKLR.Rigidity.CupCapHeadLayerMackeyInnerFiltration

/-!
# The window corner of a suffix-fixed term at the cut of the outer Mackey decomposition

For the trace half of Webster, arXiv:1309.3796v3, §7.3, proof of Lemma 7.19: the window corner
of a suffix-fixed term of the outer Mackey layer `N - m` of `𝕊(S_+ X)` lives at the cut
`midPos s + N` at the end of the window. Moved along the identification of the layers at the
two equal cuts to the cut `|ν|` of the outer Mackey decomposition, the window acts on the image
`ι(v)` of the term by `ι_{ν,ν'}(Z_g ⊗ e(t₀))` (`windowCutAct_outerMap`): through the
concatenation `Z_g = ι_{π,W}(e(pre s) ⊗ ρ(g))` of the prefix idempotent and the window element
when the fixed suffix of the term is the common suffix `t₀` of the window loadings, and by zero
otherwise.

So the window corner of a term whose suffix is not `t₀` is zero, and an extension-closed property
holds for the window corner of the other terms as soon as it holds for its image at the cut `|ν|`
(`layerPieceCornerSatisfies_windowOuterPiece`).

Webster's proof does not spell this out. No new hypothesis.
-/

noncomputable section

namespace Categorification.KLR.KLRAlgebra

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k}

theorem castAlg_symm_castAlg_eq {A B C : Multiset I} (h : A = C) (h' : B = C) (h'' : B = A)
    (z : KLRAlgebra k Q B) : (castAlg Q h).symm (castAlg Q h' z) = castAlg Q h'' z := by
  subst h h''
  rfl

end Categorification.KLR.KLRAlgebra

namespace Categorification.Stendhal.CupCap

open KLR KLRAlgebra TypeA IsRightOrthogonal
open scoped TensorProduct

variable {I : Type} [DecidableEq I] {k : Type} [Field k] {ℓ : ℕ} {j : ℕ} {hj : j ≤ ℓ}
  {Q : I → I → MvPolynomial (Fin 2) k} {Λ : Fin ℓ → I →₀ ℕ} {Λc : Fin 2 → I →₀ ℕ}
  {θ γ ν₀ : Multiset I}

set_option hygiene false in
local notation "Lp" => plusBlockLabels Λ Λc j hj
set_option hygiene false in
local notation "Sp" => stendhalQ Q (plusBlockLabels Λ Λc j hj)
set_option hygiene false in
local notation "αP" => Multiset.map (Sum.map (id : I → I) (Fin.castAdd (2 + (ℓ - j))))
  (stendhalWeight j θ)
set_option hygiene false in
local notation "Rw" => KLRAlgebra k (stendhalQ Q Λc) (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "nCut" => midPos j s + Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "N" => Multiset.card (stendhalWeight 2 ν₀)
set_option hygiene false in
local notation "oC" => Sum.map (id : I → I) (Fin.cast (plusBlock_card j hj).symm) ∘ oldColour j hj
set_option hygiene false in
local notation "πW" => (Seq.prefixWt s (midPos j s) (midPos_le j s)).map oC
set_option hygiene false in
local notation "WW" => (stendhalWeight 2 ν₀).map (windowColour j hj)
set_option hygiene false in
local notation "νP" => windowPrefixWt j hj ν₀ s
set_option hygiene false in
local notation "νS" => windowSuffixWt j hj s

attribute [local instance] botCornerModuleRight botCornerModuleRight_isScalarTower
  botNModuleRight botNModuleRight_isScalarTower mackeySpectatorModule mackeySpectator_isScalarTower

variable (X : Type) [AddCommGroup X] [Module k X]
  [Module (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X]
  [IsScalarTower k (PlusFactorAlgebra Q Λ Λc j hj θ ν₀ γ) X] (hQ : KLRSymm Q)

set_option hygiene false in
local notation "Bp" => BlocksMid Q (plusBlockLabels Λ Λc j hj) θ ν₀ γ
  (PlusInput Q Λ Λc j hj θ ν₀ γ X) hQ

variable (s : Seq (stendhalWeight ℓ (θ + γ)))

set_option hygiene false in
local notation "OI" c:max => CutOuterIndex (a := j) (b := 2 + (ℓ - j)) θ (ν₀ + γ) νP νS c

set_option hygiene false in
local notation:max "LC[" c "]" => cutLayerCast Q Lp θ (ν₀ + γ) Bp
  (card_windowPrefixWt (hj := hj) (θ := θ) (γ := γ) (ν₀ := ν₀) s).symm c

set_option hygiene false in
local notation "V" c:max => SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp nCut c)
  (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp nCut c)

set_option hygiene false in
local notation "Y" c:max => SubLayer (cutMackeyFilt Q Lp θ (ν₀ + γ) Bp (Multiset.card νP) c)
  (cutMackeyFiltLower Q Lp θ (ν₀ + γ) Bp (Multiset.card νP) c)

set_option hygiene false in
local notation "f" p:max => cutInputOrderedOuterMap Q Lp θ (ν₀ + γ) Bp (Sigma.fst p)
  (Sigma.snd p) (windowPrefixWt_add_windowSuffixWt s)

variable (j hj Q Λ Λc θ γ ν₀) in
/-- The window on the layer `c` at the end of the window, as a non-unital ring map. -/
def windowLayerHomAt (c : ℕ) : Rw →ₙ+* Module.End k (V c) :=
  subLayerHom (windowEndAt j hj Q Λ Λc θ γ ν₀ X hQ s)
    (fun g _ hv => plusMackeyFilt_insertMap j hj Q Λ Λc θ γ ν₀ hQ X s g hv)
    (fun g v hv => windowEndAt_mem_lower X hQ s c g v hv)

variable (j hj Q Λ Λc θ γ ν₀) in
/-- **The window on the layer `c`, moved to the cut `|ν|` of the outer Mackey decomposition.** -/
def windowCutAct (c : ℕ) : Rw →ₙ+* Module.End k (Y c) :=
  conjEnd (windowLayerHomAt j hj Q Λ Λc θ γ ν₀ X hQ s c) (LC[c]).symm

variable (j hj Q Λ Λc ν₀) in
/-- The concatenation `ι_{π,W}(e(pre s) ⊗ ρ(g))` of the prefix idempotent and the window
element. -/
def windowPrefixBlock (g : Rw) : KLRAlgebra k Sp νP :=
  castAlg Sp (show πW + WW = windowPrefixWt j hj ν₀ s from rfl) (concat Sp πW WW
    (e (windowPrefixLoading j hj s) ⊗ₜ windowElement j hj Q Λ Λc ν₀ g))

set_option hygiene false in
local notation:max "χ[" c "]" => windowCutAct j hj Q Λ Λc θ γ ν₀ X hQ s c
set_option hygiene false in
local notation:max "fO[" p "]" => cutInputOrderedOuterMap Q Lp θ (ν₀ + γ) Bp (Sigma.fst p)
  (Sigma.snd p) (windowPrefixWt_add_windowSuffixWt s)
set_option hygiene false in
local notation "eR" => redOrderedKLR k Q Λc ν₀
set_option hygiene false in
local notation:max "PC[" c ", " p "]" => cutOuterPiece Q Lp θ (ν₀ + γ) Bp c
  (windowPrefixWt_add_windowSuffixWt s) (Sigma.fst p) (Sigma.snd p)

/-- **The window on the image of a suffix-fixed term at the cut `|ν|`.** -/
theorem windowCutAct_outerMap (c : ℕ) (g : Rw) (p : OI c)
    (v : Ind Sp p.1.val.α p.1.val.β
      ↥(MackeySpectatorFixedCoef (Q := Sp) p.1.val (CutInput Q Lp θ (ν₀ + γ) Bp) p.2)) :
    χ[c] g (fO[p] v) =
      if windowSuffixLoading j hj θ γ ν₀ s = seqCast p.1.val.h₂ p.2 then
        fO[p] ((castAlg Sp p.1.val.h₁).symm (windowPrefixBlock j hj Q Λ Λc ν₀ s g) • v)
      else 0 := by
  have hZ := windowThreeBlock_eq_windowAffine (j := j) (hj := hj) (Q := Q) (Λ := Λ)
    (Λc := Λc) (θ := θ) (γ := γ) (ν₀ := ν₀) s hQ g
  have e1 := symm_windowLayerAct (j := j) (hj := hj) (Q := Q) (Λ := Λ) (Λc := Λc) (θ := θ)
    (γ := γ) (ν₀ := ν₀) X hQ s g c (windowPrefixBlock j hj Q Λ Λc ν₀ s g) hZ (LC[c] (fO[p] v))
  have e2 := congrArg (cutLayerAct hQ (preservesMackeyFilt_castAlg_concat
      (n'' := Multiset.card αP) (windowPrefixWt_add_windowSuffixWt s).symm
      (windowPrefixBlock j hj Q Λ Λc ν₀ s g ⊗ₜ e (windowSuffixLoading j hj θ γ ν₀ s))) c)
    ((LC[c]).symm_apply_apply (fO[p] v))
  exact e1.trans (e2.trans (cutLayerAct_concat_cutInputOrderedOuterMap Q Lp θ (ν₀ + γ) Bp c
    (windowPrefixWt_add_windowSuffixWt s) hQ p.1 p.2 _ _ v))

theorem windowCutAct_comm (c : ℕ) (g : Rw) : χ[c] eR * χ[c] g = χ[c] g * χ[c] eR :=
  conjEnd_comm (windowLayerHomAt j hj Q Λ Λc θ γ ν₀ X hQ s c) (LC[c]).symm eR
    (subLayerHom_comm _ _ _ eR (windowEndAt_comm X hQ s)) g

theorem windowCutAct_one_mul (c : ℕ) : χ[c] 1 * χ[c] eR = χ[c] eR :=
  conjEnd_one_mul (windowLayerHomAt j hj Q Λ Λc θ γ ν₀ X hQ s c) (LC[c]).symm eR
    (subLayerHom_one_mul _ _ _ eR (windowEndAt_one_mul X hQ s))

/-- The window preserves the image of each suffix-fixed term at the cut `|ν|`. -/
theorem windowCutAct_mem_range (c : ℕ) (p : OI c) :
    ∀ g, ∀ y ∈ LinearMap.range fO[p], χ[c] g y ∈ LinearMap.range fO[p] := by
  rintro g _ ⟨v, rfl⟩
  refine (congrArg (· ∈ LinearMap.range fO[p]) (windowCutAct_outerMap X hQ s c g p v)).mpr ?_
  split_ifs
  · exact LinearMap.mem_range_self _ _
  · exact zero_mem _

theorem cutOuterPiece_eq_range (c : ℕ) (p : OI c) : PC[c, p] = LinearMap.range fO[p] :=
  le_antisymm
    (fun _ hy => (exists_of_mem_cutOuterPiece Q Lp θ (ν₀ + γ) Bp c
      (windowPrefixWt_add_windowSuffixWt s) p.1 p.2 hy).elim fun v hv =>
        (congrArg (· ∈ LinearMap.range fO[p]) hv).mp (LinearMap.mem_range_self _ v))
    (fun _ hy => hy.elim fun v hv => (congrArg (· ∈ PC[c, p]) hv).mp
      (cutInputOrderedOuterMap_mem_cutOuterPiece Q Lp θ (ν₀ + γ) Bp c
        (windowPrefixWt_add_windowSuffixWt s) p.1 p.2 v))

theorem windowOuterPiece_map_symm (c : ℕ) (p : OI c) :
    (windowOuterPiece j hj Q Λ Λc θ γ ν₀ X hQ s c p).map (LC[c]).symm.toLinearMap =
      LinearMap.range fO[p] :=
  (Submodule.map_comap_eq_of_surjective (LC[c]).symm.surjective PC[c, p]).trans
    (cutOuterPiece_eq_range X hQ s c p)

end Categorification.Stendhal.CupCap
