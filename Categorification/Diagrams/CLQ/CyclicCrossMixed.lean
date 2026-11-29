/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Diagrams.CLQ.CyclicCross

/-!
# The two mates of a crossing of `U_Q(g)` differ by `t_{ij} t_{ji}^{-1}`

S. Cautis, A. D. Lauda, *Implicit structure in 2-representations of quantum groups*,
arXiv:1111.1431v3, Definition 1.1 (`eq_almost_cyclic`): the rotations of the upward crossing
`E_j E_i ⟶ E_i E_j` by cups on the right and caps on the left, and by cups on the left and caps
on the right, are `t_{ij}` and `t_{ji}` times the downward crossing `F_j F_i ⟶ F_i F_j`.
(J. Brundan, arXiv:1501.00350v1, (1.13), defines the downward crossing as `t_{ij}^{-1}` times
the second rotation, with the roles of `i` and `j` exchanged.) So the right mate of the upward
crossing for the biadjunctions of two-letter words (nested cups and caps) is
`t_{ij} t_{ji}^{-1}` times its left mate. The same holds for the downward crossing, with the
same scalar, since mates of mates for the exchanged biadjunctions return the 2-morphism
(`Biadjunction.leftMate_symm_rightMate`). For `i = j` the scalar is `1`, which is the
cyclicity of `CLQ.upcross_same_isCyclic`, `CLQ.downcross_same_isCyclic`.

## Main results

* `CLQ.mixedRatio`: the scalar `t_{ij} t_{ji}^{-1}`.
* `CLQ.diag_rotCrossR_eq_smul_rotCrossL`.
* `CLQ.upcross_rightMate_eq_smul_leftMate`, `CLQ.downcross_rightMate_eq_smul_leftMate`.
* `Biadjunction.rightMate_symm_eq_smul_of_eq_smul`: the scalar relation between the two
  mates passes to the right mate.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StringDiagrams.Biadjunction

open CategoryTheory Bicategory

variable {R : Type*} [Semiring R] {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear R (a ⟶ b)] [LocallyLinear R B] {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- **The scalar relation between the two mates passes to the right mate**: if the right mate
of `α` is `r` times its left mate, then the same holds for the right mate of `α` with respect
to the exchanged biadjunctions. -/
theorem rightMate_symm_eq_smul_of_eq_smul (P : f ⊣⊢ g) (P' : f' ⊣⊢ g') (α : f ⟶ f')
    (r : R) (h : rightMate P P' α = r • leftMate P P' α) :
    rightMate P'.symm P.symm (rightMate P P' α) =
      r • leftMate P'.symm P.symm (rightMate P P' α) := by
  rw [leftMate_symm_rightMate]
  conv_lhs => rw [h]
  rw [rightMate_smul, rightMate_symm_leftMate]

end StringDiagrams.Biadjunction

namespace Categorification.KL3.Diagram.CLQ

open CategoryTheory StringDiagrams QuantumGroup UDot Presentation Biadjunction

universe w u v

variable {I : Type u} {C : CartanDatum I} {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  (RD : WeightDatum C X Y) (k : Type w) [CommRing k] (S : CL.CLScalars C k)

set_option hygiene false in
/-- The presentation `U_Q(g)` with `r = 1`. -/
local notation "PQ" => pres RD k S
set_option hygiene false in
local notation "piv" => (inv RD).toColourDuality.pivotal
set_option hygiene false in
local notation "gUp" => PivotalGen.gen (Gen0.cross true j i ν)
set_option hygiene false in
local notation "gDn" => PivotalGen.gen (Gen0.cross false j i (sh RD (up i) + (sh RD (up j) + ν)))

variable {k} in
/-- **The ratio of the two rotations of a crossing**: `t_{ij} t_{ji}^{-1}`. -/
def mixedRatio (S : CL.CLScalars C k) (j i : I) : k := (S.t i j : k) * (((S.t j i)⁻¹ : kˣ) : k)

theorem mixedRatio_self (i : I) : mixedRatio S i i = 1 := by
  rw [mixedRatio, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The ratios of the two orders of colours are inverse: `t_{ji} t_{ij}^{-1} t_{ij} t_{ji}^{-1}`
is `1`. -/
theorem mixedRatio_mul_mixedRatio (j i : I) : mixedRatio S i j * mixedRatio S j i = 1 := by
  rw [mixedRatio, mixedRatio, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_assoc,
    inv_mul_cancel_left, mul_inv_cancel, Units.val_one]

/-- In `U_Q(g)` the right rotation of the upward crossing is `t_{ij}` times the downward
crossing (CL Definition 1.1, `eq_almost_cyclic`). -/
theorem diag_rotCrossR_eq_smul (j i : I) (μ : X) :
    (PQ).diag (rotCrossR RD j i μ) =
      ((S.withRone.t i j : kˣ) : k) • (PQ).diag (downCross RD j i μ) := by
  have hR := (PQ).lin_rel_self (.inr (.cycCrossR j i μ))
  change (PQ).lin ((((S.withRone.t i j)⁻¹ : kˣ) : k) •
    LinDiagram.of (rotCrossR RD j i μ) - LinDiagram.of (downCross RD j i μ)) = 0 at hR
  rw [lin_sub, lin_smul, lin_of, lin_of, sub_eq_zero] at hR
  rw [← hR, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- In `U_Q(g)` the left rotation of the upward crossing is `t_{ji}` times the downward
crossing (CL Definition 1.1, `eq_almost_cyclic`). -/
theorem diag_rotCrossL_eq_smul (j i : I) (μ : X) :
    (PQ).diag (rotCrossL RD j i μ) =
      ((S.withRone.t j i : kˣ) : k) • (PQ).diag (downCross RD j i μ) := by
  have hL := (PQ).lin_rel_self (.inr (.cycCrossL j i μ))
  change (PQ).lin ((((S.withRone.t j i)⁻¹ : kˣ) : k) •
    LinDiagram.of (rotCrossL RD j i μ) - LinDiagram.of (downCross RD j i μ)) = 0 at hL
  rw [lin_sub, lin_smul, lin_of, lin_of, sub_eq_zero] at hL
  rw [← hL, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- **The two rotations of the upward crossing differ by `t_{ij} t_{ji}^{-1}`**. -/
theorem diag_rotCrossR_eq_smul_rotCrossL (j i : I) (μ : X) :
    (PQ).diag (rotCrossR RD j i μ) = mixedRatio S j i • (PQ).diag (rotCrossL RD j i μ) := by
  rw [diag_rotCrossR_eq_smul, diag_rotCrossL_eq_smul, smul_smul]
  congr 1
  simp only [mixedRatio, CL.CLScalars.withRone_t]
  rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- The dual of the two-letter target word `E_i E_j` of the upward crossing. -/
abbrev dualCodObj (j i : I) (ν : X) : Obj (psig RD) :=
  ⟨ν, [⟨dn j, sh RD (up j) + ν⟩, ⟨dn i, sh RD (up i) + (sh RD (up j) + ν)⟩]⟩

/-- The dual of the two-letter source word `E_j E_i` of the upward crossing. -/
abbrev dualDomObj (j i : I) (ν : X) : Obj (psig RD) :=
  ⟨ν, [⟨dn i, sh RD (up i) + ν⟩, ⟨dn j, sh RD (up j) + (sh RD (up i) + ν)⟩]⟩

theorem layers_rightRotate_upcross (j i : I) (ν : X)
    (hg : (psig RD).GenValid (.gen (.cross true j i ν))) :
    List.map (fun x => Layer.wl (dualCodObj RD j i ν) x)
          (cupLayers (E := (inv RD)) ((psig RD).left (gUp))
            [⟨up j, sh RD (up i) + ν⟩, ⟨up i, ν⟩]) ++
        List.map (fun x => Layer.wl (dualCodObj RD j i ν) x)
          (List.map (fun x => x.wr (dualDomObj RD j i ν).word)
            (Diagram.layers (genDiag (gUp) hg))) ++
      List.map (fun x => x.wr (dualDomObj RD j i ν).word)
        (capLayers (E := (inv RD)) ((psig RD).right (gUp))
          [⟨up i, sh RD (up j) + ν⟩, ⟨up j, ν⟩]) =
    Diagram.layers (rotCrossR RD j i (sh RD (up i) + (sh RD (up j) + ν))) := by
  simp only [genDiag, cupLayers, capLayers, Diagram.layers_layer, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, Layer.wl, Layer.wr,
    rotCrossR, layers_mkD, layList, lay]
  simp only [wt_cons, wt_nil, wd_cons, wd_nil, Shape.dom_cup, Shape.dom_cap, Shape.dom_cross,
    List.cons_append, List.nil_append, Letter.dual_mk, Bool.not_true,
    Shape.gen, inv_dual, Signature.ColourDuality.dualWord_cons,
    Signature.ColourDuality.dualWord_nil, Signature.ColourDuality.pivotal_dual,
    psig_right_cross]
  region_tac

theorem layers_leftRotate_upcross (j i : I) (ν : X)
    (hg : (psig RD).GenValid (.gen (.cross true j i ν))) :
    List.map (fun x => x.wr (dualCodObj RD j i ν).word)
          (cupRLayers (E := (inv RD)) ((psig RD).right (gUp))
            [⟨up j, sh RD (up i) + ν⟩, ⟨up i, ν⟩]) ++
        List.map (fun x => Layer.wl (dualDomObj RD j i ν) x)
          (List.map (fun x => x.wr (dualCodObj RD j i ν).word)
            (Diagram.layers (genDiag (gUp) hg))) ++
      List.map (fun x => Layer.wl (dualDomObj RD j i ν) x)
        (capRLayers (E := (inv RD)) ((psig RD).left (gUp))
          [⟨up i, sh RD (up j) + ν⟩, ⟨up j, ν⟩]) =
    Diagram.layers (rotCrossL RD j i (sh RD (up i) + (sh RD (up j) + ν))) := by
  simp only [genDiag, cupRLayers, capRLayers, Diagram.layers_layer, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, Layer.wl, Layer.wr,
    rotCrossL, layers_mkD, layList, lay]
  simp only [wt_cons, wt_nil, wd_cons, wd_nil, Shape.dom_cup, Shape.dom_cap, Shape.dom_cross,
    List.cons_append, List.nil_append, Letter.dual_mk, Bool.not_true,Bool.not_false,
    Shape.gen, inv_dual, Signature.ColourDuality.dualWord_cons,
    Signature.ColourDuality.dualWord_nil, Signature.ColourDuality.pivotal_dual,
    psig_right_cross]
  region_tac

/-- **The right mate of the upward crossing is `t_{ij} t_{ji}^{-1}` times its left mate**, for
the biadjunctions of two-letter words (CL Definition 1.1, `eq_almost_cyclic`). -/
theorem upcross_rightMate_eq_smul_leftMate (j i : I) (ν : X)
    (hg : (psig RD).GenValid (.gen (.cross true j i ν))) :
    rightMate (biadj (biadjColour RD k S) ((PQ).genDom _ hg))
        (biadj (biadjColour RD k S) ((PQ).genCod _ hg)) ((PQ).gen2 _ hg) =
      mixedRatio S j i • leftMate (biadj (biadjColour RD k S) ((PQ).genDom _ hg))
        (biadj (biadjColour RD k S) ((PQ).genCod _ hg)) ((PQ).gen2 _ hg) := by
  obtain ⟨cup, hcup, hcupL⟩ := biadjW_left_unit_isDiag (zigzags RD k S) _ ((PQ).genDom _ hg) rfl
  obtain ⟨cap', hcap, hcapL⟩ :=
    biadjW_left_counit_isDiag (zigzags RD k S) _ ((PQ).genCod _ hg) rfl
  obtain ⟨cupR, hcupR, hcupRL⟩ :=
    biadjW_right_unit_isDiag (zigzags RD k S) _ ((PQ).genDom _ hg) rfl
  obtain ⟨capR', hcapR, hcapRL⟩ :=
    biadjW_right_counit_isDiag (zigzags RD k S) _ ((PQ).genCod _ hg) rfl
  replace hcup : (biadj (biadjColour RD k S) ((PQ).genDom _ hg)).left.unit = (PQ).diag cup := hcup
  replace hcap : (biadj (biadjColour RD k S) ((PQ).genCod _ hg)).left.counit =
    (PQ).diag cap' := hcap
  replace hcupR : (biadj (biadjColour RD k S) ((PQ).genDom _ hg)).right.unit =
    (PQ).diag cupR := hcupR
  replace hcapR : (biadj (biadjColour RD k S) ((PQ).genCod _ hg)).right.counit =
    (PQ).diag capR' := hcapR
  rw [show (PQ).gen2 _ hg = (PQ).diag (genDiag _ hg) from rfl,
    rightMate_diag _ _ cup hcup cap' hcap, leftMate_diag _ _ cupR hcupR capR' hcapR]
  have h₁ : ((PQ).genDom _ hg).obj.word = [⟨up j, sh RD (up i) + ν⟩, ⟨up i, ν⟩] := rfl
  have h₂ : ((PQ).genCod _ hg).obj.word = [⟨up i, sh RD (up j) + ν⟩, ⟨up j, ν⟩] := rfl
  have h₃ : ((PQ).dualHom piv ((PQ).genCod _ hg)).obj = dualCodObj RD j i ν := rfl
  have h₄ : ((PQ).dualHom piv ((PQ).genDom _ hg)).obj = dualDomObj RD j i ν := rfl
  have e : ((PQ).dualHom piv ((PQ).genCod _ hg)).obj =
      ob RD (sh RD (up i) + (sh RD (up j) + ν)) [dn j, dn i] := by
    rw [h₃]; simp only [ob, wt_cons, wt_nil, wd_cons, wd_nil]; region_tac
  have e' : ((PQ).dualHom piv ((PQ).genDom _ hg)).obj =
      ob RD (sh RD (up i) + (sh RD (up j) + ν)) [dn i, dn j] := by
    rw [h₄]; simp only [ob, wt_cons, wt_nil, wd_cons, wd_nil]; region_tac
  rw [(PQ).diag_eq_of_layers_eq' _ (rotCrossR RD j i _) e e' ?_,
    (PQ).diag_eq_of_layers_eq' (leftRotateD _ _ _ _ cupR capR' _) (rotCrossL RD j i _) e e' ?_]
  · rw [diag_rotCrossR_eq_smul_rotCrossL, Linear.smul_comp, Linear.comp_smul]
  · rw [layers_leftRotateD, hcupRL, hcapRL, h₁, h₂, h₃, h₄]
    exact layers_leftRotate_upcross RD j i ν hg
  · rw [layers_rightRotateD, hcupL, hcapL, h₁, h₂, h₃, h₄]
    exact layers_rightRotate_upcross RD j i ν hg


set_option hygiene false in
local notation "WuD" => [⟨up j, sh RD (up i) + ν⟩, ⟨up i, ν⟩]
set_option hygiene false in
local notation "WuC" => [⟨up i, sh RD (up j) + ν⟩, ⟨up j, ν⟩]
set_option hygiene false in
local notation "WdD" => [⟨dn j, sh RD (dn i) + (sh RD (up i) + (sh RD (up j) + ν))⟩,
  ⟨dn i, sh RD (up i) + (sh RD (up j) + ν)⟩]
set_option hygiene false in
local notation "WdC" => [⟨dn i, sh RD (dn j) + (sh RD (up i) + (sh RD (up j) + ν))⟩,
  ⟨dn j, sh RD (up i) + (sh RD (up j) + ν)⟩]

/-- The two-letter source word `E_j E_i` of the upward crossing. -/
abbrev upDomObj (j i : I) (ν : X) : Obj (psig RD) :=
  ⟨(psig RD).left (PivotalGen.gen (Gen0.cross true j i ν)), WuD⟩

/-- The two-letter target word `E_i E_j` of the upward crossing. -/
abbrev upCodObj (j i : I) (ν : X) : Obj (psig RD) :=
  ⟨(psig RD).left (PivotalGen.gen (Gen0.cross true j i ν)), WuC⟩

theorem layers_rightRotate_downcross (j i : I) (ν : X)
    (hg : (psig RD).GenValid (.gen (.cross false j i (sh RD (up i) + (sh RD (up j) + ν))))) :
    List.map (fun x => Layer.wl (upDomObj RD j i ν) x)
          (cupLayers (E := (inv RD)) ((psig RD).left (gDn)) WdD) ++
        List.map (fun x => Layer.wl (upDomObj RD j i ν) x)
          (List.map (fun x => x.wr WuC) (Diagram.layers (genDiag (gDn) hg))) ++
      List.map (fun x => x.wr WuC) (capLayers (E := (inv RD)) ((psig RD).right (gDn)) WdC) =
    List.map (fun x => Layer.wl (upDomObj RD j i ν) x)
          (cupRLayers (E := (inv RD)) ((psig RD).right (gUp)) WuC) ++
        List.map (fun x => Layer.wl (upDomObj RD j i ν) x)
          (List.map (fun x => x.wr WuC) (Diagram.layers (genDiag (gDn) hg))) ++
      List.map (fun x => x.wr WuC) (capRLayers (E := (inv RD)) ((psig RD).left (gUp)) WuD) := by
    simp only [genDiag, cupLayers, capLayers, cupRLayers, capRLayers, Diagram.layers_layer,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_nil, Layer.wl, Layer.wr]
    simp only [List.nil_append, Letter.dual_mk, Bool.not_true, Bool.not_false, inv_dual,
      Signature.ColourDuality.dualWord_cons, Signature.ColourDuality.dualWord_nil,
      Signature.ColourDuality.pivotal_dual, psig_right_cross, psig_left_cross]
    region_tac

theorem layers_leftRotate_downcross (j i : I) (ν : X)
    (hg : (psig RD).GenValid (.gen (.cross false j i (sh RD (up i) + (sh RD (up j) + ν))))) :
    List.map (fun x => x.wr WuD) (cupRLayers (E := (inv RD)) ((psig RD).right (gDn)) WdD) ++
        List.map (fun x => Layer.wl (upCodObj RD j i ν) x)
          (List.map (fun x => x.wr WuD) (Diagram.layers (genDiag (gDn) hg))) ++
      List.map (fun x => Layer.wl (upCodObj RD j i ν) x)
        (capRLayers (E := (inv RD)) ((psig RD).left (gDn)) WdC) =
    List.map (fun x => x.wr WuD) (cupLayers (E := (inv RD)) ((psig RD).left (gUp)) WuC) ++
        List.map (fun x => Layer.wl (upCodObj RD j i ν) x)
          (List.map (fun x => x.wr WuD) (Diagram.layers (genDiag (gDn) hg))) ++
      List.map (fun x => Layer.wl (upCodObj RD j i ν) x)
        (capLayers (E := (inv RD)) ((psig RD).right (gUp)) WuD) := by
    simp only [genDiag, cupLayers, capLayers, cupRLayers, capRLayers, Diagram.layers_layer,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_nil, Layer.wl, Layer.wr]
    simp only [List.nil_append, Letter.dual_mk, Bool.not_true, Bool.not_false, inv_dual,
      Signature.ColourDuality.dualWord_cons, Signature.ColourDuality.dualWord_nil,
      Signature.ColourDuality.pivotal_dual, psig_right_cross, psig_left_cross]
    region_tac

theorem diag_eq_smul_transfer {S' : Signature} {R : Type*} [CommRing R] (P : Presentation S' R)
    {a b a' b' : Obj S'} (A B : a ⟶ b) (A' B' : a' ⟶ b') (e₁ : a = a') (e₂ : b = b')
    (hA : Diagram.layers A = Diagram.layers A') (hB : Diagram.layers B = Diagram.layers B')
    (c : R) (h : P.diag A' = c • P.diag B') : P.diag A = c • P.diag B := by
  rw [P.diag_eq_of_layers_eq' A A' e₁ e₂ hA, P.diag_eq_of_layers_eq' B B' e₁ e₂ hB, h,
    Linear.smul_comp, Linear.comp_smul]

/-- **The right mate of the downward crossing is `t_{ij} t_{ji}^{-1}` times its left mate**,
for the biadjunctions of two-letter words: the downward crossing is `t_{ij}^{-1}` times the
right mate of the upward one (CL Definition 1.1, `eq_almost_cyclic`), and the scalar relation
passes to right mates (`Biadjunction.rightMate_symm_eq_smul_of_eq_smul`). -/
theorem downcross_rightMate_eq_smul_leftMate (j i : I) (μ : X)
    (hg : (psig RD).GenValid (.gen (.cross false j i μ))) :
    rightMate (biadj (biadjColour RD k S) ((PQ).genDom _ hg))
        (biadj (biadjColour RD k S) ((PQ).genCod _ hg)) ((PQ).gen2 _ hg) =
      mixedRatio S j i • leftMate (biadj (biadjColour RD k S) ((PQ).genDom _ hg))
        (biadj (biadjColour RD k S) ((PQ).genCod _ hg)) ((PQ).gen2 _ hg) := by
  obtain ⟨ν, rfl⟩ : ∃ ν, μ = sh RD (up i) + (sh RD (up j) + ν) :=
    ⟨sh RD (dn j) + (sh RD (dn i) + μ), by simp⟩
  have hu := genValid_upcross RD j i ν
  have hβ := rightMate_symm_eq_smul_of_eq_smul _ _ _ _
    (upcross_rightMate_eq_smul_leftMate RD k S j i ν hu)
  have u₁ : ((PQ).genDom _ hu).obj.word = [⟨up j, sh RD (up i) + ν⟩, ⟨up i, ν⟩] := rfl
  have u₂ : ((PQ).genCod _ hu).obj.word = [⟨up i, sh RD (up j) + ν⟩, ⟨up j, ν⟩] := rfl
  have u₃ : ((PQ).dualHom piv ((PQ).genCod _ hu)).obj = dualCodObj RD j i ν := rfl
  have u₄ : ((PQ).dualHom piv ((PQ).genDom _ hu)).obj = dualDomObj RD j i ν := rfl
  obtain ⟨cup, hcup, hcupL⟩ := biadjW_left_unit_isDiag (zigzags RD k S) _ ((PQ).genDom _ hu) rfl
  obtain ⟨cap', hcap, hcapL⟩ :=
    biadjW_left_counit_isDiag (zigzags RD k S) _ ((PQ).genCod _ hu) rfl
  replace hcup : (biadj (biadjColour RD k S) ((PQ).genDom _ hu)).left.unit =
      (PQ).diag cup := hcup
  replace hcap : (biadj (biadjColour RD k S) ((PQ).genCod _ hu)).left.counit =
      (PQ).diag cap' := hcap
  rw [show (PQ).gen2 _ hu = (PQ).diag (genDiag _ hu) from rfl,
    rightMate_diag _ _ cup hcup cap' hcap] at hβ
  have e : ((PQ).dualHom piv ((PQ).genCod _ hu)).obj =
      ob RD (sh RD (up i) + (sh RD (up j) + ν)) [dn j, dn i] := by
    rw [u₃]; simp only [ob, wt_cons, wt_nil, wd_cons, wd_nil]; region_tac
  have e' : ((PQ).dualHom piv ((PQ).genDom _ hu)).obj =
      ob RD (sh RD (up i) + (sh RD (up j) + ν)) [dn i, dn j] := by
    rw [u₄]; simp only [ob, wt_cons, wt_nil, wd_cons, wd_nil]; region_tac
  have hb : ((PQ).genDom _ hg).obj = ((PQ).dualHom piv ((PQ).genCod _ hu)).obj := by
    rw [u₃]; show (⟨_, _⟩ : Obj (psig RD)) = _
    simp only [wd_cons, wd_nil, wt_cons, wt_nil, psig_left_cross, psig_dom_cross]
    region_tac
  have hb' : ((PQ).genCod _ hg).obj = ((PQ).dualHom piv ((PQ).genDom _ hu)).obj := by
    rw [u₄]; show (⟨_, _⟩ : Obj (psig RD)) = _
    simp only [wd_cons, wd_nil, wt_cons, wt_nil, psig_left_cross, psig_cod_cross]
    region_tac
  rw [(PQ).diag_eq_of_layers_eq' _ (rotCrossR RD j i _) e e' ?_,
    diag_rotCrossR_eq_smul RD k S j i _, Linear.smul_comp, Linear.comp_smul,
    ← (PQ).diag_eq_of_layers_eq' (Diagram.cast (genDiag _ hg) hb hb')
      (downCross RD j i _) e e' rfl, rightMate_smul, leftMate_smul, smul_comm (mixedRatio S j i)]
    at hβ
  swap
  · rw [layers_rightRotateD, hcupL, hcapL, u₁, u₂, u₃, u₄]
    exact layers_rightRotate_upcross RD j i ν hu
  replace hβ := congrArg (fun z => (((S.withRone.t i j)⁻¹ : kˣ) : k) • z) hβ
  simp only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hβ
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hβ
  obtain ⟨cupR', hcupR', hcupRL'⟩ :=
    biadjW_right_unit_isDiag (zigzags RD k S) _ ((PQ).genCod _ hu) rfl
  obtain ⟨capR, hcapR, hcapRL⟩ :=
    biadjW_right_counit_isDiag (zigzags RD k S) _ ((PQ).genDom _ hu) rfl
  obtain ⟨cup'', hcup'', hcupL''⟩ :=
    biadjW_left_unit_isDiag (zigzags RD k S) _ ((PQ).genCod _ hu) rfl
  obtain ⟨cap'', hcap'', hcapL''⟩ :=
    biadjW_left_counit_isDiag (zigzags RD k S) _ ((PQ).genDom _ hu) rfl
  rw [rightMate_diag _ _ cupR' hcupR' capR hcapR, leftMate_diag _ _ cup'' hcup'' cap'' hcap'']
    at hβ
  obtain ⟨dcup, hdcup, hdcupL⟩ :=
    biadjW_left_unit_isDiag (zigzags RD k S) _ ((PQ).genDom _ hg) rfl
  obtain ⟨dcap', hdcap', hdcapL⟩ :=
    biadjW_left_counit_isDiag (zigzags RD k S) _ ((PQ).genCod _ hg) rfl
  obtain ⟨dcupR, hdcupR, hdcupRL⟩ :=
    biadjW_right_unit_isDiag (zigzags RD k S) _ ((PQ).genDom _ hg) rfl
  obtain ⟨dcapR', hdcapR', hdcapRL⟩ :=
    biadjW_right_counit_isDiag (zigzags RD k S) _ ((PQ).genCod _ hg) rfl
  replace hdcup : (biadj (biadjColour RD k S) ((PQ).genDom _ hg)).left.unit =
    (PQ).diag dcup := hdcup
  replace hdcap' : (biadj (biadjColour RD k S) ((PQ).genCod _ hg)).left.counit =
    (PQ).diag dcap' := hdcap'
  replace hdcupR : (biadj (biadjColour RD k S) ((PQ).genDom _ hg)).right.unit =
    (PQ).diag dcupR := hdcupR
  replace hdcapR' : (biadj (biadjColour RD k S) ((PQ).genCod _ hg)).right.counit =
    (PQ).diag dcapR' := hdcapR'
  rw [show (PQ).gen2 _ hg = (PQ).diag (genDiag _ hg) from rfl,
    rightMate_diag _ _ dcup hdcup dcap' hdcap', leftMate_diag _ _ dcupR hdcupR dcapR' hdcapR']
  have d₁ : ((PQ).genDom _ hg).obj.word =
      [⟨dn j, sh RD (dn i) + (sh RD (up i) + (sh RD (up j) + ν))⟩,
        ⟨dn i, sh RD (up i) + (sh RD (up j) + ν)⟩] := rfl
  have d₂ : ((PQ).genCod _ hg).obj.word =
      [⟨dn i, sh RD (dn j) + (sh RD (up i) + (sh RD (up j) + ν))⟩,
        ⟨dn j, sh RD (up i) + (sh RD (up j) + ν)⟩] := rfl
  have d₃ : ((PQ).dualHom piv ((PQ).genCod _ hg)).obj = ((PQ).genDom _ hu).obj := by
    show (⟨_, _⟩ : Obj (psig RD)) = ⟨_, _⟩
    rw [d₂]
    simp only [psig_right_cross, psig_left_cross, psig_dom_cross, wd_cons, wd_nil,
      wt_cons, wt_nil, Signature.ColourDuality.dualWord_cons, Signature.ColourDuality.dualWord_nil,
      Signature.ColourDuality.pivotal_dual, inv_dual, List.nil_append, List.cons_append,
      Letter.dual_mk, Bool.not_false]
    region_tac
  have d₄ : ((PQ).dualHom piv ((PQ).genDom _ hg)).obj = ((PQ).genCod _ hu).obj := by
    show (⟨_, _⟩ : Obj (psig RD)) = ⟨_, _⟩
    rw [d₁]
    simp only [psig_right_cross, psig_left_cross, psig_cod_cross, wd_cons, wd_nil,
      wt_cons, wt_nil, Signature.ColourDuality.dualWord_cons, Signature.ColourDuality.dualWord_nil,
      Signature.ColourDuality.pivotal_dual, inv_dual, List.nil_append, List.cons_append,
      Letter.dual_mk, Bool.not_false]
    region_tac
  refine diag_eq_smul_transfer _ _ _ _ _ d₃ d₄ ?_ ?_ _ hβ
  all_goals
    simp only [layers_rightRotateD, layers_leftRotateD, hdcupL, hdcapL, hcupRL', hcapRL, hdcupRL,
      hdcapRL, hcupL'', hcapL'', d₁, d₂, u₁, u₂, d₃, d₄]
    simp only [Diagram.layers_cast]
  · exact layers_rightRotate_downcross RD j i ν hg
  · exact layers_leftRotate_downcross RD j i ν hg

end Categorification.KL3.Diagram.CLQ
