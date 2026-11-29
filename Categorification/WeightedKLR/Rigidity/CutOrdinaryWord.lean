/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.WeightedKLR.Rigidity.BarTensorSplit
import Categorification.WeightedKLR.RedStrands.OrdinaryShuffleWord
import Categorification.WeightedKLR.RedStrands.TensorPartialLowering

/-!
# Ordinary tensor words split at a cut of the red strands

B. Webster, *Knot invariants and higher representation theory*, arXiv:1309.3796v3, §4.7 and
§5.1: the word character of a partial standardization `𝕊^{λ_1…λ_a; λ_{a+1}…λ_{a+b}}` is
computed from the ordinary tensor-word vectors `barOrdinaryWord w` split into the two blocks
(`tensorSplit`). This file gives that split as a sum over masks (Webster's (5.10) with several
red strands in the second block).

A word `w` on `a + b` red strands has a first block `cutPrefix b w` (a word on `a` red strands)
and labels `cutSuffix b w` of the strands of the second block, starting with the red strand
`a + 1`. A mask assigns a bit to each strand of the second block: a black strand with bit
`false` goes to the first block (`cutLeft`), one with bit `true` to the second (`cutRight`);
only masks with every red strand of the second block marked `true` contribute
(`cutRedsRight`). The exponent (`cutExponent`) adds, at each black letter `i` sent to the first
block, the weight of the second-block vector at that point evaluated at `k̃_i`.

The expansion is proved for words with one strand per black block (`HasUnitBlacks`); every
word has the same loading and the same vector as such a word (`unitBlacks`).

## Main definitions

* `TensorWord.HasUnitBlacks`, `TensorWord.unitBlacks`.
* `cutPrefix`, `cutSuffix`, `cutLeft`, `cutRight`, `cutRedsRight`, `cutExponent`, `cutTerm`.
* `bitSum`: the sum over masks of a given length.

## Main results

* `barOrdinaryWord_torus`: the vector of a word is a weight vector for the `Δ̄`-action.
* `tensorSplit_barOrdinaryWord`: the mask expansion.
* `expandDiv_blocks_cut`: the loading of a word is its first block followed by the labels of
  the second block.
-/

noncomputable section

namespace Categorification.Stendhal.FirstWeight

open LieLean LieLean.QuantumGroup LieLean.QuantumGroup.GrandLoop KLR KLRAlgebra
open scoped TensorProduct

section Words

variable {I : Type*}

/-- A tensor word whose black blocks have one strand each. -/
def TensorWord.HasUnitBlacks : {n : ℕ} → TensorWord I n → Prop
  | _, .empty => True
  | _, .red w => w.HasUnitBlacks
  | _, .black w _ n => n = 1 ∧ w.HasUnitBlacks

/-- Split every black block of a tensor word into blocks of one strand. -/
def TensorWord.unitBlacks : {n : ℕ} → TensorWord I n → TensorWord I n
  | _, .empty => .empty
  | _, .red w => .red w.unitBlacks
  | _, .black w i n => appendOrdinaryBlack w.unitBlacks (List.replicate n i)

theorem appendOrdinaryBlack_hasUnitBlacks {n : ℕ} (s : List I) :
    ∀ w : TensorWord I n, w.HasUnitBlacks → (appendOrdinaryBlack w s).HasUnitBlacks := by
  induction s with
  | nil => exact fun w h => h
  | cons i s ih => exact fun w h => ih (w.black i 1) ⟨rfl, h⟩

theorem TensorWord.unitBlacks_hasUnitBlacks : ∀ {n : ℕ} (w : TensorWord I n),
    w.unitBlacks.HasUnitBlacks
  | _, .empty => trivial
  | _, .red w => w.unitBlacks_hasUnitBlacks
  | _, .black w _ _ => appendOrdinaryBlack_hasUnitBlacks _ _ w.unitBlacks_hasUnitBlacks

theorem TensorWord.expandDiv_unitBlacks : ∀ {n : ℕ} (w : TensorWord I n),
    expandDiv w.unitBlacks.blocks = expandDiv w.blocks
  | _, .empty => rfl
  | _, .red w => by
    rw [TensorWord.unitBlacks, TensorWord.expandDiv_blocks_red,
      TensorWord.expandDiv_blocks_red, w.expandDiv_unitBlacks]
  | _, .black w i m => by
    rw [TensorWord.unitBlacks, appendOrdinaryBlack_blocks, TensorWord.expandDiv_blocks_black,
      w.expandDiv_unitBlacks, List.map_replicate]

theorem content_appendOrdinaryBlack [DecidableEq I] {n : ℕ} (s : List I) :
    ∀ w : TensorWord I n,
      (appendOrdinaryBlack w s).content.toMultiset = w.content.toMultiset + (s : Multiset I) := by
  induction s with
  | nil => intro w; simp [appendOrdinaryBlack]
  | cons i s ih =>
    intro w
    change (appendOrdinaryBlack (w.black i 1) s).content.toMultiset = _
    rw [ih, TensorWord.content, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
      ← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc]

theorem TensorWord.content_unitBlacks [DecidableEq I] : ∀ {n : ℕ} (w : TensorWord I n),
    w.unitBlacks.content.toMultiset = w.content.toMultiset
  | _, .empty => rfl
  | _, .red w => w.content_unitBlacks
  | _, .black w i m => by
    rw [TensorWord.unitBlacks, content_appendOrdinaryBlack, w.content_unitBlacks,
      TensorWord.content, Finsupp.toMultiset_add, Finsupp.toMultiset_single,
      Multiset.coe_replicate, Multiset.nsmul_singleton]

variable {a : ℕ}

/-- The first block of a word on `a + b` red strands: the word up to the red strand `a + 1`. -/
def cutPrefix : (b : ℕ) → TensorWord I (a + b) → TensorWord I a
  | 0, w => w
  | b + 1, .red w => cutPrefix b w
  | b + 1, .black w _ _ => cutPrefix (b + 1) w

/-- The labels of the strands of the second block, from the red strand `a + 1` on. -/
def cutSuffix : (b : ℕ) → TensorWord I (a + b) → List (I ⊕ Fin (a + b))
  | 0, _ => []
  | b + 1, .red w => (cutSuffix b w).map (addRedColor (a + b)) ++ [.inr (Fin.last (a + b))]
  | b + 1, .black w i n => cutSuffix (b + 1) w ++ List.replicate n (.inl i)

/-- The second block of a word with one strand per black block, keeping the black strands
marked `true` (the bits are read from the end of the list). -/
def cutRight : (b : ℕ) → TensorWord I (a + b) → List Bool → TensorWord I b
  | 0, _, _ => .empty
  | b + 1, .red w, bs => .red (cutRight b w bs.dropLast)
  | b + 1, .black w i _, bs =>
    if bs.getLast? = some true then (cutRight (b + 1) w bs.dropLast).black i 1
    else cutRight (b + 1) w bs.dropLast

/-- The black letters of the second block marked `false`, in loading order. -/
def cutLeft : (b : ℕ) → TensorWord I (a + b) → List Bool → List I
  | 0, _, _ => []
  | b + 1, .red w, bs => cutLeft b w bs.dropLast
  | b + 1, .black w i _, bs =>
    if bs.getLast? = some true then cutLeft (b + 1) w bs.dropLast
    else cutLeft (b + 1) w bs.dropLast ++ [i]

/-- Every red strand of the second block is marked `true`. -/
def cutRedsRight : (b : ℕ) → TensorWord I (a + b) → List Bool → Bool
  | 0, _, _ => true
  | b + 1, .red w, bs => (bs.getLast? == some true) && cutRedsRight b w bs.dropLast
  | b + 1, .black w _ _, bs => cutRedsRight (b + 1) w bs.dropLast

theorem expandDiv_blocks_cut : ∀ (b : ℕ) (w : TensorWord I (a + b)),
    expandDiv w.blocks =
      (expandDiv (cutPrefix b w).blocks).map (Sum.map id (Fin.castAdd b)) ++ cutSuffix b w
  | 0, w => by
    rw [cutPrefix, cutSuffix, List.append_nil]
    conv_lhs => rw [← List.map_id (expandDiv w.blocks)]
    congr 1
    funext z
    cases z <;> rfl
  | b + 1, .red w => by
    rw [TensorWord.expandDiv_blocks_red, expandDiv_blocks_cut b w, cutPrefix, cutSuffix]
    simp only [List.map_append, List.map_map, List.append_assoc]
    congr 2
    funext z
    cases z <;> rfl
  | b + 1, .black w i n => by
    rw [TensorWord.expandDiv_blocks_black, expandDiv_blocks_cut (b + 1) w, cutPrefix, cutSuffix,
      List.append_assoc]

section Unfold

variable {b : ℕ} (l : List Bool)

theorem cutPrefix_red (w : TensorWord I (a + b)) : cutPrefix (b + 1) w.red = cutPrefix b w := by
  rw [cutPrefix]

theorem cutPrefix_black (w : TensorWord I (a + (b + 1))) (i : I) (n : ℕ) :
    cutPrefix (b + 1) (w.black i n) = cutPrefix (b + 1) w := by
  rw [cutPrefix]

theorem cutRight_red (w : TensorWord I (a + b)) (x : Bool) :
    cutRight (b + 1) w.red (l ++ [x]) = (cutRight b w l).red := by
  rw [cutRight, List.dropLast_concat]

theorem cutRight_black_true (w : TensorWord I (a + (b + 1))) (i : I) (n : ℕ) :
    cutRight (b + 1) (w.black i n) (l ++ [true]) = (cutRight (b + 1) w l).black i 1 := by
  rw [cutRight, List.getLast?_concat, List.dropLast_concat]
  simp

theorem cutRight_black_false (w : TensorWord I (a + (b + 1))) (i : I) (n : ℕ) :
    cutRight (b + 1) (w.black i n) (l ++ [false]) = cutRight (b + 1) w l := by
  rw [cutRight, List.getLast?_concat, List.dropLast_concat]
  simp

theorem cutLeft_red (w : TensorWord I (a + b)) (x : Bool) :
    cutLeft (b + 1) w.red (l ++ [x]) = cutLeft b w l := by
  rw [cutLeft, List.dropLast_concat]

theorem cutLeft_black_true (w : TensorWord I (a + (b + 1))) (i : I) (n : ℕ) :
    cutLeft (b + 1) (w.black i n) (l ++ [true]) = cutLeft (b + 1) w l := by
  rw [cutLeft, List.getLast?_concat, List.dropLast_concat]
  simp

theorem cutLeft_black_false (w : TensorWord I (a + (b + 1))) (i : I) (n : ℕ) :
    cutLeft (b + 1) (w.black i n) (l ++ [false]) = cutLeft (b + 1) w l ++ [i] := by
  rw [cutLeft, List.getLast?_concat, List.dropLast_concat]
  simp

theorem cutRedsRight_red (w : TensorWord I (a + b)) (x : Bool) :
    cutRedsRight (b + 1) w.red (l ++ [x]) = (x && cutRedsRight b w l) := by
  rw [cutRedsRight, List.getLast?_concat, List.dropLast_concat]
  cases x <;> rfl

theorem cutRedsRight_black (w : TensorWord I (a + (b + 1))) (i : I) (n : ℕ) (x : Bool) :
    cutRedsRight (b + 1) (w.black i n) (l ++ [x]) = cutRedsRight (b + 1) w l := by
  rw [cutRedsRight, List.dropLast_concat]

end Unfold

end Words

section Masks

variable {M : Type*} [AddCommMonoid M]

/-- The sum over all masks of length `N`. -/
def bitSum (N : ℕ) (F : List Bool → M) : M :=
  ∑ c : Fin N → Bool, F (List.ofFn c)

theorem bitSum_zero (F : List Bool → M) : bitSum 0 F = F [] := by
  simp [bitSum]

theorem bitSum_succ (N : ℕ) (F : List Bool → M) :
    bitSum (N + 1) F = bitSum N (fun l => F (l ++ [false]) + F (l ++ [true])) := by
  unfold bitSum
  refine (Fintype.sum_equiv (Fin.snocEquiv (fun _ => Bool)).symm _
    (fun p => F (List.ofFn (Fin.snocEquiv (fun _ => Bool) p))) (fun c => by simp)).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
  rw [List.ofFn_succ', List.ofFn_succ']
  simp

theorem map_bitSum {M' : Type*} [AddCommMonoid M'] {F' : Type*} [FunLike F' M M']
    [AddMonoidHomClass F' M M'] (φ : F') (N : ℕ) (F : List Bool → M) :
    φ (bitSum N F) = bitSum N (fun l => φ (F l)) :=
  map_sum φ _ _

theorem bitSum_congr {N : ℕ} {F F' : List Bool → M} (h : ∀ l, F l = F' l) :
    bitSum N F = bitSum N F' := by
  simp only [bitSum, h]

end Masks

section Vectors

variable {I Y : Type*} [DecidableEq I] [AddCommGroup Y] {D : LusztigCartanDatum I}
  {R : D.RootDatum Y}

local notation "L" => RatFunc ℚ
local notation "v" => (RatFunc.X : L)
private local instance cutWordNeZero : NeZero v := ⟨RatFunc.X_ne_zero⟩
local notation "ρ̄" => barTensorRepresentation

/-- The weight `Σ_j λ_j − Σ ν` of a tensor word on the weights `wt`, `ν` its black content. -/
def tensorWordWeight {n : ℕ} (wt : Fin n → Dom R) (w : TensorWord I n) : Y →+ ℤ :=
  (∑ j, (wt j).1) - R.rootSum w.content

/-- `K_μ` on a vector appended to a highest-weight vector, for the `Δ̄`-action. -/
theorem barTensorRepresentation_K_append {n : ℕ} (wt : Fin (n + 1) → Dom R) (μ : Y)
    (x : TensorSpace (fun j : Fin n => wt j.castSucc))
    (y : IrreducibleModule R v (wt (Fin.last n)).1) :
    ρ̄ wt (K R v μ) (appendTensor wt x y) =
      appendTensor wt (ρ̄ _ (K R v μ) x) (K R v μ • y) := by
  have h := intertwines_barTensorSplitLast wt (K R v μ) (appendTensor wt x y)
  simp only [LinearEquiv.coe_coe, appendTensor, LinearEquiv.apply_symm_apply,
    AlgHom.comp_apply, barCoproductAlgHom_apply, barComul_K, pairRep_tmul] at h
  apply (tensorSplitLast wt).injective
  rw [appendTensor, h, appendTensor, LinearEquiv.apply_symm_apply]
  rfl

/-- **The vector of a tensor word is a weight vector** for Webster's coproduct `Δ̄`, of
weight `Σ_j λ_j − Σ ν`. -/
theorem barOrdinaryWord_torus : ∀ {n : ℕ} (w : TensorWord I n) (wt : Fin n → Dom R) (μ : Y),
    ρ̄ wt (K R v μ) (barOrdinaryWord w wt) = v ^ tensorWordWeight wt w μ • barOrdinaryWord w wt
  | _, .empty, wt, μ => by
    change (Algebra.ofId L (Module.End L (TensorSpace wt))) (counit R v (K R v μ)) _ = _
    simp [tensorWordWeight, TensorWord.content]
  | n + 1, .red w, wt, μ => by
    rw [barOrdinaryWord, barTensorRepresentation_K_append, barOrdinaryWord_torus w,
      (IrreducibleModule.hwv_mem_weightSpace (Λ := (wt (Fin.last n)).1)) μ]
    simp only [appendTensor, TensorProduct.smul_tmul_smul, map_smul,
      ← zpow_add₀ (show (RatFunc.X : L) ≠ 0 from RatFunc.X_ne_zero)]
    congr 2
    rw [tensorWordWeight, tensorWordWeight, Fin.sum_univ_castSucc (n := n)]
    simp [TensorWord.content, AddMonoidHom.sub_apply, AddMonoidHom.add_apply]
    abel
  | n, .black w i m, wt, μ => by
    let ρ := ρ̄ wt
    let : Module (LieLean.QuantumGroup R v) (TensorSpace wt) := Module.compHom _ ρ.toRingHom
    let : IsScalarTower L (LieLean.QuantumGroup R v) (TensorSpace wt) := ⟨fun c u x => by
      change ρ (c • u) x = c • ρ u x
      rw [map_smul, LinearMap.smul_apply]⟩
    have hx : barOrdinaryWord w wt ∈ weightSpace R v (TensorSpace wt) (tensorWordWeight wt w) :=
      fun y => barOrdinaryWord_torus w wt y
    have hF : ∀ k : ℕ, ∀ z ∈ weightSpace R v (TensorSpace wt) (tensorWordWeight wt w),
        ρ (F R v i ^ k) z ∈
          weightSpace R v (TensorSpace wt) (tensorWordWeight wt w - k • R.root i) := by
      intro k
      induction k with
      | zero => intro z hz; simpa using hz
      | succ k ih =>
        intro z hz
        rw [pow_succ', map_mul, Module.End.mul_apply]
        have := F_smul_mem_weightSpace (ih z hz) i
        rwa [succ_nsmul, ← sub_sub]
    have he : tensorWordWeight wt (w.black i m) = tensorWordWeight wt w - m • R.root i := by
      simp [tensorWordWeight, TensorWord.content, R.rootSum_add, sub_add_eq_sub_sub]
    rw [barOrdinaryWord, he]
    exact hF m _ hx μ

theorem barOrdinaryWord_appendOrdinaryBlack_snoc {n : ℕ} (wt : Fin n → Dom R)
    (w : TensorWord I n) (s : List I) (i : I) :
    barOrdinaryWord (appendOrdinaryBlack w (s ++ [i])) wt =
      ρ̄ wt (F R v i) (barOrdinaryWord (appendOrdinaryBlack w s) wt) := by
  rw [appendOrdinaryBlack, List.foldl_append]
  change ρ̄ wt (F R v i ^ 1) _ = _
  rw [pow_one]
  rfl

theorem barOrdinaryWord_appendOrdinaryBlack_replicate {n : ℕ} (wt : Fin n → Dom R)
    (w : TensorWord I n) (i : I) (m : ℕ) :
    barOrdinaryWord (appendOrdinaryBlack w (List.replicate m i)) wt =
      ρ̄ wt (F R v i ^ m) (barOrdinaryWord w wt) := by
  induction m with
  | zero => simp [appendOrdinaryBlack]
  | succ m ih =>
    rw [List.replicate_succ', barOrdinaryWord_appendOrdinaryBlack_snoc, ih, pow_succ',
      map_mul, Module.End.mul_apply]

/-- Splitting the black blocks does not change the vector of a tensor word. -/
theorem TensorWord.barOrdinaryWord_unitBlacks : ∀ {n : ℕ} (w : TensorWord I n)
    (wt : Fin n → Dom R), barOrdinaryWord w.unitBlacks wt = barOrdinaryWord w wt
  | _, .empty, _ => rfl
  | n + 1, .red w, wt => by
    rw [TensorWord.unitBlacks, barOrdinaryWord, barOrdinaryWord, w.barOrdinaryWord_unitBlacks]
  | _, .black w i m, wt => by
    rw [TensorWord.unitBlacks, barOrdinaryWord_appendOrdinaryBlack_replicate,
      w.barOrdinaryWord_unitBlacks, barOrdinaryWord]

variable {a : ℕ}

/-- The exponent of a mask: at each black letter `i` sent to the first block, the weight of
the second-block word built so far, evaluated at `k̃_i`. -/
def cutExponent : (b : ℕ) → TensorWord I (a + b) → (Fin (a + b) → Dom R) → List Bool → ℤ
  | 0, _, _, _ => 0
  | b + 1, .red w, wt, bs => cutExponent b w (fun j => wt j.castSucc) bs.dropLast
  | b + 1, .black w i _, wt, bs =>
    if bs.getLast? = some true then cutExponent (b + 1) w wt bs.dropLast
    else cutExponent (b + 1) w wt bs.dropLast +
      tensorWordWeight (fun j => wt (Fin.natAdd a j)) (cutRight (b + 1) w bs.dropLast) (ktilde R i)

/-- The term of a mask in the split of the vector of a word. -/
def cutTerm (b : ℕ) (w : TensorWord I (a + b)) (wt : Fin (a + b) → Dom R) (bs : List Bool) :
    TensorSpace (fun j : Fin a => wt (Fin.castAdd b j)) ⊗[L]
      TensorSpace (fun j : Fin b => wt (Fin.natAdd a j)) :=
  if cutRedsRight b w bs then
    v ^ cutExponent b w wt bs • (barOrdinaryWord (appendOrdinaryBlack (cutPrefix b w)
      (cutLeft b w bs)) _ ⊗ₜ barOrdinaryWord (cutRight b w bs) _)
  else 0


section UnfoldExponent

variable {b : ℕ} (l : List Bool)

omit [DecidableEq I] in
theorem cutExponent_red (w : TensorWord I (a + b)) (wt : Fin (a + (b + 1)) → Dom R) (x : Bool) :
    cutExponent (b + 1) w.red wt (l ++ [x]) = cutExponent b w (fun j => wt j.castSucc) l := by
  rw [cutExponent, List.dropLast_concat]

omit [DecidableEq I] in
theorem cutExponent_black_true (w : TensorWord I (a + (b + 1))) (wt : Fin (a + (b + 1)) → Dom R)
    (i : I) (n : ℕ) :
    cutExponent (b + 1) (w.black i n) wt (l ++ [true]) = cutExponent (b + 1) w wt l := by
  rw [cutExponent, List.getLast?_concat, List.dropLast_concat]
  simp

omit [DecidableEq I] in
theorem cutExponent_black_false (w : TensorWord I (a + (b + 1))) (wt : Fin (a + (b + 1)) → Dom R)
    (i : I) (n : ℕ) :
    cutExponent (b + 1) (w.black i n) wt (l ++ [false]) = cutExponent (b + 1) w wt l +
      tensorWordWeight (fun j => wt (Fin.natAdd a j)) (cutRight (b + 1) w l) (ktilde R i) := by
  rw [cutExponent, List.getLast?_concat, List.dropLast_concat]
  simp

end UnfoldExponent

private theorem cutTerm_red (b : ℕ) (w : TensorWord I (a + b))
    (wt : Fin (a + (b + 1)) → Dom R) (l : List Bool) :
    cutTerm (b + 1) w.red wt (l ++ [false]) + cutTerm (b + 1) w.red wt (l ++ [true]) =
      TensorProduct.map LinearMap.id
          (tensorSplitLast (fun i : Fin (b + 1) ↦ wt (Fin.natAdd a i))).symm.toLinearMap
        (TensorProduct.assoc L _ _ _ (cutTerm b w (fun j => wt j.castSucc) l ⊗ₜ
          IrreducibleModule.hwv R v (wt (Fin.last (a + b))).1)) := by
  unfold cutTerm
  simp only [cutRedsRight_red, cutExponent_red, cutLeft_red, cutRight_red, cutPrefix_red]
  cases cutRedsRight b w l
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero,
      TensorProduct.zero_tmul, map_zero]
  · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [← TensorProduct.smul_tmul', LinearEquiv.map_smul, LinearMap.map_smul,
      TensorProduct.assoc_tmul, TensorProduct.map_tmul]
    rfl

private theorem cutTerm_black (b : ℕ) (w : TensorWord I (a + (b + 1)))
    (wt : Fin (a + (b + 1)) → Dom R) (i : I) (l : List Bool) :
    cutTerm (b + 1) (w.black i 1) wt (l ++ [false]) +
        cutTerm (b + 1) (w.black i 1) wt (l ++ [true]) =
      tensorSplit wt (ρ̄ wt (F R v i) ((tensorSplit wt).symm (cutTerm (b + 1) w wt l))) := by
  unfold cutTerm
  simp only [cutRedsRight_black, cutExponent_black_false, cutExponent_black_true,
    cutLeft_black_false, cutLeft_black_true, cutRight_black_false, cutRight_black_true,
    cutPrefix_black]
  cases cutRedsRight (b + 1) w l
  · simp
  · simp only [↓reduceIte]
    set x := barOrdinaryWord (appendOrdinaryBlack (cutPrefix (b + 1) w) (cutLeft (b + 1) w l))
      (fun j : Fin a => wt (Fin.castAdd (b + 1) j))
    set y := barOrdinaryWord (cutRight (b + 1) w l) (fun j : Fin (b + 1) => wt (Fin.natAdd a j))
    have key := tensorSplit_barTensorRepresentation_F wt i x y
      (barOrdinaryWord_torus (cutRight (b + 1) w l) (fun j : Fin (b + 1) => wt (Fin.natAdd a j)))
    have hx : barOrdinaryWord (appendOrdinaryBlack (cutPrefix (b + 1) w)
        (cutLeft (b + 1) w l ++ [i])) (fun j : Fin a => wt (Fin.castAdd (b + 1) j)) =
        ρ̄ _ (F R v i) x := barOrdinaryWord_appendOrdinaryBlack_snoc _ _ _ _
    have hy : barOrdinaryWord ((cutRight (b + 1) w l).black i 1)
        (fun j : Fin (b + 1) => wt (Fin.natAdd a j)) = ρ̄ _ (F R v i) y := by
      rw [barOrdinaryWord, pow_one]
    rw [hx, hy, LinearEquiv.map_smul, LinearMap.map_smul, LinearEquiv.map_smul, key, smul_add,
      smul_smul, ← zpow_add₀ (show (RatFunc.X : L) ≠ 0 from RatFunc.X_ne_zero)]

/-- **The split of an ordinary tensor word at a cut** (Webster, arXiv:1309.3796v3, §4.7,
(5.10) with `b` red strands in the second block): for a word with one strand per black block,
`tensorSplit (barOrdinaryWord w)` is the sum over the masks of the strands of the second block
of `cutTerm`. -/
theorem tensorSplit_barOrdinaryWord : ∀ (b : ℕ) (w : TensorWord I (a + b)), w.HasUnitBlacks →
    ∀ wt : Fin (a + b) → Dom R,
      tensorSplit wt (barOrdinaryWord w wt) = bitSum (cutSuffix b w).length (cutTerm b w wt)
  | 0, w, _, wt => by
    rw [tensorSplit_zero, cutSuffix, List.length_nil, bitSum_zero, cutTerm]
    simp only [cutRedsRight, ↓reduceIte, cutExponent, zpow_zero, one_smul, cutPrefix, cutLeft]
    rw [cutRight, barOrdinaryWord, tensorWordVector]
    congr 2
    funext i
    exact i.elim0
  | b + 1, .red w, hw, wt => by
    have ih := tensorSplit_barOrdinaryWord b w hw (fun j => wt j.castSucc)
    have hl : (cutSuffix (b + 1) w.red).length = (cutSuffix b w).length + 1 := by
      simp [cutSuffix]
    rw [hl, bitSum_succ, bitSum_congr (fun l => cutTerm_red b w wt l)]
    have hG := LinearMap.congr_fun (tensorSplit_succ_eq (a := a) wt) (barOrdinaryWord w.red wt)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply] at hG
    simp only [LinearEquiv.coe_coe] at hG
    rw [hG, barOrdinaryWord, appendTensor, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    erw [ih]
    unfold bitSum
    simp only [TensorProduct.sum_tmul, map_sum]
    rfl
  | b + 1, .black w i n, hw, wt => by
    obtain ⟨rfl, hw⟩ := hw
    have ih := tensorSplit_barOrdinaryWord (b + 1) w hw wt
    have hl : (cutSuffix (b + 1) (w.black i 1)).length = (cutSuffix (b + 1) w).length + 1 := by
      simp [cutSuffix]
    rw [hl, bitSum_succ, bitSum_congr (fun l => cutTerm_black b w wt i l)]
    let φ : _ →ₗ[L] _ := (tensorSplit wt).toLinearMap ∘ₗ ρ̄ wt (F R v i) ∘ₗ
      (tensorSplit wt).symm.toLinearMap
    have h := (congrArg φ ih).trans (map_bitSum φ _ _)
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    rw [barOrdinaryWord, pow_one]
    exact h

end Vectors

end Categorification.Stendhal.FirstWeight
