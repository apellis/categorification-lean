/-
Copyright (c) 2026 Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.TwoRep.SumInvPointwise

/-!
# Components of pointwise explicit inverses

For Rouquier's invertibility conditions (Brundan, arXiv:1501.00350v1, (1.8), (1.9)) recorded by
explicit inverse components (`SumInvTo`, `SumInvFrom`), the components of `SumInvTo.ofApp`,
`SumInvFrom.ofApp` at an object are those of the given inverse there, and `congr` keeps the
components:

* `SumInvTo.ofApp_g'_app`, `SumInvFrom.ofApp_f'_app`;
* `SumInvTo.congr_g'`, `SumInvFrom.congr_f'`.
-/

namespace Categorification.TwoRep

open CategoryTheory

section Congr

variable {D : Type*} [Category D] [Preadditive D] {X Y Z : D}

/-- `SumInvTo.congr` keeps the components `g'`. -/
theorem SumInvTo.congr_g' {f f₂ : X ⟶ Y} {g g₂ : ℕ → (X ⟶ Z)} {n n₂ : ℕ}
    (I : SumInvTo f g n) (hf : f = f₂) (hg : g = g₂) (hn : n = n₂) :
    (I.congr hf hg hn).g' = I.g' :=
  rfl

/-- `SumInvFrom.congr` keeps the component `f'`. -/
theorem SumInvFrom.congr_f' {f f₂ : Y ⟶ X} {g g₂ : ℕ → (Z ⟶ X)} {n n₂ : ℕ}
    (I : SumInvFrom f g n) (hf : f = f₂) (hg : g = g₂) (hn : n = n₂) :
    (I.congr hf hg hn).f' = I.f' :=
  rfl

end Congr

section App

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒟] {F G H : 𝒞 ⥤ 𝒟} {n : ℕ}

/-- The components of `SumInvTo.ofApp` at an object are those of the given inverse. -/
theorem SumInvTo.ofApp_g'_app {f : F ⟶ G} {g : ℕ → (F ⟶ H)}
    (S : ∀ M, SumInvTo (f.app M) (fun m => (g m).app M) n) {m : ℕ} (hm : m < n) (M : 𝒞) :
    ((SumInvTo.ofApp S).g' m).app M = (S M).g' m :=
  ite_eq_left_of_eq_true _ _ (eq_true hm)

/-- The component of `SumInvFrom.ofApp` at an object is that of the given inverse. -/
theorem SumInvFrom.ofApp_f'_app {f : F ⟶ G} {g : ℕ → (H ⟶ G)}
    (S : ∀ M, SumInvFrom (f.app M) (fun m => (g m).app M) n) (M : 𝒞) :
    (SumInvFrom.ofApp S).f'.app M = (S M).f' :=
  rfl

end App

end Categorification.TwoRep
