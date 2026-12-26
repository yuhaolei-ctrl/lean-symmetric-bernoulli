module

public import Bernoulli.PivotColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A symmetric table controlling inverse entries at every regular deletion
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}

noncomputable def link (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :=
  col A u k i j / u j

noncomputable def edge (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :=
  link A u k i i

theorem link_diag (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :
    link A u k i i = edge A u k i := rfl

theorem edge_self (A : Sample (Pos n)) (u : Full n) (k : Pos n) : edge A u k k = 0 := by
  rw [edge,link,col_zero,zero_div]

theorem col_value (hj : u j ≠ 0) (A : Sample (Pos n)) (k i : Pos n) :
    col A u k i j = link A u k i j * u j := (div_mul_cancel₀ _ hj).symm

theorem dot_sym (A : Sample (Pos n)) (x y : Full n) :
    x ⬝ᵥ bits A *ᵥ y = y ⬝ᵥ bits A *ᵥ x := by
  rw [dotProduct_mulVec,← mulVec_transpose,bits_symmetric,dotProduct_comm]

theorem Data.link_symm (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    link A u k i j = link A u k j i := by
  have h := dot_sym A (col A u k i) (col A u k j)
  rw [H.image hk hj,H.image hk hi,dotProduct_sub,dotProduct_sub,
    dot_spike,dot_spike,dot_spike,dot_spike,col_zero,col_zero,zero_div,sub_zero,sub_zero] at h
  exact h

theorem Data.reverse (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) :
    col A u i k = edge A u k i • u - col A u k i := by
  refine H.col_unique hi (col_zero _ _ _ _) ?_ ?_
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,edge,link,div_mul_cancel₀ _ hi,sub_self]
  rw [mulVec_sub,mulVec_smul,mem_nullSpace.mp H.kernel,smul_zero,
    H.image hk hi,H.image hi hk,zero_sub,neg_sub]

theorem Data.edge_symm (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) :
    edge A u i k = edge A u k i := by
  change col A u i k k / u k = _
  rw [H.reverse hk hi,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,col_zero,sub_zero,
    mul_div_cancel_right₀ _ hk]

theorem Data.rebase (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    col A u i j = col A u k j - col A u k i + (edge A u k i - link A u k i j) • u := by
  refine H.col_unique hi (col_zero _ _ _ _) ?_ ?_
  · rw [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      col_value hi A k j,H.link_symm hk hj hi,col_value hi A k i,link_diag]
    ring
  rw [mulVec_add,mulVec_sub,mulVec_smul,mem_nullSpace.mp H.kernel,smul_zero,add_zero,
    H.image hk hj,H.image hk hi,H.image hi hj,sub_sub_sub_cancel_right]

theorem Data.edge_eq (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    edge A u i j = edge A u k i + edge A u k j - 2 * link A u k i j := by
  change col A u i j j / u j = _
  rw [H.rebase hk hi hj,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    col_value hj A k j,link_diag,col_value hj A k i,div_eq_iff hj]
  ring

end Bernoulli.Pole
