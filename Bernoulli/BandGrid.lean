module

public import Bernoulli.SupportNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite discretization of the unknown interval centres
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}

noncomputable def grid (n M : ℕ) :=
  (box ((n+4)*M)).image (fun z : ℤ => (z:ℝ)/M)

theorem grid_card (n M : ℕ) : #(grid n M) ≤ 2*((n+4)*M)+1 := by
  unfold grid
  refine card_image_le.trans ?_
  rw [card_box]

theorem grid_size (n M : ℕ) (hm : M ≤ n) :
    (#(grid n M):ℝ) ≤ ((n:ℝ)+1)^4 := by
  have he := (grid_card n M).trans (show 2*((n+4)*M)+1 ≤ 2*((n+4)*n)+1 by gcongr)
  have h : (#(grid n M):ℝ) ≤ 2*((n+4)*n)+1 := by exact_mod_cast he
  rcases n with _|n
  · simpa using h
  push_cast at *
  linarith only [h,Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]

theorem grid_exists (hm : 0 < M) (ha : |a| ≤ n+2) :
    ∃ b ∈ grid n M, |a-b| ≤ 1/(M:ℝ) := by
  let z := ⌊(M:ℝ)*a⌋
  have hz : (z:ℝ) ≤ M*a := Int.floor_le _
  have ht : M*a < (z:ℝ)+1 := Int.lt_floor_add_one _
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (Nat.cast_nonneg (α := ℝ) M)
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (Nat.cast_nonneg (α := ℝ) M)
  have h0 : |(z:ℝ)| ≤ ((n:ℝ)+4)*M := abs_le.mpr (by constructor <;> linarith)
  have he : z ∈ box ((n+4)*M) := by rw [mem_box]; exact_mod_cast h0
  refine ⟨_,mem_image.mpr ⟨z,he,rfl⟩,?_⟩
  rw [← mul_div_cancel_right₀ a (by positivity : (M:ℝ) ≠ 0),← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (M:ℝ))]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith only [hz,ht]))
    (Nat.cast_nonneg _)

omit [DecidableEq I] in
theorem sum_bound (hx : energy x ≤ 1) : |∑ i, x i| ≤ (Fintype.card I:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (i : I) (_ : i ∈ univ) : |x i| ≤ 1 := by
    have h := (single_le_sum (f := fun i => (x i)^2) (fun i _ => sq_nonneg _) (mem_univ i)).trans hx
    exact abs_le.mpr (by constructor <;> nlinarith)
  simpa using sum_le_sum he

end Bernoulli.Gap
