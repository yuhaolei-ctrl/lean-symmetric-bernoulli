module

public import Bernoulli.EdgeTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large column counts force a large noncyclic profile
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

variable {B : Sample (Fin n)}

def Huge (B : Sample (Fin n)) := length n start < log (branchCount B)

theorem Huge.invertible (h : Huge B) : ¬BitSingular B :=
  invertible_of_branches ((length_nonneg _ _).trans_lt h)

set_option exponentiation.threshold 400 in
theorem room : 10^25 * (start:ℝ)^16 ≤ boost := by
  rw [boost_real,start]
  norm_num

theorem Range.tall (w : Range n l u) : 2*(n:ℝ) ≤ length n start * 2^u := by
  have ht : (u:ℝ) ≤ 2^u := by exact_mod_cast (Nat.lt_two_pow_self (n := u)).le
  have he : 2*(start:ℝ)^16 ≤ 2^u := by
    linarith only [room,Nat.cast_le (α := ℝ) |>.mpr w.boost_le,ht,
      show 0 ≤ (start:ℝ)^16 by positivity]
  linarith only [product_length start_pos n,mul_le_mul_of_nonneg_right he (length_nonneg n start)]

theorem huge_W (w : Range n l u) (h : Huge B) (he : ¬BranchExcess l u B) :
    10*(n:ℝ)*l ≤ boost * W (nullGroup (full n) B) 1 := by
  obtain ⟨v,hv⟩ := cyclic_price h.invertible (covers h.invertible)
  have hg := w.tall.trans (mul_le_mul_of_nonneg_right (le_of_lt h) (by positivity))
  have hx : (l:ℝ)*log (branchCount B) < 1600000000000000000 * logIndex B v :=
    not_le.mp (fun ht => he ⟨h.invertible,v,hg,ht⟩)
  have h0 := W_nonneg (nullGroup (full n) B) 1
  have hs : (l:ℝ)*length n start ≤ 1600000000000000000 * W (nullGroup (full n) B) 1 := by
    linarith only [hv,hx,mul_le_mul_of_nonneg_left (le_of_lt h) (Nat.cast_nonneg (α := ℝ) l)]
  linarith only [mul_le_mul_of_nonneg_right room h0,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (start:ℝ)^16 by positivity),
    mul_le_mul_of_nonneg_left h0 (show 0 ≤ (start:ℝ)^16 by positivity),
    congrArg (fun z => z * (l:ℝ)) (product_length start_pos n)]

theorem huge_reach (w : Range n l u) (h : Huge B) (he : ¬BranchExcess l u B) :
    Reaches (full n) l 0 B := by
  change 2*(n:ℝ)*l ≤ boost * W _ 1
  linarith only [huge_W w h he,show 0 ≤ (n:ℝ)*l by positivity]

theorem growth {G : Type} [AddCommGroup G] [Finite G] (K : AddSubgroup G) :
    W K 1 ≤ W K (high+1) + high*log (pivot K 1) := by
  have he := lower K (high+1) (pivot_best K 1).pos
  unfold W score at *
  push_cast at *
  linarith only [he]

end Edge

end Bernoulli.Profile
