module

public import Bernoulli.ArcLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding a modular column and evaluating integer relations
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

noncomputable def bin (l : ℕ) (x : ZMod q) : Fin (resolution l) :=
  ⟨⌊(resolution l:ℝ)*lift x⌋₊, by
    have ht : (0:ℝ) < resolution l := Nat.cast_pos.mpr (res_pos _)
    exact (Nat.floor_lt (mul_nonneg ht.le (lift_bounds x).1)).mpr
      ((mul_lt_of_lt_one_right ht (lift_bounds x).2))⟩

noncomputable def label (l : ℕ) (v : Fin n → ZMod q) := fun i => bin l (v i)

theorem bin_le (l : ℕ) (x : ZMod q) :
    |((bin l x).val:ℝ) - (resolution l:ℝ)*lift x| ≤ 1 := by
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) (resolution l)) (lift_bounds x).1)
  unfold bin
  dsimp only
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le

theorem same_bin {x y : ZMod q} (h : bin l x = bin l y) :
    ‖stdAddChar x-stdAddChar y‖ ≤ 16/(resolution l:ℝ) := by
  have hr : (0:ℝ) < resolution l := Nat.cast_pos.mpr (res_pos _)
  have ht := abs_le.mp (bin_le l x)
  rw [h] at ht
  rw [← turn_lift,← turn_lift,turn_dist]
  refine (turn_le _).trans ?_
  rw [le_div_iff₀ hr,mul_assoc,← abs_of_pos hr,← abs_mul]
  suffices hb : |(lift x-lift y)*(resolution l:ℝ)| ≤ 2 by linarith only [hb]
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,(abs_le.mp (bin_le l y)).1,(abs_le.mp (bin_le l y)).2]

noncomputable def evaluation (x : Fin n → ℤ) (v : Fin n → ZMod q) :=
  ∑ i, (x i:ℝ) * lift (v i)

theorem turn_eval (x : Fin n → ℤ) (v : Fin n → ZMod q) :
    turn (evaluation x v) = stdAddChar (pairing v x) := by
  let z := ∑ i, x i * ((v i).val:ℤ)
  have hz : (z:ZMod q) = pairing v x := by
    simp only [z,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      pairing_eq,Profile.reduceVec,dotProduct]
  have he : evaluation x v = (z:ℝ)/q := by
    simp [z,evaluation,lift,sum_div,mul_div_assoc]
  rw [← hz,stdAddChar_coe,he,turn]
  push_cast
  congr 1
  ring

end Bernoulli.Cube
