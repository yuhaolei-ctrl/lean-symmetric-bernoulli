module

public import Bernoulli.RoundArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small integer data for each rounded equation
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

def linVal (x : Fin n → ℤ) (c : Fin n → Fin (resolution l)) : ℤ :=
  ∑ j, x j * ((c j).val:ℤ)

def allowance (n : ℕ) := n * radius n + 1

variable {x : Fin n → ℤ}

theorem estimate_sum (hx : ∀ j, |x j| ≤ (radius n:ℤ)) (a : Fin n → ℝ)
    (ha : ∀ j, |a j| ≤ 1) : |∑ j, (x j:ℝ)*a j| ≤ (n:ℝ)*radius n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (j) (_ : j ∈ univ) : |(x j:ℝ)*a j| ≤ radius n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ha j)).trans (by exact_mod_cast hx j)
  simpa using sum_le_sum hb

theorem eval_bound (hx : ∀ j, |x j| ≤ (radius n:ℤ)) (v : Fin n → ZMod q) :
    |round (evaluation x v)| ≤ (allowance n:ℤ) := by
  have he : |evaluation x v| ≤ (n:ℝ)*radius n := estimate_sum hx (fun j => lift (v j))
    fun j => by rw [abs_of_nonneg (lift_bounds _).1]; exact (lift_bounds _).2.le
  have ht := abs_sub_round (evaluation x v)
  have hr : |(round (evaluation x v):ℝ)| ≤ (n:ℝ)*radius n+1 := by
    rw [abs_le] at he ht ⊢
    constructor <;> linarith
  unfold allowance
  exact_mod_cast hr

theorem round_bound (hx : ∀ j, |x j| ≤ (radius n:ℤ)) (v : Fin n → ZMod q) (l : ℕ) :
    |(linVal x (label l v):ℝ) - (resolution l:ℝ)*evaluation x v| ≤ (n:ℝ)*radius n := by
  rw [linVal,Int.cast_sum,evaluation,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq ?_)
    (estimate_sum hx (fun j => ((bin l (v j)).val:ℝ) - (resolution l:ℝ)*lift (v j))
      (fun j => bin_le _ _))
  congr 1
  apply sum_congr rfl
  intro i _
  unfold label
  push_cast
  ring

theorem record_bound (hx : ∀ j, |x j| ≤ (radius n:ℤ))
    (h : ‖1-stdAddChar (pairing v x)‖ ≤ 1/(resolution l:ℝ)) :
    |linVal x (label l v) - (resolution l:ℤ)*round (evaluation x v)| ≤ (allowance n:ℤ) := by
  rw [← turn_eval] at h
  have hr := (turn_lo _).trans h
  have hp : (0:ℝ)<resolution l := Nat.cast_pos.mpr (res_pos _)
  rw [le_div_iff₀ hp] at hr
  have ht : |(resolution l:ℝ)*(evaluation x v - round (evaluation x v))| ≤ 1 := by
    rw [abs_mul,abs_of_pos hp,mul_comm]
    exact hr
  have hs := round_bound hx v l
  have he : |(linVal x (label l v):ℝ) - (resolution l:ℝ)*round (evaluation x v)| ≤
      (n:ℝ)*radius n+1 := by
    rw [abs_le] at hs ht ⊢
    constructor <;> linarith
  unfold allowance
  exact_mod_cast he

def reports (n l : ℕ) : Finset ℤ :=
  ((box (allowance n)) ×ˢ box (allowance n)).image fun p => (resolution l:ℤ)*p.1+p.2

theorem reported (hf : Frame U (rows U)) (h : Narrow U l v) (i : Fin (tested n)) :
    linVal (rows U i) (label l v) ∈ reports n l := by
  refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨mem_box.mpr (eval_bound (hf.2.1 i) v),
    mem_box.mpr (record_bound (hf.2.1 i) (h i))⟩,?_⟩
  let t := (resolution l:ℤ) * round (evaluation (rows U i) v)
  change t + (linVal (rows U i) (label l v) - t) = _
  ring

end Bernoulli.Cube
