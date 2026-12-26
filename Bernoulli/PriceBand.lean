module

public import Bernoulli.RootWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibration of the inverse atom test
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}

def start : ℕ := 10^20
def depth (t : ℕ) := 10^34 * t^4
noncomputable def length (n t : ℕ) : ℝ := n / (t:ℝ)^16
noncomputable def slack (n t : ℕ) : ℝ := length n t / (t:ℝ)^3
noncomputable def tariff (u t : ℕ) : ℝ := min (t:ℝ) (10*u)
noncomputable def price (n u t : ℕ) := 10^30 * tariff u t * length n t

theorem start_pos : 0 < start := by decide

theorem start_le (w : Window n l u) : start ≤ root l := by
  have h : (10^20:ℝ) ≤ root l := by linarith only [Size.root_floor w]
  exact_mod_cast h

theorem depth_pos (ht : start ≤ t) : 16 ≤ depth t :=
  le_trans (by decide : 16 ≤ 10^34) (Nat.le_mul_of_pos_right _ (pow_pos (start_pos.trans_le ht) _))

theorem length_nonneg (n t : ℕ) : 0 ≤ length n t := by unfold length; positivity

theorem product_length (ht : 0 < t) (n : ℕ) : (t:ℝ)^16 * length n t = n := by
  rw [length,mul_div_cancel₀ _ (by positivity)]

theorem length_anti (n : ℕ) {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    length n b ≤ length n a :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _)

theorem length_step (ht : 0 < t) (n : ℕ) :
    length n t ≤ 65536 * length n (t+1) := by
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hh : ((t:ℝ)+1)^16 ≤ (2*(t:ℝ))^16 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at hh
  rw [length,length,Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

structure Band (n l u t : ℕ) : Prop where
  window : Window n l u
  lo : start ≤ t
  hi : t ≤ root l

namespace Band

variable (h : Band n l u t)
include h

theorem big : (10^20:ℝ) ≤ t := by exact_mod_cast h.lo

theorem pos : 0 < t := start_pos.trans_le h.lo

theorem one : (1:ℝ) ≤ t := by linarith only [h.big]

theorem tariff_one : 1 ≤ tariff u t :=
  le_min h.one (by linarith only [h.window.u_real])

theorem room : 10^15 * (l:ℝ) ≤ 2 * slack n t := by
  have ht := h.pos
  have ha := Size.root_cost h.window
  have hn := Size.root_power h.window
  rw [slack,length,div_div,← pow_add]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (root l:ℝ)*(root l:ℝ)^19 := mul_le_mul ha
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h.hi) _) (by positivity)
      (by positivity)
    _ = (root l:ℝ)^20 := by ring
    _ ≤ _ := hn

theorem slack_big : 1000 ≤ slack n t := by
  linarith only [h.room, Size.positive h.window]

theorem slack_small : 10^30 * slack n t ≤ length n t := by
  have ht := h.pos
  have hp := pow_le_pow_left₀ (by norm_num) h.big 3
  rw [slack,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp]) (length_nonneg _ _)

theorem t_slack : 10^20 * t * slack n t ≤ length n t := by
  have ht := h.pos
  have hp := pow_le_pow_left₀ (by norm_num) h.big 2
  rw [slack,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg _ _)
  nlinarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) t),Nat.cast_nonneg (α := ℝ) t]

theorem long : 10^20 * (l:ℝ) ≤ length n t := by
  linarith only [h.room,h.slack_small, Nat.cast_nonneg (α := ℝ) l]

theorem t3 : (t:ℝ)^3 * slack n t = length n t := by
  have := h.pos
  rw [slack,mul_div_cancel₀ _ (by positivity)]

omit h in
theorem price_bound (n u t : ℕ) : price n u t ≤ 10^30 * t * length n t :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    (length_nonneg _ _)

theorem price_l : 10^10 * price n u t ≤ (l:ℝ)*length n t := by
  have hs : 10^41*(u:ℝ) ≤ l := by linarith only [Size.largel h.window,h.window.u_real]
  rw [price,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (length_nonneg _ _)
  linarith only [hs,show tariff u t ≤ 10*(u:ℝ) from min_le_right _ _]

theorem price_pos : 0 ≤ price n u t :=
  mul_nonneg (mul_nonneg (by positivity) (le_trans (by norm_num) h.tariff_one))
    (length_nonneg _ _)

end Band

end Bernoulli.Profile
