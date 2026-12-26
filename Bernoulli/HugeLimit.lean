module

public import Bernoulli.SecondShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closing the large-count tail by three two-coordinate extensions
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

variable {B : Sample (Fin n)}

theorem closed_cost (w : Range n l u) (ws : Cube.Scale n l u) {a : ℝ}
    (ha : a ≤ 0.5) (hp : prob (Huge (n := n)) ≤ exp (-(a*n))) :
    prob (Closed (m := n)) ≤ exp (-(a+0.26)*((n+2:ℕ):ℝ)) := by
  refine (closed_bound n).trans ((mul_le_mul_of_nonneg_left (second_share w ws ha hp)
    (by positivity)).trans ?_)
  have ht : log ((n:ℝ)+2) ≤ l+1 := by
    have he : (n:ℝ)+2 ≤ ((n:ℝ)+1)*exp 1 := by
      linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1)
        (show 0 ≤ (n:ℝ)+1 by positivity),Nat.cast_nonneg (α := ℝ) n]
    refine (log_le_log (by positivity) he).trans ?_
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp]
    exact add_le_add_left w.window.log_upper _
  have hl := (Size.root_cost w.window).trans
    ((le_self_pow₀ (Size.root_one w.window) (by decide : (19:ℕ) ≠ 0)).trans (Size.root_low w.window))
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_pow]
  push_cast
  linarith only [ht,hl,ha,big_n w.window]

def Tail (a : ℝ) := ∀ᶠ n : ℕ in atTop, prob (Huge (n := n)) ≤ exp (-(a*n))

theorem improve {a b : ℝ} (h : Tail a) (ha : a ≤ 0.5) (hb : b ≤ a+0.25) (hb' : b ≤ 0.6) :
    Tail b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (range_eventual.and (Cube.scale_eventual.and h))
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  have w := (hN (m+2) (by omega)).1
  obtain ⟨wm,ws,hp⟩ := hN m (by omega)
  have hh := closed_cost wm ws ha hp
  rw [← neg_mul]
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans ((add_le_add (open_bound w) hh).trans
    (exp_merge w.n100 (by linarith only [hb']) (by linarith only [hb]))))
  intro B ht
  by_cases hm : HasMinor B
  · exact Or.inl ⟨ht,hm⟩
  exact Or.inr ⟨ht.invertible,hm⟩

theorem huge_tail : Tail 0.60 := by
  have h0 : Tail 0 := by
    filter_upwards with n
    simpa using prob_le_one (Huge (n := n))
  have h1 := improve (b := 0.25) h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := improve (b := 0.50) h1 (by norm_num) (by norm_num) (by norm_num)
  exact improve h2 (by norm_num) (by norm_num) (by norm_num)

end Edge

end Bernoulli.Profile
