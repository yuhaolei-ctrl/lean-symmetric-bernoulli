module

public import Bernoulli.TracedStop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two exponential tail estimates for the kernel profile
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

theorem moment_bound (w : Range n l u) (q : ℕ) [NeZero q] (b : Bool) :
    moment b q n l (n-1) (offset b) ≤ exp ((n:ℝ)/100) := by
  let m := n - (steps l+1)
  have hs := w.short
  have ht := w.offset_short b
  have he : m+steps l+1 = n := by unfold m; omega
  refine (moment_path q w b he (by omega)).trans ?_
  have hi := initial_moment (m := m) (j := offset b + steps l) w
    (by omega) (by omega) (by omega) (by omega) b q
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  exact w.budget

def Reaches (q : ℕ) [NeZero q] (l j : ℕ) (B : Sample (Fin n)) :=
  2*(n:ℝ)*l ≤ boost * W (nullGroup q B) (j+1)

def HasMinor : {n : ℕ} → Sample (Fin n) → Prop
  | 0, _ => False
  | _+1, C => OpenMinor C

theorem profile_bound (w : Range n l u) (q : ℕ) [NeZero q] (b : Bool) :
    prob (fun B : Sample (Fin n) => ¬BitSingular B ∧ (b = false → HasMinor B) ∧
      Reaches q l (offset b) B) ≤ exp ((0.01-ceiling b)*n) := by
  cases n with
  | zero => have := w.short; omega
  | succ n =>
    let P := fun C : Sample (Fin (n+1)) => ¬BitSingular C ∧ (b = false → HasMinor C) ∧
      Reaches q l (offset b) C
    have he := moment_bound w q b
    rw [Nat.add_sub_cancel] at he
    let a := exp (ceiling b * ((n+1:ℕ):ℝ))
    have ht (C) (h : P C) : a ≤ value b q (n+1) l (offset b) C := by
      obtain ⟨ha,hm,hb⟩ := h
      have hc : Tracked (offset b) C := by
        cases b
        · exact Or.inl (hm rfl)
        exact Or.inr ⟨by change 0 < boost^16+2; omega,ha⟩
      have hl : (0:ℝ) < l := by linarith only [Size.positive w.window]
      rw [value,ite_eq_left hc,pay]
      apply exp_le_exp.mpr
      apply le_min _ le_rfl
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      unfold Reaches at hb
      linarith only [hb,mul_le_mul_of_nonneg_right (ceiling_bounds b).2
        (show 0 ≤ ((n+1:ℕ):ℝ)*l by positivity)]
    refine le_of_mul_le_mul_left ?_ (show 0 < a from exp_pos _)
    refine (prob_markov P _ (fun C => zero_le_one.trans (value_one _ _ _ _ _ C)) a ht).trans
      (he.trans ?_)
    unfold a
    rw [← exp_add,exp_le_exp]
    exact le_of_eq (by ring)

theorem first_tail (w : Range n l u) (q : ℕ) [NeZero q] :
    prob (fun B : Sample (Fin n) => ¬BitSingular B ∧ HasMinor B ∧ Reaches q l 0 B) ≤
      exp (-0.62*n) := by
  simpa [offset,ceiling,show (0.01:ℝ)-0.63 = -0.62 by norm_num] using profile_bound w q false

theorem high_tail (w : Range n l u) (q : ℕ) [NeZero q] :
    prob (fun B : Sample (Fin n) => ¬BitSingular B ∧ Reaches q l high B) ≤ exp (-0.99*n) := by
  simpa [offset,ceiling,show (0.01:ℝ)-1 = -0.99 by norm_num] using profile_bound w q true

end Edge

end Bernoulli.Profile
