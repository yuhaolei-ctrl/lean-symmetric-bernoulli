module

public import Bernoulli.TargetCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform small-ball estimate with a simultaneous congruence
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s n m l u : ℕ}

def mesh (l u : ℕ) := 2 ^ (precision l u - u)

structure Range (n l u m : ℕ) : Prop where
  window : Window n l u
  small : m * 2^(3*u) ≤ n
  lo : l ≤ m

namespace Range
variable (w : Range n l u m)
include w

theorem pos : 0 < n := by have := w.window.large; exact lt_of_lt_of_le (by positivity) this

theorem pm : 0 < m := by have := w.window.small; have := w.window.linear; have := w.lo; omega

theorem hi : n ≤ 2^m := w.window.hi.le.trans (Nat.pow_le_pow_right (by decide) w.lo)

theorem width : n ≤ mesh l u ^ 2 * 2^(12*u) := by
  have := w.window.linear
  refine (above w.window).trans ?_
  rw [mesh,← pow_add,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold precision
  omega

theorem cost :
    (mesh l u:ℝ)*4096 * (512/2^precision l u) ≤ (1/2)^60 := by
  have := w.window.small
  have := w.window.linear
  rw [mesh,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    _root_.one_div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [show (4096:ℝ) = 2^12 by norm_num,show (512:ℝ) = 2^9 by norm_num,
    ← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold precision
  omega

end Range

def Eligible (u m : ℕ) (v : I → ℤ) :=
  (∀ i, |v i| ≤ ((2^m:ℕ):ℤ)) ∧ Outside (Fintype.card I / 2^u) v

theorem dense_inputs (w : Range (Fintype.card I) l u m) (hq : 0 < q)
    (P : (I → ℤ) → Sample I → Prop)
    (hd : ∀ v A B, P v A → P v B → ∀ i, (q:ℤ) ∣ (intBits A *ᵥ v) i - (intBits B *ᵥ v) i)
    (hc : ∀ v A B, P v A → P v B → energy (bits A *ᵥ realVec v - bits B *ᵥ realVec v) ≤
      ((q * mesh l u:ℕ):ℝ)^2 * (10 * Fintype.card I)) :
    prob (fun A => ∃ v, Eligible u m v ∧ P v A) ≤ (1/2:ℝ)^(60*Fintype.card I) := by
  classical
  let V := (Fintype.piFinset (fun _ : I => box (2^m))).filter
    (Outside (Fintype.card I / 2^u))
  have hv (v : I → ℤ) : v ∈ V ↔ Eligible u m v := by
    simp only [V,mem_filter,Fintype.mem_piFinset,mem_box,Eligible]
  choose z hz using fun v => many_targets hq (by unfold mesh; positivity : 0 < mesh l u)
    v (P v) (hd v) (fun A B ha hb => by rw [real_app,real_app]; exact hc _ A B ha hb)
  refine (prob_mono ?_).trans ((prob_union_le_sum V P).trans
    ((sum_le_sum (fun v _ => hz v)).trans ?_))
  · rintro A ⟨v,ha,hb⟩
    exact ⟨v,(hv v).mpr ha,hb⟩
  rw [← mul_sum]
  have h := refined_sum w.window w.pm w.small w.hi V z
    (fun v h => ((hv v).mp h).1) (fun v h => ((hv v).mp h).2)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← mul_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) w.cost _

end Bernoulli.Arc
