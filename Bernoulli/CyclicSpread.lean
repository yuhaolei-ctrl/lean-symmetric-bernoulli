module

public import Bernoulli.CrossLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoupling on either half of the coordinates
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Matrix Parity

variable {n l u q : ℕ} [NeZero q] {A : Sample (Fin n)} {z : ℝ}
  {v : Fin n → ZMod q} {S : Finset (Fin n)}

def Distributed (q : ℕ) (z : ℝ) (A : Sample (Fin n)) :=
  ∀ v ∈ nullGroup q A, z ≤ log (addOrderOf v) →
    ∀ a, atom (walk v univ) a ≤ exp (-0.69*n)

theorem slice_cost (w : Window n l u) {k : ℕ} (hk : 2*k ≤ n+1) :
    (2:ℝ)^k * exp (-0.69*n) ≤ exp (-0.34*n) := by
  have hh : 2*(k:ℝ) ≤ n+1 := by exact_mod_cast hk
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_pow]
  linarith only [hh,big_n w,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]

omit [NeZero q] in
theorem fixed_large (w : Window n l u) (h : Distributed q z A)
    (hv : v ∈ nullGroup q A) (hd : z ≤ log (addOrderOf v))
    (hs : 2*#S ≤ n+1) (x : S → Bool) (b : ZMod q) :
    prob (fun y : RestBits S => walk v univ (joinBits S (y,x)) = b) ≤ exp (-0.34*n) := by
  have hu : (Nat.card (S → Bool) : ℝ) = 2^#S := by simp [Nat.card_eq_fintype_card]
  refine (prob_slice (fun y a => walk v univ (joinBits S (y,a)) = b) x).trans ?_
  rw [hu,prob_equiv (joinBits S) (Q := fun t => walk v univ t = b) (fun _ => Iff.rfl)]
  exact (mul_le_mul_of_nonneg_left (h v hv hd b) (by positivity)).trans (slice_cost w hs)

omit [NeZero q] in
theorem fixed_small (w : Window n l u) (h : Distributed q z A)
    (hv : v ∈ nullGroup q A) (hd : z ≤ log (addOrderOf v))
    (hs : 2*(n - #S) ≤ n+1) (b : ZMod q) :
    prob (fun y : S → Bool => walk v univ (base S y) = b) ≤ exp (-0.34*n) := by
  have hu : (Nat.card (RestBits S):ℝ) = 2^(n - #S) := by
    simp [RestBits,Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun i => i ∈ S)]
  refine (prob_slice (fun y x => walk v univ (joinBits S (x,y)) = b) (fun _ => false)).trans ?_
  rw [hu,prob_swap (fun y x => walk v univ (joinBits S (x,y)) = b),
    prob_equiv (joinBits S) (Q := fun t => walk v univ t = b) (fun _ => Iff.rfl)]
  exact (mul_le_mul_of_nonneg_left (h v hv hd b) (by positivity)).trans (slice_cost w hs)

def simultaneous (A : Sample (Fin n)) {S : Finset (Fin n)} (a b : S → Bool) :=
  fun x : RestBits S => Branch A (joinBits S (x,a)) ∧ Branch A (joinBits S (x,b))

omit [NeZero q] in
theorem linked_bound (w : Window n l u) (h : Distributed q z A)
    (hv : v ∈ nullGroup q A) (hd : z ≤ log (addOrderOf v))
    (hs : 2*#S ≤ n+1) {a b : S → Bool}
    (hh : Links A v ((2:ℤ) • (intCol (base S a) - intCol (base S b)))) :
    prob (simultaneous A a b) ≤ exp (-0.34*n) := by
  by_cases hp : ∃ x, simultaneous A a b x
  · obtain ⟨y,ha,hb⟩ := hp
    refine le_trans (prob_mono ?_) (fixed_large w h hv hd hs a
      (walk v univ (joinBits S (y,a))))
    intro x hx
    rw [← word_dot,← word_dot]
    exact twice_word ha.1 hh hx.1 hx.2 ha hb
  · rw [prob_of_empty (not_exists.mp hp)]
    exact (exp_pos _).le

end Bernoulli.Profile
