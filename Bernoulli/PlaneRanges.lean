module

public import Bernoulli.PlaneLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial bounds on the successive changes to a self-pairing
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}

theorem Budget.scale (h : Budget n K) : 2 ≤ (n:ℝ)+1 := by linarith only [h.large,h.small]

theorem Budget.grow (h : Budget n K) (i j : ℕ) (hij : i < j) :
    2*((n:ℝ)+1)^i ≤ ((n:ℝ)+1)^j := by
  refine le_trans ?_ (pow_le_pow_right₀ (by simp : 1 ≤ (n:ℝ)+1) (show i+1 ≤ j from hij))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right h.scale (by positivity)

theorem Budget.width (h : Budget n K) :
    2*K^2*n ≤ (Reverse.radius n:ℝ) := by
  have ht : K^2 * n ≤ ((n:ℝ)+1)^3 := by
    rw [pow_succ ((n:ℝ)+1) 2]
    exact mul_le_mul (pow_le_pow_left₀ h.pos.le (by linarith only [h.small]) _)
      (by linarith) (by positivity) (by positivity)
  rw [Reverse.radius,Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans (h.grow _ _ (by decide))

theorem Budget.short (h : Budget n K) : K*n ≤ (n:ℝ)^2 := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right h.small (by positivity)

theorem Clique.label_bound (h : Clique X K S F) (hs : Sound X) (hk : Budget n K)
    (hp : P ∈ F) (hq : Q ∈ F) : |label X P Q| ≤ (Reverse.radius n:ℤ) := by
  rw [← Int.cast_le (R := ℝ),Int.cast_natCast,Int.cast_abs,
    (h.node _ hp).toValid.cast_label (h.node _ hq).toValid hs]
  exact (h.bound hk hp hq).trans hk.width

theorem Clique.normal (h : Clique X K S F) (hp : P ∈ F) : remnant X P P ≠ 0 := by
  intro he
  have hl := (h.node _ hp).lower
  rw [he,abs_zero,zero_mul] at hl
  exact h.positive.not_ge hl

theorem Clique.rem_bound (h : Clique X K S F) (hk : Budget n K) (hp : P ∈ F) (hq : Q ∈ F) :
    |remnant X P Q| ≤ ((n:ℝ)+1)^104 := by
  have hl := hk.pos
  refine (h.close _ hp _ hq).trans ((mul_le_mul_of_nonneg_left h.upper hl.le).trans ?_)
  refine le_trans ?_ (pow_le_pow_right₀ (by simp : 1 ≤ (n:ℝ)+1) (by decide : 3 ≤ 104))
  rw [show ((n:ℝ)+1)^3 = ((n:ℝ)+1)*(((n:ℝ)+1)*((n:ℝ)+1)) by ring]
  have he : K ≤ (n:ℝ)+1 := by linarith only [hk.small]
  exact mul_le_mul he (mul_le_mul he (by linarith) (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem Clique.correction (h : Clique X K S F) (hk : Budget n K) (hp : P ∈ F) (hq : Q ∈ F) :
    |remnant X P Q * remnant X P Q / remnant X P P| ≤ ((n:ℝ)+1)^104 := by
  have h0 := hk.pos
  have ht := h.positive
  rw [abs_div,abs_mul,div_le_iff₀ (abs_pos.mpr (h.normal hp))]
  refine (mul_self_le_mul_self (abs_nonneg _) (h.close _ hp _ hq)).trans ?_
  have hh : K^2 * S ≤ ((n:ℝ)+1)^4 := by
    rw [show ((n:ℝ)+1)^4 = ((n:ℝ)+1)^2*((n:ℝ)+1)^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ h0.le (by linarith only [hk.small]) _)
      ((h.upper.trans hk.short).trans (pow_le_pow_left₀ (by positivity) (by linarith) _))
      ht.le (by positivity)
  refine le_trans (le_of_eq (show K*S*(K*S) = K^2*S*S by ring)) ?_
  refine (mul_le_mul hh (h.node _ hp).lower ht.le (by positivity)).trans_eq ?_
  rw [mul_left_comm,← pow_add,mul_comm]

end Bernoulli.Plane
