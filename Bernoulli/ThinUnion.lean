module

public import Bernoulli.ThinSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Union estimates with exponential savings after enumerating small supports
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

open Filter Transfer Bernoulli.Frame

variable {F G : ℕ → ℝ}

theorem poly_small (hk : k ≤ 1000000) (h : Small F)
    (hg : ∀ᶠ n in atTop, G n ≤ ((n:ℝ)+1)^k * F n) : Small G := by
  intro j
  filter_upwards [h (j+1),hg,zone_level] with n he hf w
  refine hf.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  have ht : ((n:ℝ)+1)^k ≤ exp (massScale n) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,massScale]
    have hb : (k:ℝ)*log ((n:ℝ)+1) ≤ 1000000 * band n (level n) 2 :=
      mul_le_mul (by exact_mod_cast hk) (w.band_log (by decide)) (log_nonneg (by simp)) (by norm_num)
    linarith only [hb,w.band_step 1,band_pos n (level n) 2]
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
  rw [← exp_add,Nat.cast_add,Nat.cast_one]
  exact congrArg exp (by ring)

def Cheap (δ q c : ℝ) :=
  ∀ n : ℕ, ∑ U ∈ thin (Fin n) δ, q^#U ≤ exp (c*n)

theorem thin_union {P : (n : ℕ) → Finset (Fin n) → Sample (Fin n) → Prop}
    (hc : 0 < c) (hk : k ≤ 1000000) (hd : Cheap δ q c)
    (he : ∀ᶠ n in atTop, ∀ U ∈ thin (Fin n) δ, prob (P n U) ≤
      ((n:ℝ)+1)^k * q^#U * exp (-(2*c*n))) :
    Small fun n => prob (fun A => ∃ U ∈ thin (Fin n) δ, P n U A) := by
  refine poly_small (F := fun n => exp (-(c*n))) hk
    (Small.of_exp hc (Eventually.of_forall (fun _ => le_rfl))) ?_
  filter_upwards [he] with n h
  refine ((prob_union_le_sum _ _).trans (sum_le_sum h)).trans ?_
  rw [← sum_mul,← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (hd n) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  exact congrArg exp (by ring)

theorem union_finsets {Ω J : Type} [Finite Ω] {P : Ω → Prop} {Q : J → Ω → Prop}
    (s : Finset J) (he : ∀ x, P x → ∃ j ∈ s, Q j x)
    (hp : ∀ j ∈ s, prob (Q j) ≤ p) : prob P ≤ (#s:ℝ)*p :=
  (prob_mono he).trans (prob_union_le _ _ _ hp)

end Bernoulli.Gap
