module

public import Bernoulli.TerminalCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of the two reverse costs from the terminal exception
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open ZoneBounds
variable {i j : ℕ}
set_option exponentiation.threshold 3000
variable [Fintype J] [DecidableEq J] {L : Set (I → ℝ)} {C : Mat I} {p P M : ℕ}
variable {Λ : Type} [Fintype Λ] {X : Ω → Mat I} {Y : Λ → Mat J}
variable {F G : ℝ} {R : Ω → Prop}
variable {v' l' t' u' : ℕ}

theorem band_compare {k : ℕ} (hn : n ≤ k) (ht : j*u' ≤ i*u) :
    band n u i ≤ band k u' j := by
  unfold band Profile.floorCost
  exact div_le_div₀ (by positivity) (Nat.cast_le.mpr hn)
    (by positivity) (pow_le_pow_right₀ (by norm_num) ht)

theorem rate_change {k : ℕ} (w : Zone k l' u') (hn : n ≤ k) (hu : 37*u' ≤ u) :
    exp (-band k u' 36) ≤ exp (-(5*band n u 1)) := by
  have hi : band n u 1 ≤ band k u' 37 := band_compare hn (by omega)
  rw [exp_le_exp,neg_le_neg_iff]
  linarith only [hi,w.band_step 36,band_pos k u' 37]

structure Tower (n l u v t : ℕ) : Prop where
  first : Zone n l u
  next : Zone n l v
  last : Zone (n+1) (digits (n+1)) t
  uv : 100*v ≤ u
  vt : 100*t ≤ v

open Filter

def heights (n : ℕ) := digits (digits n)

theorem short_step (_hn : 1 ≤ n) : digits (n+1) ≤ digits n + 1 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_succ]
  have := digits_upper n
  exact (digits_lower (Nat.succ_pos _)).trans (by omega)

theorem heights_bound (hn : 1 ≤ n) : heights (n+1) ≤ 2*heights n := by
  have hm : Monotone digits := fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right h) _
  have ht := (hm (short_step hn)).trans (short_step (digits_pos n))
  unfold heights
  have := digits_pos (digits n)
  omega

theorem tower_eventual :
    ∀ᶠ n in atTop, Tower n (digits n) (100000*heights n) (1000*heights n) (heights (n+1)) := by
  have h : ∀ᶠ n in atTop, Zone n (digits n) (heights n) := by
    simpa only [heights,one_mul] using zone_eventual (D := 1) le_rfl
  filter_upwards [zone_eventual (by decide : 1 ≤ 100000),zone_eventual (by decide : 1 ≤ 1000),
    (tendsto_add_atTop_nat 1).eventually h,eventually_ge_atTop 1] with n h1 h2 h3 hn
  exact ⟨h1,h2,h3,by omega,by have := heights_bound hn; omega⟩

variable {v t : ℕ}

theorem Tower.big_limit (h : Tower n l u v t) :
    100 * band n u 1 ≤ log (limit (n+1) t) := by
  refine le_trans ?_ h.last.log_limit
  have := h.uv
  have := h.vt
  exact mul_le_mul_of_nonneg_left (band_compare (by omega) (by omega)) (by norm_num)

end Bernoulli.Exchange
