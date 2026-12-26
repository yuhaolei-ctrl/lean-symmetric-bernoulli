module

public import Bernoulli.RegularAll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure probability of the common comparison hypothesis
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

open Real

variable {l u : ℕ} {B : Sample I}

variable {z : ℝ} {v : ℕ}

theorem cap_rates (hz : z ≤ length n start) (hn : 1000 ≤ n) :
    exp (-(n:ℝ)/10^15) ≤ exp (-z) ∧ (1/2:ℝ)^(n/16) ≤ exp (-z) := by
  have hl := cost_ceiling n
  constructor
  · apply exp_le_exp.mpr
    linarith only [hl,hz,Nat.cast_nonneg (α := ℝ) n]
  rw [← log_le_iff_le_exp (by positivity),log_pow,one_div,log_inv]
  have ha : (n:ℝ) ≤ 32 * ((n/16:ℕ):ℝ) :=
    by exact_mod_cast (show n ≤ 32*(n/16) by omega)
  linarith only [hl,hz,ha,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (n/16)),Nat.cast_nonneg (α := ℝ) (n/16)]

theorem eligible_tail (w : Orbit.Size n l u k) (wv : Window n l v) (hs : Safe n)
    (hz : z ≤ length n start) (ha : allowance n v ≤ z)
    (hl : 2*(l:ℝ)*z ≤ (k:ℝ)/4) (hm : M^8 ≤ 2^k) :
    prob (fun B : Sample (Fin n) => ¬ Eligible (intBits B) M k) ≤ 3 * exp (-z) := by
  have hk := w.range.pm
  have hgap := w.gap
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨J,_,hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := 16*k) (by rw [card_univ,Fintype.card_fin]; omega)
  have h1 : M^2 ≤ 2^k := by
    by_cases h : M = 0
    · simp [h]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide : 2 ≤ 8)).trans hm
  have hr := regular_all (by rwa [Fintype.card_fin] : Orbit.Size (Fintype.card (Fin n)) l u k)
    h1 hJ 0
  rw [Fintype.card_fin] at hr
  have hq := profile_tail (full n) wv hs hz
  have hu : exp (allowance n v - 10^22*z) ≤ exp (-z) := by
    rw [exp_le_exp]
    have : 0 ≤ allowance n v := by unfold allowance; positivity
    linarith only [this,ha]
  obtain ⟨hs₁,hs₂⟩ := cap_rates hz (by omega)
  have hc := (hs n (by omega)).trans hs₁
  refine (prob_mono ?_).trans ((prob_or_le BitSingular _).trans
    ((add_le_add hc ((prob_or_le _ _).trans
      (add_le_add (hq.trans hu) (hr.trans hs₂)))).trans_eq (by ring)))
  intro B h
  by_contra hbad
  rw [not_or,not_or,not_le] at hbad
  exact h (eligible_of_good hbad.1 (hbad.2.1.le.trans hl) hk hm hJ hbad.2.2)

end Bernoulli.Frame
