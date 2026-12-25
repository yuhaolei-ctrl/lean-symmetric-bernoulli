module

public import Bernoulli.TailStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Solving the corank recurrence

The stationary geometric bound is supplemented by a geometric
transient to absorb the arbitrary initial core.
-/

@[expose] public section

namespace Bernoulli

open Matrix

noncomputable def envelope (q a k l r : ℕ) : ℝ :=
  (1/((q:ℝ)-1))^r + (1/2:ℝ)^r * 2^a * (3/4:ℝ)^l + l * (5*(1/2:ℝ)^k)

variable {q m k a l r : ℕ}

theorem envelope_nonneg (hq : 65536 ≤ q) : 0 ≤ envelope q a k l r := by
  have h : 1 < (q:ℝ) := by exact_mod_cast (by omega : 1 < q)
  unfold envelope
  positivity

theorem envelope_zero : 1 ≤ envelope q a k l 0 := by
  unfold envelope
  rw [pow_zero]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem envelope_init (hq : 65536 ≤ q) (hr : r ≤ a) : 1 ≤ envelope q a k 0 r := by
  have h : 1 < (q:ℝ) := by exact_mod_cast (by omega : 1 < q)
  unfold envelope
  rw [pow_zero,mul_one]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [one_div_pow,one_div,inv_mul_eq_div,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) hr

theorem geometric_step (hq : 65536 ≤ q) (r : ℕ) :
    (1-1/(q:ℝ)) * (1/((q:ℝ)-1))^(r+2) + 1/(q:ℝ) * (1/((q:ℝ)-1))^r =
      (1/((q:ℝ)-1))^(r+1) := by
  have h : 1 < (q:ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hp := sub_pos.mpr h
  have hp' := lt_trans zero_lt_one h
  rw [pow_add,pow_succ _ r]
  field_simp
  ring

theorem transient_step (hq : 65536 ≤ q) (r a l : ℕ) :
    (1-1/(q:ℝ)) * ((1/2:ℝ)^(r+2) * 2^a * (3/4:ℝ)^l) +
      1/(q:ℝ) * ((1/2:ℝ)^r * 2^a * (3/4:ℝ)^l) ≤
        (1/2:ℝ)^(r+1) * 2^a * (3/4:ℝ)^(l+1) := by
  have h : (6:ℝ) ≤ q := by exact_mod_cast (by omega : 6 ≤ q)
  have ht : 1/(q:ℝ) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) h
  have hh := mul_le_mul_of_nonneg_right ht
    (show (0:ℝ) ≤ (1/2)^r * 2^a * (3/4:ℝ)^l by positivity)
  rw [pow_add,pow_succ _ r,pow_succ _ l]
  linarith only [hh]

theorem envelope_step (hq : 65536 ≤ q) (a k l r : ℕ) :
    (1-1/(q:ℝ)) * envelope q a k l (r+2) + 1/(q:ℝ) * envelope q a k l r +
      5*(1/2:ℝ)^k ≤ envelope q a k (l+1) (r+1) := by
  unfold envelope
  rw [Nat.cast_succ]
  linarith only [geometric_step hq r,transient_step hq r a l]

variable [Fact q.Prime]

theorem rankTail_path (h : MixRange q m k a)
    (T : Matrix (Fin (a+l)) (Fin (a+l)) (ZMod q)) (hs : Tᵀ = T) (r : ℕ) :
    rankTail T r ≤ envelope q a k l r := by
  induction l generalizing r with
  | zero =>
    by_cases hr : r ≤ a
    · exact (prob_le_one _).trans (envelope_init h.large hr)
    have he : rankTail T r = 0 := by
      refine prob_of_empty ?_
      intro A hA
      have hx := hA.trans (defect_le (binary (ZMod q) A + T))
      rw [Fintype.card_fin] at hx
      omega
    rw [he]
    exact envelope_nonneg h.large
  | succ l ih =>
    cases r with
    | zero => rw [rankTail_zero]; exact envelope_zero
    | succ r =>
      let e := firstEquiv (a+l)
      have hn : MixRange q m k (Fintype.card (Fin (a+l))) := h.mono (by rw [Fintype.card_fin]; omega)
      have ht := submatrix_symm hs e
      have hd := submatrix_symm ht Sum.inr
      rw [rankTail_relabel e]
      refine (rankTail_step hn _ ht r).trans (le_trans ?_ (envelope_step h.large a k l r))
      have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih _ hd _)
        (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hq |>.trans (by norm_num))))
        (mul_le_mul_of_nonneg_left (ih _ hd _) (by positivity))) le_rfl

end Bernoulli
