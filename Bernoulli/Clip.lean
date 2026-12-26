module

public import Bernoulli.UniformMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From noncyclic profiles to the logarithmic number of short columns
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {j : ℕ}

open Filter
variable {B : Sample (Fin n)}

/-- A convenient common modulus. No evaluation of this integer is needed. -/
def full (n : ℕ) := n.factorial.factorial
instance full_ne (n : ℕ) : NeZero (full n) := ⟨(Nat.factorial_pos _).ne'⟩

theorem covers (h : ¬ BitSingular B) : (intBits B).det.natAbs ∣ full n :=
  Nat.dvd_factorial (Int.natAbs_pos.mpr (int_det_ne h)) (intBits_det_le _)

noncomputable def clip (B : Sample (Fin n)) :=
  min (log (branchCount B)) (length n start)

theorem clip_nonneg (B : Sample (Fin n)) : 0 ≤ clip B :=
  le_min (log_natCast_nonneg _) (length_nonneg _ _)

theorem clip_le (B : Sample (Fin n)) : clip B ≤ (n:ℝ) := by
  exact (min_le_right _ _).trans (div_le_self (by positivity)
    (one_le_pow₀ (by exact_mod_cast start_pos)))

theorem invertible_of_branches (h : 0 < log (branchCount B)) : ¬BitSingular B := by
  by_contra hh
  have he : IsEmpty (Subtype (Branch B)) := ⟨fun x => x.property.1 hh⟩
  have : Nat.card (Subtype (Branch B)) = 0 := by simp
  rw [branchCount,this,Nat.cast_zero,log_zero] at h
  exact h.false

def Large (u : ℕ) (B : Sample (Fin n)) := 2*(n:ℝ) ≤ clip B * 2^u

theorem clip_pivot (w : Window n l u) (h : Large u B) (he : ¬BranchExcess l u B) :
    exp (1000 * clip B) ≤ wage n l (W (nullGroup (full n) B) 1) := by
  have hp : 0 < clip B := by
    by_contra! hz
    unfold Large at h
    linarith only [h,Size.npos w,mul_nonpos_of_nonpos_of_nonneg hz (by positivity : 0 ≤ (2:ℝ)^u)]
  have hb := invertible_of_branches (hp.trans_le (min_le_left _ _))
  obtain ⟨v,hv⟩ := cyclic_price hb (covers hb)
  have hg : 2*(n:ℝ) ≤ log (branchCount B) * 2^u :=
    h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hx : (l:ℝ)*log (branchCount B) < 1600000000000000000 * logIndex B v :=
    not_le.mp (fun ht => he ⟨hb,v,hg,ht⟩)
  have hl : (0:ℝ) < l := by linarith only [Size.positive w]
  rw [wage,exp_le_exp,← div_le_iff₀' (by norm_num : (0:ℝ) < 10^22)]
  apply le_min
  · rw [le_div_iff₀ (by positivity)]
    have he' : clip B ≤ log (branchCount B) := min_le_left _ _
    linarith only [hx,hv,mul_le_mul_of_nonneg_left he' hl.le,mul_pos hl hp]
  · linarith only [hp,show clip B ≤ length n start from min_le_right _ _]

theorem excess_small (w : Window n l u) :
    prob (BranchExcess (n := n) l u) ≤ exp (-(40*(n:ℝ))) := by
  have h1 : 1+((n:ℝ)+1)^2 ≤ exp (4*n) := by
    have hh : 1+((n:ℝ)+1)^2 ≤ 2*((n:ℝ)+1)^2 := by
      nlinarith only [Size.npos w]
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    refine hh.trans ((mul_le_mul h2 (pow_le_pow_left₀ (by positivity)
      (add_one_le_exp n) 2) (by positivity) (exp_pos _).le).trans ?_)
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [Size.npos w]
  have h2 : (1/2:ℝ) ≤ log 2 := by simpa using log_prime_lb Nat.prime_two
  refine (branch_bound w).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_)
  rw [← log_le_iff_le_exp (by positivity),log_mul (exp_pos _).ne' (by positivity),log_exp,
    log_pow,one_div,log_inv,Nat.cast_mul]
  have hu : (100:ℝ) ≤ u := by exact_mod_cast w.small
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n:ℝ)*u),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n),Size.npos w]

end Bernoulli.Profile
