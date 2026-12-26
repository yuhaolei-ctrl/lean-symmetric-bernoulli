module

public import Bernoulli.CornerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted divisor counting by splitting off prime powers
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real

variable {a b d p k : ℕ} {t l r x : ℝ}

noncomputable def mass (r : ℝ) (d : ℕ) := ∑ k ∈ d.divisors, exp (-(r * log k))

theorem mass_nonneg (r : ℝ) (d : ℕ) : 0 ≤ mass r d := sum_nonneg fun _ _ => (exp_pos _).le

theorem mass_mul (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    mass r (a*b) ≤ mass r a * mass r b := by
  classical
  have aux (k : ℕ) (hk : k ∈ (a*b).divisors) :
      ∃ z ∈ a.divisors ×ˢ b.divisors, z.1*z.2 = k := by
    obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hk).1
    exact ⟨(x,y),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hy,hb.ne'⟩⟩,he⟩
  choose! f hf he using aux
  have hi : Set.InjOn f (a*b).divisors := by
    intro x hx y hy h
    exact (he x hx).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1*z.2) h).trans (he y hy))
  let F := fun z : ℕ × ℕ => exp (-(r * log z.1)) * exp (-(r * log z.2))
  calc
    mass r (a*b) = ∑ k ∈ (a*b).divisors, F (f k) := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hu,hv⟩ := mem_product.mp (hf k hk)
      unfold F
      nth_rw 1 [← he k hk]
      rw [← exp_add,Nat.cast_mul,
        log_mul (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hu).ne')
          (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hv).ne')]
      congr 1
      ring
    _ = ∑ z ∈ (a*b).divisors.image f, F z := (sum_image hi).symm
    _ ≤ ∑ z ∈ a.divisors ×ˢ b.divisors, F z := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
      exact image_subset_iff.mpr hf
    _ = _ := by
      simp only [sum_product,F,mass,sum_mul_sum]

theorem mass_prime (hp : p.Prime) (k : ℕ) (r : ℝ) :
    mass r (p^k) = ∑ i ∈ range (k+1), exp (-(r*log p))^i := by
  rw [mass,Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i _ => by
    rw [Nat.cast_pow,log_pow,← exp_nat_mul]
    congr 1
    ring

theorem sum_geometric_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ∑ i ∈ range (k+1), x^i ≤ exp (k*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ',pow_zero,Nat.cast_succ,add_mul,one_mul,exp_add]
    simp_rw [pow_succ',← mul_sum]
    have he : 1 ≤ exp (k*x) := one_le_exp (by positivity)
    calc
      _ ≤ x * exp (k*x) + exp (k*x) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hx) he
      _ = exp (k*x) * (x+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

theorem sum_slow_le {l z : ℝ} (hl : 0 < l) (hz : 1 ≤ l*z) (k : ℕ) :
    ∑ i ∈ range (k+1), exp (-z)^i ≤ exp l := by
  have hz' : exp (-z) * (l+1) ≤ l := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos z)]
    nlinarith only [hz,mul_le_mul_of_nonneg_right (add_one_le_exp z) hl.le]
  refine le_trans ?_ (add_one_le_exp l)
  induction k with
  | zero => simp [hl.le]
  | succ k ih =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ',← mul_sum]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans hz') _

end Bernoulli.Profile
