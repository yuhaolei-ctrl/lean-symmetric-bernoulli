module

public import Bernoulli.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A comparison of Fourier sums in arbitrary dimension

For a linear code written with k systematic coordinates, the preferred
half estimate gives exponential gain in k. No constant here depends on
the length of the code.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {q k : ℕ} [NeZero q] {ι : Type} [Fintype ι]

/-- The square root of the product of the Fourier coefficients. -/
noncomputable def halfProduct (y : ι → ZMod q) : ℝ := ∏ i, Real.sqrt (fast (y i))

theorem halfProduct_nonneg (y : ι → ZMod q) : 0 ≤ halfProduct y :=
  prod_nonneg fun _ _ => Real.sqrt_nonneg _

theorem halfProduct_le (y : ι → ZMod q) : halfProduct y ≤ 1 :=
  prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ =>
    Real.sqrt_le_one.mpr (fast_range _).2)

theorem halfProduct_sq (y : ι → ZMod q) : halfProduct y ^ 2 = ∏ i, fast (y i) := by
  rw [halfProduct,← prod_pow]
  exact prod_congr rfl fun _ _ => Real.sq_sqrt (fast_range _).1

theorem halfProduct_restrict (y : ι → ZMod q) (e : Fin k ↪ ι) :
    halfProduct y ≤ halfProduct (y ∘ e) := by
  have h := prod_le_prod_of_subset_of_le_one₀
    (f := fun i => Real.sqrt (fast (y i))) (subset_univ (univ.map e))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ _ => Real.sqrt_le_one.mpr (fast_range _).2)
  rwa [prod_map] at h

theorem halfProduct_pair (y z : ι → ZMod q) :
    halfProduct y * halfProduct z ≤ (∏ i, slow ((y+z) i))^2 := by
  rw [halfProduct,halfProduct,← prod_mul_distrib,← prod_pow]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun _ _ => fast_pair _ _)

theorem fourier_comparison (hq : q.Prime)
    (F : Grid q k → ι → ZMod q) (hf : ∀ a b, F (a+b) = F a + F b)
    (e : Fin k ↪ ι) (he : ∀ a, F a ∘ e = a)
    {l : ℕ} (hl : (q:ℝ) ≤ (101/100:ℝ)^l) (t : ℝ) (ht : 0 < t) :
    (∑ v, ∏ i, fast (F v i)) ≤ (∑ v, ∏ i, slow (F v i)) / t + 2^k * t^l := by
  let a := fun v => halfProduct (F v)
  let c := fun v => ∏ i, slow (F v i)
  have hc (v) : 0 ≤ c v := prod_nonneg (fun _ _ => slow_nonneg _)
  have hp (v w) : a v * a w ≤ c (v+w) ^ 2 := by
    dsimp only [a,c]
    rw [hf]
    exact halfProduct_pair _ _
  have ham := amplify_le hq (preferred_small hq) a c (fun _ => halfProduct_nonneg _) hc hp
  have hm := amplify_mass fast_discount hl a (fun _ => halfProduct_nonneg _)
    (fun _ => halfProduct_le _) t ht
  refine le_trans ?_ (hm.trans (add_le_add (div_le_div_of_nonneg_right ham ht.le) le_rfl))
  apply sum_le_sum
  intro v _
  have hh := halfProduct_restrict (F v) e
  rw [he] at hh
  rw [← halfProduct_sq,sq]
  exact mul_le_mul_of_nonneg_right hh (halfProduct_nonneg _)

/-- A range of prime fields for which the error can be written with
an integer power of two. -/
def FieldRange (q m : ℕ) : Prop := 0 < m ∧ 2^(4*m) ≤ q ∧ q ≤ 2^(5*m)

omit [NeZero q] in
theorem FieldRange.exponent {m : ℕ} (h : FieldRange q m) :
    (q:ℝ) ≤ (101/100:ℝ)^(400*m) := by
  have h1 : (q:ℝ) ≤ (2:ℝ)^(5*m) := by exact_mod_cast h.2.2
  rw [pow_mul] at h1
  rw [pow_mul]
  have hbase : (2:ℝ)^5 ≤ (101/100:ℝ)^400 := by
    rw [show 400 = 80 * 5 by decide,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact h1.trans (pow_le_pow_left₀ (by norm_num) hbase m)

omit [NeZero q] in
theorem FieldRange.loss {m : ℕ} (h : FieldRange q m) (k : ℕ) :
    (2:ℝ)^k * ((1001/1000:ℝ)^k)^(400*m) ≤ (2:ℝ)^(2*m*k) := by
  rw [← pow_mul,mul_comm k, pow_mul,← mul_pow,pow_mul _ (2*m) k]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_mul,pow_mul]
  have h2 : (2:ℝ) ≤ (2:ℝ)^m := le_self_pow₀ (by norm_num) h.1.ne'
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (by
    rw [← mul_pow]
    have hbase : (1001/1000:ℝ)^400 ≤ (11/10:ℝ)^5 := by
      rw [show 400 = 80 * 5 by decide,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hbase (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)) m)

theorem mean_grid {m : ℕ} (f : Grid q m → ℝ) :
    mean f = (∑ v, f v) / (q:ℝ)^m := by
  rw [mean,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]

theorem mean_fourier_comparison (hq : q.Prime) {m : ℕ} (h : FieldRange q m)
    (F : Grid q k → ι → ZMod q) (hf : ∀ a b, F (a+b) = F a + F b)
    (e : Fin k ↪ ι) (he : ∀ a, F a ∘ e = a) :
    mean (fun v => ∏ i, fast (F v i)) ≤
      (1000/1001:ℝ)^k * mean (fun v => ∏ i, slow (F v i)) + (1/2:ℝ)^(2*m*k) := by
  have hp : 0 < (q:ℝ)^k := pow_pos (Nat.cast_pos.mpr hq.pos) _
  rw [mean_grid,mean_grid]
  have hc := fourier_comparison hq F hf e he h.exponent ((1001/1000)^k) (by positivity)
  refine (div_le_div_of_nonneg_right (hc.trans (add_le_add le_rfl (h.loss k))) hp.le).trans ?_
  rw [add_div]
  apply add_le_add
  · rw [div_eq_inv_mul _ ((1001/1000:ℝ)^k),← inv_pow, mul_div_assoc]
    norm_num
  · rw [div_le_iff₀ hp]
    have hlo : (2:ℝ)^(4*m) ≤ (q:ℝ) := by exact_mod_cast h.2.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hlo k) (by positivity))
    rw [← pow_mul,show 4*m*k = 2*m*k + 2*m*k by ring,pow_add,← mul_assoc,← mul_pow]
    norm_num

end Bernoulli
