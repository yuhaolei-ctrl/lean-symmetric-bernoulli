module

public import Bernoulli.IndexWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform summation of the prime weight
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Real

variable {p M t h m j : ℕ}

theorem inv_squares (M : ℕ) : ∑ t ∈ Icc 1 M, 1/(t:ℝ)^2 ≤ 4 := by
  refine le_trans ?_ (kw_sum M)
  apply sum_le_sum
  intro t ht
  exact div_le_div_of_nonneg_right (root_ge (mem_Icc.mp ht).1) (by positivity)

theorem mark_sum (hp : p.Prime) (M : ℕ) :
    ∑ t ∈ Icc 1 M, mark p t / (t:ℝ)^2 ≤ 4 := by
  let s := Icc 1 M
  let v := fun u => p*u
  have hs : s.filter (fun t => p ∣ t) ⊆ s.image v := by
    intro t ht
    obtain ⟨h,⟨u,rfl⟩⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    have hl : 0 < u := Nat.pos_of_ne_zero (fun e => by simp [e] at h₁)
    exact mem_image.mpr ⟨u,mem_Icc.mpr ⟨hl,(Nat.le_mul_of_pos_left _ hp.pos).trans h₂⟩,rfl⟩
  have he : ∑ t ∈ s, mark p t / (t:ℝ)^2 =
      ∑ t ∈ s with p ∣ t, (p:ℝ)^2 / (t:ℝ)^2 := by
    rw [sum_filter]
    simp only [mark,ite_div,zero_div]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  rw [sum_image (show Set.InjOn v s from fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  refine le_trans ?_ (inv_squares M)
  apply sum_le_sum
  intro t ht
  have ht' : 0 < t := (mem_Icc.mp ht).1
  have hp' := hp.pos
  unfold v
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

theorem boost_sum (hp : p.Prime) (M : ℕ) :
    ∑ t ∈ Icc 1 M, boost p t / (t:ℝ)^2 ≤ 8 := by
  simp only [boost,add_div,sum_add_distrib]
  exact (add_le_add (kw_sum M) (mark_sum hp M)).trans (by norm_num)

noncomputable def damp (p j t : ℕ) : ℝ := boost p t / (t:ℝ)^j

theorem damp_pos (p j t : ℕ) : 0 ≤ damp p j t := div_nonneg (boost_pos _ _) (by positivity)

noncomputable def factor (j : ℕ) := (1:ℝ) + 8 * (1/2:ℝ)^j

theorem factor_pos (j : ℕ) : 0 ≤ factor j := by unfold factor; positivity

theorem factor_sum (hp : p.Prime) (M j : ℕ) :
    ∑ t ∈ Icc 1 M, damp p j t / (t:ℝ)^2 ≤ factor j := by
  have hm (t : ℕ) (ht : t ∈ Icc 1 M) : damp p j t / (t:ℝ)^2 ≤
      (if t = 1 then (1:ℝ) else 0) + boost p t / (t:ℝ)^2 * (1/2)^j := by
    by_cases he : t = 1
    · simp [he,damp,boost_one hp]
    have h : 2 ≤ (t:ℝ) := by exact_mod_cast (show 2 ≤ t from by
      have := (mem_Icc.mp ht).1
      omega)
    rw [ite_eq_right he,zero_add,damp,div_right_comm,div_eq_mul_one_div _ ((t:ℝ)^j),
      ← _root_.one_div_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) h) _)
      (div_nonneg (boost_pos _ _) (by positivity))
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,sum_ite_eq',← sum_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (boost_sum hp _) (by positivity))
  split <;> norm_num

end Bernoulli.Frame
