module

public import Bernoulli.FreshCount
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Collision probabilities on finite spaces

The inner product of two histograms is the probability that the two outputs
agree on independent inputs. We work with finite ranges only, allowing the
output alphabet to be infinite.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {Ω Ω' G : Type} [Fintype Ω] [Fintype Ω']

theorem mean_finset (s : Finset G) (f : G → Ω → ℝ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  rw [mean, sum_comm]
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]

theorem mean_mul_const (f : Ω → ℝ) (c : ℝ) :
    mean (fun x => f x * c) = mean f * c := by
  simp_rw [mul_comm _ c]
  exact mean_const_mul _ _

theorem mean_prod_mul (f : Ω → ℝ) (g : Ω' → ℝ) :
    mean (fun p : Ω × Ω' => f p.1 * g p.2) = mean f * mean g := by
  rw [mean_prod (fun x y => f x * g y)]
  simp_rw [mean_const_mul]
  exact mean_mul_const _ _

/-- Mass of a particular value in a finite distribution. -/
noncomputable def atom (f : Ω → G) (a : G) : ℝ := prob (fun x => f x = a)

/-- Inner product of histograms of two independent outputs. -/
noncomputable def agree (f : Ω → G) (g : Ω' → G) : ℝ :=
  prob (fun p : Ω × Ω' => f p.1 = g p.2)

/-- Probability of equality on independent copies. -/
noncomputable def collision (f : Ω → G) : ℝ := agree f f

theorem collision_nonneg (f : Ω → G) : 0 ≤ collision f := prob_nonneg _

theorem collision_le_one [Nonempty Ω] (f : Ω → G) : collision f ≤ 1 := by
  rw [collision,agree,prob_eq_mean]
  exact (mean_mono (fun _ => ind_le _)).trans_eq (mean_const 1)

theorem agree_eq_sum {s : Finset G} (f : Ω → G) (g : Ω' → G) (hs : ∀ x, f x ∈ s) :
    agree f g = ∑ z ∈ s, atom f z * atom g z := by
  classical
  have he (p : Ω × Ω') : ind (f p.1 = g p.2) =
      ∑ z ∈ s, ind (f p.1 = z) * ind (g p.2 = z) := by
    rw [sum_eq_single_of_mem (f p.1) (hs _)]
    · simp [ind,eq_comm]
    · intro y _ hy
      rw [ind_of_false (Ne.symm hy),zero_mul]
  rw [agree,prob_eq_mean]
  simp_rw [he]
  rw [mean_finset (Ω := Ω × Ω') s (fun z p => ind (f p.1 = z) * ind (g p.2 = z))]
  exact sum_congr rfl fun z _ => by
    rw [atom,atom,prob_eq_mean,prob_eq_mean]
    exact mean_prod_mul (fun x => ind (f x = z)) (fun y => ind (g y = z))

theorem atom_sum_le_one [Nonempty Ω] (f : Ω → G) (s : Finset G) :
    ∑ z ∈ s, atom f z ≤ 1 := by
  classical
  simp only [atom,prob_eq_mean]
  rw [← mean_finset s (fun z x => ind (f x = z)),← mean_const (Ω := Ω) 1]
  apply mean_mono
  intro x
  simp [ind]
  split <;> simp

theorem atom_sum_eq_one [Nonempty Ω] (f : Ω → G) {s : Finset G} (hs : ∀ x, f x ∈ s) :
    ∑ z ∈ s, atom f z = 1 := by
  classical
  simp only [atom,prob_eq_mean]
  rw [← mean_finset s (fun z x => ind (f x = z))]
  have h (x : Ω) : ∑ z ∈ s, ind (f x = z) = 1 := by simp [ind, hs]
  simp only [h,mean_const]

theorem collision_card [Nonempty Ω] (f : Ω → G) {s : Finset G} (hs : ∀ x, f x ∈ s) :
    1 ≤ (#s : ℝ) * collision f := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := atom f)
  rw [atom_sum_eq_one f hs,one_pow] at h
  rw [collision,agree_eq_sum f f hs]
  simpa only [sq] using h

theorem agree_le (f : Ω → G) (g : Ω' → G) :
    agree f g ≤ max (collision f) (collision g) := by
  classical
  let s := univ.image f ∪ univ.image g
  have hf : ∀ x, f x ∈ s := fun x => mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hg : ∀ x, g x ∈ s := fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  have h : 2 * agree f g ≤ collision f + collision g := by
    rw [collision,collision,agree_eq_sum f f hf,agree_eq_sum g g hg,agree_eq_sum f g hf,
      mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    nlinarith [sq_nonneg (atom f z - atom g z)]
  linarith only [h,le_max_left (collision f) (collision g),le_max_right (collision f) (collision g)]

theorem three_histograms (f g h : Ω → G) :
    0 ≤ collision f + 4*collision g + collision h - 4*agree f g -
      4*agree g h + 2*agree f h := by
  classical
  let s := (univ.image f ∪ univ.image g) ∪ univ.image h
  have hf : ∀ x, f x ∈ s := fun x =>
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
  have hg : ∀ x, g x ∈ s := fun x =>
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ x)))
  have hh : ∀ x, h x ∈ s := fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  rw [collision, collision, collision, agree_eq_sum f f hf, agree_eq_sum g g hg,
    agree_eq_sum h h hh, agree_eq_sum f g hf, agree_eq_sum g h hg, agree_eq_sum f h hf]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_nonneg
  intro z _
  nlinarith only [sq_nonneg (atom f z - 2*atom g z + atom h z)]

end Bernoulli
