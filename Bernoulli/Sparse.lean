module

public import Bernoulli.Resample
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse directions cost strictly less than the leading term

For fixed support and determining rows, all entries in three support columns
at the remaining rows are free for resampling. A single kernel vector tests
every successful outcome in the fibre. This yields exponential decay with
a base strictly below one half after summing over the two sets.
-/

@[expose] public section

namespace Bernoulli

open Finset Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem witness_bound (s J : Finset ι) (hs : 2 < #s) :
    prob (Witness s J) ≤ (3/8 : ℝ) ^ (#((s ∪ J)ᶜ)) := by
  let T := (s ∪ J)ᶜ
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hs
  have ho {i : ι} (hi : i ∈ s) : i ∉ T := by simp [T,hi]
  apply prob_randomize_le (Witness s J) (reroll T a b c)
  intro A
  by_cases h : ∃ t, Witness s J (reroll T a b c t A)
  · obtain ⟨w,_,v,hv,he⟩ := h
    have hne {i : ι} (hi : i ∈ s) : v i ≠ 0 := mem_supp.mp (he.symm ▸ hi)
    refine le_trans ?_ (prob_reroll (ho ha) (ho hb) (ho hc) hab hac hbc
      (hne ha) (hne hb) (hne hc) A)
    apply prob_mono
    intro t ht
    refine transfer_witness ht.1 ?_ hv he
    intro i hi j hj
    have hi' : i ∉ T := by simp [T,hi]
    rw [reroll_off t A hi' (ho hj),reroll_off w A hi' (ho hj)]
  · rw [prob_of_empty (not_exists.mp h)]
    positivity

/-- Restrict each of the two specified sets to at most `m` elements. -/
def smallSets (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (Finset ι) :=
  univ.filter (fun s => #s ≤ m)

@[simp] theorem mem_smallSets {s : Finset ι} {m : ℕ} : s ∈ smallSets ι m ↔ #s ≤ m := by
  simp [smallSets]

omit [DecidableEq ι] in
theorem sum_subset_powers (t : ℝ) :
    ∑ s : Finset ι, t ^ #s = (t+1) ^ Fintype.card ι := by
  have e : (univ : Finset (Finset ι)) = (univ : Finset ι).powerset := by
    ext s
    simp
  rw [e, sum_powerset_apply_card (fun k => t ^ k), card_univ, add_pow]
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one,nsmul_eq_mul,mul_comm]

theorem card_smallSets (m : ℕ) :
    (#(smallSets ι m) : ℝ) ≤ 16^m * (17/16 : ℝ)^Fintype.card ι := by
  have h : ∑ s ∈ smallSets ι m, (1/16 : ℝ)^m ≤ ∑ s : Finset ι, (1/16 : ℝ)^#s := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (smallSets ι m))
      (f := fun s => (1/16 : ℝ)^#s) (fun _ _ _ => by positivity))
    exact sum_le_sum fun _ hs => pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (mem_smallSets.mp hs)
  rw [sum_const, nsmul_eq_mul, sum_subset_powers, div_pow, one_pow,
    show (1/16 : ℝ) + 1 = 17/16 by norm_num, ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (mul_comm _ _)

/-- A nontrivial kernel with a vector supported on at most `m` positions. -/
def Sparse (m : ℕ) (A : Sample ι) : Prop :=
  ¬TrivialRows A ∧ ∃ v ∈ nullSpace A, v ≠ 0 ∧ #(supp v) ≤ m

theorem sparse_bound_raw (m : ℕ) :
    prob (Sparse (ι := ι) m) ≤
      ((#(smallSets ι m) : ℝ))^2 * (3/8 : ℝ)^(Fintype.card ι - 2*m) := by
  let C := smallSets ι m
  let P (s J : Finset ι) (A : Sample ι) := 2 < #s ∧ Witness s J A
  have h : prob (Sparse (ι := ι) m) ≤ prob (fun A => ∃ s ∈ C, ∃ J ∈ C, P s J A) := by
    apply prob_mono
    rintro A ⟨ht,v,hv,hne,hs⟩
    obtain ⟨J,hJ,h⟩ := exists_determining A (supp v)
    exact ⟨supp v,mem_smallSets.mpr hs,J,mem_smallSets.mpr (hJ.trans hs),
      support_gt_two ht hv hne,h,v,hv,rfl⟩
  rw [sq,mul_assoc]
  refine h.trans (prob_union_le C (fun s A => ∃ J ∈ C, P s J A) _ ?_)
  intro s hs
  refine prob_union_le C (P s) _ ?_
  intro J hJ
  by_cases ha : 2 < #s
  · have hcard : Fintype.card ι - 2*m ≤ #((s ∪ J)ᶜ) := by
      rw [card_compl]
      have he := card_union_le s J
      have h1 := mem_smallSets.mp hs
      have h2 := mem_smallSets.mp hJ
      omega
    exact (prob_mono fun _ h => h.2).trans
      ((witness_bound s J ha).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard))
  · rw [prob_of_empty (P := P s J) (fun _ h => ha h.1)]
    positivity

/-- Numerical entropy margin. The constant was chosen to allow a direct
rational comparison, with no asymptotic binomial estimates. -/
theorem sparse_arithmetic {m n : ℕ} (h : 128*m ≤ n) :
    ((16:ℝ)^m * (17/16 : ℝ)^n)^2 * (3/8 : ℝ)^(n-2*m) ≤ (9/20 : ℝ)^n := by
  have he : ((128/3:ℝ)^2)^m ≤ (17/16 : ℝ)^n := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 17/16) h)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) m
  have hf : ((16:ℝ)^m) ^ 2 = ((128/3:ℝ)^2)^m * (3/8 : ℝ)^(2*m) := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    rw [pow_right_comm (16:ℝ) m 2]
    norm_num
  rw [mul_pow, hf]
  calc
    _ = ((128/3:ℝ)^2)^m * ((17/16 : ℝ)^n)^2 *
        ((3/8 : ℝ)^(2*m) * (3/8 : ℝ)^(n-2*m)) := by ring
    _ = ((128/3:ℝ)^2)^m * ((17/16 : ℝ)^n)^2 * (3/8 : ℝ)^n := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : 2*m ≤ n)]
    _ ≤ (17/16 : ℝ)^n * ((17/16 : ℝ)^n)^2 * (3/8 : ℝ)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
    _ = ((17/16 : ℝ)^3 * (3/8))^n := by
      rw [mul_pow, pow_right_comm (17/16 : ℝ) 3 n]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) n

/-- Exponential gap below 1/2 for linearly sparse kernel vectors. -/
theorem sparse_exp (n : ℕ) :
    prob (Sparse (ι := Fin n) (n/128)) ≤ (9/20 : ℝ)^n := by
  have h := sparse_bound_raw (ι := Fin n) (n/128)
  have hc := card_smallSets (ι := Fin n) (n/128)
  rw [Fintype.card_fin] at h hc
  exact h.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (by positivity)).trans
    (sparse_arithmetic (by omega)))

end Bernoulli
