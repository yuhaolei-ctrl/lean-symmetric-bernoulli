module

public import Bernoulli.HitProbability
public import Bernoulli.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite recursion eliminating higher corank

Condition on a core of corank at least two and expose a random border.
With probability at least 3/4 its corank drops by exactly one. The new
matrix still has no zero or repeated rows. Iterating with a decreasing
corank cutoff avoids any boundary assumption at infinite dimension.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology

/-- Probability of a nontrivial singularity of corank at most `k`. -/
noncomputable def truncated (n k : ℕ) : ℝ :=
  prob (fun B : Sample (Fin n) => Exceptional B ∧ corank B ≤ k)

theorem truncated_zero (n : ℕ) : truncated n 0 = 0 := by
  apply prob_of_empty
  rintro B ⟨h,hc⟩
  exact (not_lt_of_ge hc) (corank_pos.mpr h.1)

theorem truncated_full (n : ℕ) : truncated n n = r (n+1) := by
  rw [residual_bit_prob]
  exact prob_congr fun B => and_iff_left (by simpa using corank_le B)

theorem simple_le_residual (n : ℕ) : simpleProb n ≤ r (n+1) := by
  rw [residual_bit_prob]
  exact prob_mono fun _ h => h.1

/-- Integrate the conditional probability of a specified event after bordering. -/
theorem truncated_next (n k : ℕ) :
    truncated (n+1) k = mean (fun B : Sample (Fin n) =>
      prob (fun u => Exceptional (border B u) ∧ corank (border B u) ≤ k)) := by
  rw [← prob_prod (fun B : Sample (Fin n) => fun u =>
    Exceptional (border B u) ∧ corank (border B u) ≤ k)]
  apply prob_equiv ((relabel (firstEquiv n)).trans (borderEquiv (Fin n)))
  intro A
  let A' := relabel (firstEquiv n) A
  change Exceptional A ∧ corank A ≤ k ↔
    Exceptional (border (core A') (row (Sum.inl ()) A')) ∧
      corank (border (core A') (row (Sum.inl ()) A')) ≤ k
  unfold A'
  rw [border_core, exceptional_relabel, corank_relabel]

theorem lower_next (n k : ℕ) :
    (3/4 : ℝ) * prob (fun B : Sample (Fin n) =>
      Exceptional B ∧ 2 ≤ corank B ∧ corank B ≤ k+1) ≤ truncated (n+1) k := by
  rw [truncated_next, prob_eq_mean, ← mean_const_mul]
  apply mean_mono
  intro B
  by_cases h : Exceptional B ∧ 2 ≤ corank B ∧ corank B ≤ k+1
  · rw [ind_of_true h, mul_one]
    refine (prob_hit h.2.1).trans (prob_mono ?_)
    intro u hu
    exact ⟨hu.exceptional h.1.2 h.2.1,by have := hu.corank_drop; omega⟩
  · rw [ind_of_false h, mul_zero]
    exact prob_nonneg _

/-- One more allowed kernel dimension costs a factor at most 4/3 at
the next matrix size. -/
theorem corank_recursion (n k : ℕ) :
    truncated n (k+1) ≤ simpleProb n + (4/3 : ℝ) * truncated (n+1) k := by
  let U := fun B : Sample (Fin n) => Exceptional B ∧ corank B = 1
  let V := fun B : Sample (Fin n) => Exceptional B ∧ 2 ≤ corank B ∧ corank B ≤ k+1
  have e : truncated n (k+1) ≤ prob (fun B => U B ∨ V B) := by
    apply prob_mono
    rintro B ⟨h,hk⟩
    by_cases h1 : corank B = 1
    · exact Or.inl ⟨h,h1⟩
    exact Or.inr ⟨h,by have := corank_pos.mpr h.1; omega,hk⟩
  refine (e.trans (prob_or_le U V)).trans (add_le_add le_rfl ?_)
  have he : 3/4 * prob V ≤ truncated (n+1) k := lower_next n k
  linarith only [he]

theorem scale_succ (n : ℕ) (hn : 10 ≤ n) : scale (n+1) ≤ (5/8 : ℝ) * scale n := by
  have h : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : ((n:ℝ)+1)^2 * (1/2 : ℝ) ≤ 5/8 * (n : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
  unfold scale
  rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc (5/8 : ℝ)]
  calc
    _ = (((n:ℝ)+1)^2 * (1/2 : ℝ)) * (1/2 : ℝ)^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

theorem scale_prev (n : ℕ) : scale n ≤ 2 * scale (n+1) := by
  unfold scale
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  calc
    _ ≤ ((n:ℝ)+1)^2 * (1/2 : ℝ)^n :=
      mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]) (by positivity)
    _ = _ := by ring

/-- A bound for all sufficiently large sizes and corank one yields a uniform
bound at the same scale, for every finite corank cutoff. -/
theorem truncated_bound {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} (hN : 10 ≤ N)
    (hs : ∀ n ≥ N, simpleProb n ≤ ε * scale n) (k : ℕ) :
    ∀ n ≥ N, truncated n k ≤ 6 * ε * scale n := by
  induction k with
  | zero =>
    intro n hn
    rw [truncated_zero]
    exact mul_nonneg (by positivity) (scale_pos (by omega)).le
  | succ k ih =>
    intro n hn
    refine (corank_recursion n k).trans ?_
    have he := hs n hn
    have hi := ih (n+1) (by omega)
    have hsc := mul_le_mul_of_nonneg_left (scale_succ n (by omega)) hε
    linarith only [he,hi,hsc]

theorem residual_bound_of_simple {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} (hN : 10 ≤ N)
    (hs : ∀ n ≥ N, simpleProb n ≤ ε * scale n) (n : ℕ) (hn : N ≤ n) :
    r (n+1) ≤ 12 * ε * scale (n+1) := by
  have he := truncated_bound hε hN hs n n hn
  rw [truncated_full] at he
  have ha := mul_le_mul_of_nonneg_left (scale_prev n) hε
  linarith only [he,ha]

/-- Convenient order formulation of negligible probabilities on this scale. -/
theorem small_iff {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Tendsto (fun n => f n / scale n) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ ε * scale n := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hn hn'
    exact (div_le_iff₀ (scale_pos hn')).mp (le_of_lt hn)
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact lt_of_lt_of_le ha (div_nonneg (hf n) (scale_pos hn).le)
    · intro a ha
      filter_upwards [h (a/2) (by positivity),eventually_gt_atTop 0] with n he hn
      exact lt_of_le_of_lt ((div_le_iff₀ (scale_pos hn)).mpr he) (half_lt_self ha)

theorem simple_nonneg (n : ℕ) : 0 ≤ simpleProb n := prob_nonneg _
theorem r_nonneg (n : ℕ) : 0 ≤ r n := prob_nonneg _

/-- It suffices to bound the probabilities in corank one. No asymptotic
information on the higher coranks is needed. -/
theorem residual_iff_simple :
    Tendsto (fun n => r n / scale n) atTop (𝓝 0) ↔
      Tendsto (fun n => simpleProb n / scale n) atTop (𝓝 0) := by
  rw [small_iff r_nonneg, small_iff simple_nonneg]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h ε hε)
    filter_upwards [eventually_ge_atTop (max N 10)] with n hn
    have ha := mul_le_mul_of_nonneg_left (scale_succ n (by omega)) hε.le
    have hp := mul_pos hε (scale_pos (n := n) (by omega))
    exact (simple_le_residual n).trans ((hN _ (by omega)).trans (by linarith only [ha,hp]))
  · intro h ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h (ε/12) (by positivity))
    filter_upwards [eventually_ge_atTop (max N 10 + 1)] with n hn
    obtain _|n := n
    · omega
    have he := residual_bound_of_simple (ε := ε/12) (by positivity)
      (N := max N 10) (by omega) (fun m hm => hN m (by omega)) n (by omega)
    linarith only [he]

theorem main_iff_simple :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => simpleProb n / scale n) atTop (𝓝 0) :=
  main_iff_residual.trans residual_iff_simple

end Bernoulli
