module

public import Bernoulli.MomentCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth kernel moment for an independent lazy matrix

The bound is exponential in the side length, uniformly for a range
of primes that itself grows exponentially. No loss depending on the
number of subspaces appears.
-/

@[expose] public section

namespace Bernoulli

open Module Finset

theorem mean_by_values {Ω T : Type} [Fintype Ω] [Fintype T] (f : Ω → T) (w : T → ℝ) :
    mean (fun u => w (f u)) = ∑ t, w t * atom f t := by
  classical
  simp only [atom,prob_eq_mean,← mean_const_mul]
  rw [← mean_sum (fun t u => w t * ind (f u = t))]
  congr 1
  funext u
  rw [sum_eq_single_of_mem (f u) (mem_univ _)]
  · simp
  · exact fun t _ ht => by rw [ind_of_false (Ne.symm ht),mul_zero]

variable {q m : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Columns of an independent matrix of lazy steps. -/
abbrev LazySample (ι : Type) (d : ℕ) := ι → ι → Coin d

noncomputable def momentWeight (V : Submodule (ZMod q) (ι → ZMod q)) : ℝ :=
  (q:ℝ)^(4*codim V)

/-- Subspaces for which testing the unused columns directly suffices. -/
def Light (m : ℕ) (V : Submodule (ZMod q) (ι → ZMod q)) : Prop :=
  lazyProb 4 V ≤ 2 * (63/64:ℝ)^(Fintype.card ι / 2) ∨
  lazyProb 4 V ≤ (1/2:ℝ)^(m*codim V)

theorem light_moment (h : FieldRange q m) (hn : 40000*m ≤ Fintype.card ι)
    (S : Finset (Submodule (ZMod q) (ι → ZMod q))) (hs : ∀ V ∈ S, Light m V) :
    ∑ V ∈ S, momentWeight V * atom (sampledSpan (ZMod q)
        (lazyColumn (d := 4) (ι := ι)) (ι := ι)) V ≤
      2^Fintype.card ι * 2^Fintype.card ι := by
  let Y : Unit → Submodule (ZMod q) (ι → ZMod q) := fun _ => ⊥
  have he (V : Submodule (ZMod q) (ι → ZMod q)) : prob (Ready Y 0 V) = 1 := by
    rw [prob_congr (Q := fun _ => True)
      (fun _ => iff_true_intro ⟨bot_le,Nat.zero_le _⟩),prob_true]
  refine sum_span_transfer _ Y 0 S momentWeight _ (fun V => by unfold momentWeight; positivity)
    (by positivity) (fun V _ => by rw [he]; norm_num) ?_
  intro V hv
  have hd := codim_add_dim V
  rw [he,mul_one,show Fintype.card ι + 0 - finrank (ZMod q) V = codim V by omega]
  change (q:ℝ)^(4 * codim V) * lazyProb 4 V ^ codim V ≤ _
  rcases hs V hv with hp|hp
  · exact low_cost_pivot h (by omega) (by omega) (prob_nonneg _) hp
  · exact low_cost_small h (by omega) (prob_nonneg _) hp

theorem heavy_aux (V : Submodule (ZMod q) (ι → ZMod q)) (hv : ¬ Light m V) :
    (lazyProb 64 V / 2)^(Fintype.card ι / 2) ≤
      prob (Ready (sampledSpan (ZMod q) (lazyColumn (d := 64) (ι := ι))
        (ι := Fin (Fintype.card ι / 2))) (Fintype.card ι / 2) V) := by
  apply prob_ready
  intro U hu
  have hd := codim_add_dim U
  have hl : 2 * (63/64:ℝ)^(Fintype.card ι / 2) < lazyProb 4 V :=
    lt_of_not_ge fun h => hv (Or.inl h)
  have hp := (slow_pivot U).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show Fintype.card ι / 2 ≤ codim U by omega))
  change lazyProb 64 U ≤ lazyProb 64 V / 2
  linarith only [hp,hl,lazyProb_mono V]

theorem heavy_moment (h : FieldRange q m) (hn : 40000*m ≤ Fintype.card ι)
    (S : Finset (Submodule (ZMod q) (ι → ZMod q))) (hs : ∀ V ∈ S, ¬ Light m V) :
    ∑ V ∈ S, momentWeight V * atom (sampledSpan (ZMod q)
        (lazyColumn (d := 4) (ι := ι)) (ι := ι)) V ≤
      2^Fintype.card ι * 2^Fintype.card ι := by
  let l := Fintype.card ι / 2
  let Y := sampledSpan (ZMod q) (lazyColumn (d := 64) (ι := ι) (q := q)) (ι := Fin l)
  have hl (V) (hv : V ∈ S) : (1/2:ℝ)^(m*codim V) < lazyProb 4 V :=
    lt_of_not_ge fun h => hs V hv (Or.inr h)
  refine sum_span_transfer _ Y l S momentWeight _ (fun V => by unfold momentWeight; positivity)
    (by positivity) ?_ ?_
  · intro V hv
    have hp : 0 < lazyProb 64 V :=
      lt_of_lt_of_le ((show 0 < (1/2:ℝ)^(m*codim V) by positivity).trans (hl V hv)) (lazyProb_mono V)
    exact lt_of_lt_of_le (by positivity) (heavy_aux V (hs V hv))
  intro V hv
  have hd := codim_add_dim V
  rw [show Fintype.card ι + l - finrank (ZMod q) V = codim V + l by omega]
  have hr := high_ratio (lazyProb_compare h V) (hl V hv) (prob_le_one _)
  exact (high_cost h (l := l) (by unfold l; omega) (by unfold l; omega)
    (prob_nonneg _) (prob_le_one _) (prob_nonneg _) hr).trans
      (mul_le_mul_of_nonneg_left (heavy_aux V (hs V hv)) (by positivity))

theorem fourth_moment (h : FieldRange q m) (hn : 40000*m ≤ Fintype.card ι) :
    mean (fun u : LazySample ι 4 => momentWeight (sampledSpan (ZMod q) lazyColumn u)) ≤
      2 * 4^Fintype.card ι := by
  classical
  rw [mean_by_values (sampledSpan (ZMod q) lazyColumn) momentWeight,
    ← sum_filter_add_sum_filter_not _ (Light m)]
  refine (add_le_add (light_moment h hn _ (fun _ hv => (mem_filter.mp hv).2))
    (heavy_moment h hn _ (fun _ hv => (mem_filter.mp hv).2))).trans_eq ?_
  rw [← mul_pow,show (2:ℝ)*2 = 4 by norm_num,two_mul]

end Bernoulli
