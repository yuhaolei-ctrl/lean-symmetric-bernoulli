module

public import Bernoulli.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel moments of growing order for a lazy matrix

For the moment of order 4d, apply the pivot and transfer estimates with
the scalar weight q^d. The small atom term costs at most 2^(100 m d^2).
-/

@[expose] public section

namespace Bernoulli

open Finset Module

variable {q m d j : ℕ}

theorem FieldRange.raise (h : FieldRange q m) (hd : 0 < d) : FieldRange (q^d) (m*d) := by
  refine ⟨Nat.mul_pos h.1 hd,?_,?_⟩
  · rw [← mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left h.2.1 _
  · rw [← mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left h.2.2 _

theorem power_cost_small (h : FieldRange q m) {u : ℝ} (hu : 0 ≤ u)
    (hj : u ≤ (1/2:ℝ)^(m*j)) :
    ((q^d:ℕ):ℝ)^(4*j) * u^j ≤ 2^(100*m*d*d) := by
  have he : ((q^d:ℕ):ℝ)^(4*j) ≤ (2:ℝ)^(20*m*d*j) := by
    have h0 : (q:ℝ) ≤ (2:ℝ)^(5*m) := by exact_mod_cast h.2.2
    rw [Nat.cast_pow,← pow_mul]
    refine (pow_le_pow_left₀ (by positivity) h0 _).trans_eq ?_
    rw [← pow_mul,show 5*m*(d*(4*j)) = 20*m*d*j by ring]
  refine (mul_le_mul he (pow_le_pow_left₀ hu hj j) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hh : 20*d*j ≤ 100*d*d + j*j := by nlinarith [sq_nonneg ((j:ℤ) - 10*d)]
  calc
    20*m*d*j = m*(20*d*j) := by ring
    _ ≤ m*(100*d*d+j*j) := Nat.mul_le_mul_left m hh
    _ = 100*m*d*d + m*j*j := by ring

variable [Fact q.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def powerWeight (d : ℕ) (V : Submodule (ZMod q) (ι → ZMod q)) : ℝ :=
  ((q^d:ℕ):ℝ)^(4*codim V)

theorem power_light (h : FieldRange q m) (hd : 0 < d) (hn : 40000*(m*d) ≤ Fintype.card ι)
    (S : Finset (Submodule (ZMod q) (ι → ZMod q))) (hs : ∀ V ∈ S, Light m V) :
    ∑ V ∈ S, powerWeight d V * atom (sampledSpan (ZMod q)
        (lazyColumn (d := 4) (ι := ι)) (ι := ι)) V ≤
      2^Fintype.card ι * (2^Fintype.card ι * 2^(100*m*d*d)) := by
  let Y : Unit → Submodule (ZMod q) (ι → ZMod q) := fun _ => ⊥
  have he (V : Submodule (ZMod q) (ι → ZMod q)) : prob (Ready Y 0 V) = 1 := by
    rw [prob_congr (Q := fun _ => True)
      (fun _ => iff_true_intro ⟨bot_le,Nat.zero_le _⟩),prob_true]
  refine sum_span_transfer _ Y 0 S (powerWeight d) _ (fun V => by unfold powerWeight; positivity)
    (by positivity) (fun V _ => by rw [he]; norm_num) ?_
  intro V hv
  have hdim := codim_add_dim V
  rw [he,mul_one,show Fintype.card ι + 0 - finrank (ZMod q) V = codim V by omega]
  change ((q^d:ℕ):ℝ)^(4 * codim V) * lazyProb 4 V ^ codim V ≤ _
  rcases hs V hv with hp|hp
  · exact (low_cost_pivot (h.raise hd) (by omega) (by omega : codim V ≤ Fintype.card ι)
      (prob_nonneg _) hp).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  · exact (power_cost_small h (prob_nonneg _) hp).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem power_heavy (h : FieldRange q m) (hd : 0 < d) (hn : 40000*(m*d) ≤ Fintype.card ι)
    (S : Finset (Submodule (ZMod q) (ι → ZMod q))) (hs : ∀ V ∈ S, ¬ Light m V) :
    ∑ V ∈ S, powerWeight d V * atom (sampledSpan (ZMod q)
        (lazyColumn (d := 4) (ι := ι)) (ι := ι)) V ≤
      2^Fintype.card ι * 2^Fintype.card ι := by
  let l := Fintype.card ι / 2
  let Y := sampledSpan (ZMod q) (lazyColumn (d := 64) (ι := ι) (q := q)) (ι := Fin l)
  have hl (V) (hv : V ∈ S) : (1/2:ℝ)^(m*codim V) < lazyProb 4 V :=
    lt_of_not_ge fun h => hs V hv (Or.inr h)
  refine sum_span_transfer _ Y l S (powerWeight d) _ (fun V => by unfold powerWeight; positivity)
    (by positivity) ?_ ?_
  · intro V hv
    have hp : 0 < lazyProb 64 V :=
      lt_of_lt_of_le ((show 0 < (1/2:ℝ)^(m*codim V) by positivity).trans (hl V hv)) (lazyProb_mono V)
    exact lt_of_lt_of_le (by positivity) (heavy_aux V (hs V hv))
  intro V hv
  have hdim := codim_add_dim V
  rw [show Fintype.card ι + l - finrank (ZMod q) V = codim V + l by omega]
  have hr := high_ratio (lazyProb_compare h V) (hl V hv) (prob_le_one _)
  exact (high_cost (h.raise hd) (l := l) (by unfold l; omega) (by unfold l; omega)
    (prob_nonneg _) (prob_le_one _) (prob_nonneg _) hr).trans
      (mul_le_mul_of_nonneg_left (heavy_aux V (hs V hv)) (by positivity))

theorem power_moment (h : FieldRange q m) (hd : 0 < d) (hn : 40000*(m*d) ≤ Fintype.card ι) :
    mean (fun u : LazySample ι 4 => powerWeight d (sampledSpan (ZMod q) lazyColumn u)) ≤
      2^(1 + 2*Fintype.card ι + 100*m*d*d) := by
  classical
  rw [mean_by_values (sampledSpan (ZMod q) lazyColumn) (powerWeight d),
    ← sum_filter_add_sum_filter_not _ (Light m)]
  refine (add_le_add (power_light h hd hn _ (fun _ hv => (mem_filter.mp hv).2))
    (power_heavy h hd hn _ (fun _ hv => (mem_filter.mp hv).2))).trans ?_
  rw [pow_add,pow_add,pow_one,two_mul (Fintype.card ι),pow_add,two_mul,add_mul]
  rw [← mul_assoc]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

end Bernoulli
