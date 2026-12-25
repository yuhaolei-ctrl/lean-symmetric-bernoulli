module

public import Bernoulli.LargeCount
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The two tails beyond the prime-square sieve

In the unweighted criterion it suffices to retain cores with either a prime
square above the exponential range, or more than a cubic number of extensions
and a prime square above the roughness cutoff.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology

variable {n : ℕ}

/-- A prime exceeding the range of the sieve occurs at least twice. -/
def UltraSquare (B : Sample (Fin n)) : Prop :=
  ∃ q : ℕ, primeLimit (n-1) < q ∧ q.Prime ∧ (q:ℤ)^2 ∣ (intBits B).det

def LargeTail (B : Sample (Fin n)) : Prop :=
  LargePrime B ∧ (UltraSquare B ∨ (n+1)^3 < countCols Fresh B)

noncomputable def tailAvg (n : ℕ) : ℝ :=
  mean fun B : Sample (Fin n) => ind (LargeTail B) * (countCols Fresh B : ℝ)

theorem tailAvg_nonneg (n : ℕ) : 0 ≤ tailAvg n :=
  mean_nonneg fun _ => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)

theorem tailAvg_le (n : ℕ) : tailAvg n ≤ freshAvg n :=
  mean_mono fun _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (ind_le _)

theorem large_tail_gap {H : ℕ} (hh : H+2 ≤ roughStart (n+1)) :
    largeAvg n ≤ tailAvg n + ((n:ℝ)+1)^3 *
      prob (fun B : Sample (Fin n) => MediumSquare (n-1) H (intBits B).det) := by
  rw [largeAvg,avgCols,tailAvg,prob_eq_mean,← mean_const_mul,← mean_add]
  apply mean_mono
  intro B
  have hm : (countCols LargeFresh B:ℝ) ≤ countCols Fresh B :=
    Nat.cast_le.mpr (countCols_mono (fun _ _ h => h.1) B)
  by_cases hl : LargePrime B
  · by_cases ht : LargeTail B
    · rw [ind_of_true ht,one_mul]
      exact hm.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (ind_nonneg _)))
    have hn := not_or.mp (fun h => ht ⟨hl,h⟩)
    obtain ⟨q,hq,hp,hd⟩ := hl.2
    have he : MediumSquare (n-1) H (intBits B).det :=
      ⟨q,hh.trans hq,le_of_not_gt fun hu => hn.1 ⟨q,hu,hp,hd⟩,hp,hd⟩
    rw [ind_of_false ht,zero_mul,zero_add,ind_of_true he,mul_one]
    exact hm.trans (by exact_mod_cast le_of_not_gt hn.2)
  have hi : IsEmpty {x // Admissible LargeFresh B x} := ⟨fun x => hl x.2.2.1.2⟩
  rw [countCols,Nat.card_eq_zero.mpr (Or.inl hi),Nat.cast_zero]
  exact add_nonneg (mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (by positivity) (ind_nonneg _))

theorem large_tail_approx (C : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, largeAvg n / ((n:ℝ)+1)^2 ≤
      tailAvg n / ((n:ℝ)+1)^2 + 4/(C:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp medium_square_bound
  filter_upwards [eventually_ge_atTop (N+65537),
    (tendsto_add_atTop_nat 1).eventually (roughStart_large (C+1))] with n hl hr
  obtain _|n := n
  · omega
  have hn := hN n (by omega)
  have hl : 65536 ≤ n := by omega
  let H := C*(n+1+1)
  have hh : H+2 ≤ roughStart (n+1+1) := by
    dsimp [H]
    rw [add_mul,one_mul] at hr
    omega
  have hs : 65536 ≤ H := hl.trans ((show n ≤ n+1+1 by omega).trans (Nat.le_mul_of_pos_left _ hc))
  have ht := hn H hs 0 (by simp)
  simp only [add_zero] at ht
  have h := large_tail_gap (n := n+1) hh
  rw [Nat.add_sub_cancel] at h
  apply (div_le_div_of_nonneg_right (h.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))) (by positivity)).trans
  rw [add_div]
  apply add_le_add le_rfl
  dsimp [H]
  push_cast
  exact le_of_eq (by field_simp)

theorem main_iff_large_tail :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) ↔
      Tendsto (fun n => tailAvg n / ((n:ℝ)+1)^2) atTop (𝓝 0) := by
  constructor
  · rw [main_iff_fresh]
    intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => div_nonneg (tailAvg_nonneg n) (by positivity)) ?_
    exact fun n => div_le_div_of_nonneg_right (tailAvg_le n) (by positivity)
  rw [main_iff_large]
  intro h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hc⟩ := exists_nat_gt (8/ε)
  have hp : 0 < (C:ℝ) := lt_trans (by positivity) hc
  have hs : 4/(C:ℝ) < ε/2 := (div_lt_iff₀ hp).mpr (by
    linarith only [(div_lt_iff₀ he).mp hc])
  filter_upwards [large_tail_approx C (by exact_mod_cast hp),
    h.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with n hn ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ largeAvg n / ((n:ℝ)+1)^2 from div_nonneg (avgCols_nonneg _) (by positivity))]
  change tailAvg n / ((n:ℝ)+1)^2 < ε/2 at ht
  linarith only [ht,hn,hs]

end Bernoulli
