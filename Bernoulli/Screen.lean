module

public import Bernoulli.Private
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining both ranges of the prime-square sieve

Count fresh admissible extensions of ordinary cores. With a cubic cap on
the count, the contribution of the screened cores is negligible.
-/

@[expose] public section

namespace Bernoulli

open Filter Topology

variable {n : ℕ}

def Marked (P : Sample (Fin n) → Prop) (B : Sample (Fin n)) (x : Fin n → Bool) : Prop :=
  Fresh B x ∧ P B

theorem fitsAt_marked (P : Sample (Fin n) → Prop)
    (A : Sample (Fin (n+1))) (i : Fin (n+1)) :
    FitsAt (Marked P) i A ↔ FitsAt Fresh i A ∧ P (minorAt i A) := by
  simp only [FitsAt,FitsFirst,Fits,Marked,minorAt]
  tauto

theorem markedAvg_eq (P : Sample (Fin n) → Prop) :
    avgCols (Marked P) = mean (fun B => ind (P B) * (countCols Fresh B:ℝ)) := by
  unfold avgCols
  congr 1
  funext B
  by_cases h : P B
  · rw [ind_of_true h,one_mul,countCols,countCols]
    congr 1
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun _ => by simp [Admissible,Marked,h])
  have he : IsEmpty {x // Admissible (Marked P) B x} := ⟨fun x => h x.2.2.1.2⟩
  rw [countCols,Nat.card_eq_zero.mpr (Or.inl he),Nat.cast_zero,ind_of_false h,zero_mul]

noncomputable def screenStart (n : ℕ) := roughStart (n+1)-2

noncomputable def screenAvg (n : ℕ) : ℝ :=
  avgCols (Marked (Screened (n := n) (screenStart n)))

theorem screenAvg_le (n : ℕ) :
    screenAvg n ≤ ((n:ℝ)+1)^3 *
      (prob (fun B : Sample (Fin n) => MediumSquare (n-1) (screenStart n) (intBits B).det) +
        prob (GiantZero (primeLimit (n-1)) (ι := Fin n))) := by
  rw [screenAvg,markedAvg_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prob_or_le _ _) (by positivity))
  rw [prob_eq_mean,← mean_const_mul]
  apply mean_mono
  intro B
  by_cases h : Screened (screenStart n) B
  · rw [ind_of_true h,one_mul,ind_of_true h.2,mul_one]
    exact_mod_cast h.1
  rw [ind_of_false h,zero_mul]
  exact mul_nonneg (by positivity) (ind_nonneg _)

theorem medium_screen_decay :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) *
      prob (fun B : Sample (Fin n) => MediumSquare (n-1) (screenStart n) (intBits B).det))
        atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hc⟩ := exists_nat_gt (4/ε)
  have hp : 0 < (C:ℝ) := lt_trans (by positivity) hc
  have hs : 4/(C:ℝ) < ε := (div_lt_iff₀ hp).mpr (by
    linarith only [(div_lt_iff₀ he).mp hc])
  have hc' : 0 < C := by exact_mod_cast hp
  filter_upwards [medium_square_bound,eventually_ge_atTop 65536,
    (tendsto_add_atTop_nat 2).eventually (roughStart_large (C+1))] with n hn hl hr
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (prob_nonneg _))]
  have hh : C*(n+1+1) ≤ screenStart (n+1) := by
    rw [add_mul,one_mul] at hr
    change C*(n+2) ≤ roughStart (n+2) - 2
    omega
  have h0 := Nat.le_mul_of_pos_left (n+1+1) hc'
  have ht := hn (screenStart (n+1)) (by omega) 0 (by simp)
  simp only [add_zero] at ht
  rw [Nat.add_sub_cancel]
  have hcast : (C:ℝ) * (((n+1:ℕ):ℝ)+1) ≤ screenStart (n+1) := by exact_mod_cast hh
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ht.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast)) (by positivity)) ?_
  exact lt_of_eq_of_lt (by field_simp) hs

theorem giant_screen_decay :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) *
      prob (GiantZero (primeLimit (n-1)) (ι := Fin n))) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (giant_zero_decay 1).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => mul_nonneg (by positivity) (prob_nonneg _)) ?_
  intro n
  dsimp only
  rw [Nat.add_sub_cancel,← mul_assoc,pow_one,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prob_nonneg _)
  have hh : 1 ≤ (giantCap n:ℝ) := by
    unfold giantCap
    exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0 < 2))
  push_cast
  exact (by linarith : (n:ℝ)+1+1 ≤ 2*(n+1:ℝ)).trans (le_mul_of_one_le_right (by positivity) hh)

theorem screen_decay :
    Tendsto (fun n : ℕ => screenAvg n / ((n:ℝ)+1)^2) atTop (𝓝 0) := by
  have he := medium_screen_decay.add giant_screen_decay
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => div_nonneg (avgCols_nonneg _) (by positivity)) ?_
  intro n
  refine (div_le_div_of_nonneg_right (screenAvg_le n) (by positivity)).trans_eq ?_
  dsimp only
  rw [← mul_add]
  field_simp

end Bernoulli
