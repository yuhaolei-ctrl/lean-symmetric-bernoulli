module

public import Bernoulli.SliceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A truncated exponential moment for the contribution of a fresh row
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
variable {A : Sample (Fin m)} {v : Fin m → ZMod q} {k : ℕ} {y : ℝ}

theorem select_band (w : Window n l u) (z : ℝ) :
    z ≤ length n (root l) ∨ ∃ t ∈ Icc start (root l),
      min z (length n start) ≤ length n t ∧ length n t ≤ 10^6*z := by
  by_cases hz : z ≤ length n (root l)
  · exact Or.inl hz
  right
  let s := (Icc start (root l)).filter (fun t => min z (length n start) ≤ length n t)
  have hs : s.Nonempty := ⟨start,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,start_le w⟩,
    min_le_right _ _⟩⟩
  let t := s.max' hs
  obtain ⟨ht,he⟩ := mem_filter.mp (show t ∈ s from max'_mem _ _)
  have h0 := start_pos.trans_le (mem_Icc.mp ht).1
  refine ⟨t,ht,he,?_⟩
  have h1 : 0 ≤ z := (length_nonneg n (root l)).trans (not_le.mp hz).le
  by_cases h : t = root l
  · rw [h]
    linarith only [h1,hz]
  have ht' := mem_Icc.mp ht
  have hh : length n (t+1) < z := by
    by_contra! hu
    have he' : t+1 ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      (min_le_left _ _).trans hu⟩
    exact (Nat.lt_succ_self t).not_ge (le_max' s _ he')
  linarith only [length_step h0 n,hh,h1]

noncomputable def rowCost (n l : ℕ) (v : Fin m → ZMod q) (x : Fin m → Bool) :=
  exp (10^22 * length n (root l)) +
    ∑ t ∈ Icc start (root l), exp (10^22 * length n t) *
      ind (BigHit v ((l:ℝ) * length n t) x)

omit [NeZero q] in
theorem row_le (w : Window n l u) {x : Fin m → Bool} (hk : k ∣ addOrderOf v)
    (hh : Hit v k x) :
    exp (10^22 * min (log k / l) (length n start)) ≤ rowCost n l v x := by
  have hl : 0 < (l:ℝ) := by linarith only [Size.positive w]
  unfold rowCost
  rcases select_band w (log k / l) with he|⟨t,ht,he,ho⟩
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ =>
      mul_nonneg (exp_pos _).le (ind_nonneg _))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans he) (by positivity))
  have hh' : BigHit v ((l:ℝ) * length n t) x := by
    rw [← mul_div_assoc,le_div_iff₀ hl] at ho
    exact ⟨k,hk,by linarith only [ho],hh⟩
  apply le_add_of_nonneg_of_le (exp_pos _).le
  refine le_trans ?_ (single_le_sum (fun i _ => mul_nonneg (exp_pos _).le (ind_nonneg _)) ht)
  simp only [hh',ind,ite_true,mul_one]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (by positivity))

noncomputable def fee (n l u : ℕ) (y : ℝ) :=
  10^23 * length n (root l) + 100*y*exp (-(10*(u:ℝ)))

theorem row_mean (w : Window n l u) (ha : Accepted q n l u A)
    (hv : v ∈ nullGroup q A) (hd : addOrderOf v ≤ n.factorial)
    (hy : 0 ≤ y) (hn : y ≤ n) (he : log (addOrderOf v) ≤ y*l) :
    mean (rowCost n l v) ≤ exp (fee n l u y) := by
  let g := 100*y*exp (-(10*(u:ℝ)))
  let b := 10^22 * length n (root l)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (length_nonneg _ _)
  have hg : 0 ≤ g := by unfold g; positivity
  have h (t : ℕ) (ht : t ∈ Icc start (root l)) :
      mean (fun x => exp (10^22 * length n t) * ind (BigHit v ((l:ℝ)*length n t) x)) ≤
        exp (b+g) := by
    rw [mean_const_mul,← prob_eq_mean]
    exact (big_bound ⟨w,(mem_Icc.mp ht).1,(mem_Icc.mp ht).2⟩ ha hv hd hy hn he).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left hb))
  have he' := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at he'
  have hw : Band n l u (root l) := ⟨w,start_le w,le_rfl⟩
  have hp : (#(Icc start (root l)):ℝ) ≤ length n (root l) := by
    rw [Nat.card_Icc]
    refine le_trans (Nat.cast_le.mpr (show root l + 1 - start ≤ root l by
      have := start_pos; omega)) ?_
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Size.positive w)).trans hw.ample
  unfold rowCost
  rw [mean_add,mean_const,mean_finset]
  refine (add_le_add (exp_le_exp.mpr (le_add_of_nonneg_right hg : b ≤ b+g)) he').trans ?_
  rw [← one_add_mul]
  have hh : 1+(#(Icc start (root l)):ℝ) ≤ exp (length n (root l)) := by
    linarith only [hp,add_one_le_exp (length n (root l))]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,fee]
  unfold b g
  linarith only [length_nonneg n (root l)]

end Bernoulli.Profile
