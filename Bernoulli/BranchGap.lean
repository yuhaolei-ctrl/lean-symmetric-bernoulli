module

public import Bernoulli.RareOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic gap below the full cube from large-order character bounds
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Matrix Parity

variable {n l u q : ℕ} [NeZero q] {A : Sample (Fin n)} {z : ℝ}
  {v : Fin n → ZMod q} {S : Finset (Fin n)}

theorem simultaneous_bound (w : Window n l u) (hA : ¬BitSingular A)
    (hq : (intBits A).det.natAbs ∣ q) (h : Distributed q z A)
    (hv : v ∈ nullGroup q A) (hs : 2*#S ≤ n+1) (a b : S → Bool) :
    prob (simultaneous A a b) ≤
      exp (-0.34*n) + ind (LightDifference v (Nat.card (nullGroup q A)) z a b) := by
  obtain ⟨y,hy,hl⟩ := link_solution hA hq
    ((2:ℤ) • (intCol (base S a) - intCol (base S b)))
  by_cases he : z ≤ log (addOrderOf y)
  · exact (linked_bound w h hy he hs hl).trans (le_add_of_nonneg_right (ind_nonneg _))
  have hk := addOrderOf_dvd_natCard (⟨y,hy⟩ : nullGroup q A)
  rw [← AddSubgroup.addOrderOf_coe] at hk
  have ht : LightDifference v (Nat.card (nullGroup q A)) z a b :=
    ⟨_,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk,Nat.card_pos.ne'⟩,(not_le.mp he).le⟩,
      kill_word hv hy hl⟩
  rw [ind_of_true ht]
  exact (prob_le_one _).trans (le_add_of_nonneg_left (exp_pos _).le)

set_option maxHeartbeats 550000 in
theorem branch_gap_prob (w : Window n l u) (hA : ¬BitSingular A)
    (hq : (intBits A).det.natAbs ∣ q) (hc : z ≤ l * length n start)
    (h : Distributed q z A) (hv : v ∈ nullGroup q A)
    (ht : 2*z + 1 ≤ log (addOrderOf v)) :
    prob (Branch A) ≤ exp (-0.16*n) := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show n/2 ≤ #(univ : Finset (Fin n)) by rw [card_univ,Fintype.card_fin]; omega)
  let P := fun (x : RestBits S) (a : S → Bool) => Branch A (joinBits S (x,a))
  have he : prob (fun p : RestBits S × (S → Bool) => P p.1 p.2) = prob (Branch A) :=
    prob_equiv (joinBits S) fun _ => Iff.rfl
  let Q := fun a b : S → Bool => LightDifference v (Nat.card (nullGroup q A)) z a b
  have hu : prob (fun p : (S → Bool) × (S → Bool) => Q p.1 p.2) ≤ exp (-0.33*n) := by
    rw [prob_swap Q,prob_prod (fun b a => Q a b)]
    refine le_trans (mean_mono ?_) (mean_const _).le
    exact light_bound w hc h hv ht (by omega : 2*(n - #S) ≤ n+1) (det_budget w hA q)
  have hp := prob_decouple P
  rw [he] at hp
  let Z := fun p : (S → Bool) × (S → Bool) => prob (simultaneous A p.1 p.2)
  have hj : prob (Branch A) ^ 2 ≤ mean Z := hp
  refine le_of_sq_le_sq (hj.trans ?_) (exp_pos _).le
  refine (mean_mono (f := Z) (g := fun p => exp (-0.34*n) + ind (Q p.1 p.2)) (fun p =>
    simultaneous_bound w hA hq h hv (by omega : 2*#S ≤ n+1) p.1 p.2)).trans ?_
  rw [mean_add,mean_const,← prob_eq_mean]
  have hh : exp (-0.34*n) ≤ exp (-0.33*n) := exp_le_exp.mpr (by linarith only [Size.npos w])
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (add_le_add hh hu).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [big_n w]

theorem branch_gap (w : Window n l u) (hA : ¬BitSingular A)
    (hq : (intBits A).det.natAbs ∣ q) (hc : z ≤ l * length n start)
    (h : Distributed q z A) (hv : v ∈ nullGroup q A)
    (ht : 2*z + 1 ≤ log (addOrderOf v)) :
    (branchCount A:ℝ) ≤ exp (0.54*n) := by
  have hh := branch_gap_prob w hA hq hc h hv ht
  have he : (Nat.card (Fin n → Bool):ℝ) = 2^n := by simp [Nat.card_eq_fintype_card]
  rw [prob,he,div_le_iff₀ (by positivity)] at hh
  refine hh.trans ?_
  rw [← log_le_iff_le_exp (by positivity),log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow]
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n),
    Size.npos w]

end Bernoulli.Profile
