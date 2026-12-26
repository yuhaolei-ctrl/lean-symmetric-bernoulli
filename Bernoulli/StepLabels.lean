module

public import Bernoulli.LabeledStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformity in all five corner entries
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open ZoneBounds
variable {i j : ℕ}
set_option exponentiation.threshold 3000

abbrev Stuff (n : ℕ) := Bool × Bool × bins (Reverse.radius n) ×
  bins (Reverse.radius n) × bins (Reverse.radius n)

theorem stuff_card (hz : Zone n l u) :
    (Fintype.card (Stuff n):ℝ) ≤ exp (610*band n u 36) := by
  have he : 8*Reverse.radius n+3 ≤ (n+1)^201 := by
    have hn : 11 ≤ n+1 := by have := hz.huge; omega
    have h := Nat.mul_le_mul_left (Reverse.radius n) hn
    have hh : 0 < Reverse.radius n := by unfold Reverse.radius; positivity
    rw [pow_succ]
    change 8*Reverse.radius n+3 ≤ Reverse.radius n*(n+1)
    omega
  have h1 : Fintype.card (Stuff n) ≤ (n+1)^605 := by
    simp only [Stuff,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,bin_card]
    have hh : 2 ≤ n+1 := by have := hz.huge; omega
    refine (Nat.mul_le_mul hh (Nat.mul_le_mul hh (Nat.mul_le_mul he
      (Nat.mul_le_mul he he)))).trans_eq ?_
    rw [← pow_add,← pow_add,← pow_succ',← pow_succ']
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,← log_le_iff_le_exp (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hz.band_log (i := 36) (by decide),band_pos n u 36]

def Fault (H : Columns n) (u l : ℕ) (D : Sample (Fin n)) (r t : Fin n → Bool) :=
  ∃ f g : Bool, ∃ a c e : ℤ, |a| ≤ Reverse.radius n ∧ |c| ≤ Reverse.radius n ∧
    |e| ≤ Reverse.radius n ∧ Rejected H u l (pick 1 f) a (pick 1 g) c e D r t

theorem within_bins (h : |a| ≤ (m:ℤ)) : a ∈ bins m :=
  mem_box.mpr (by omega)

theorem fault_cost (hz : Zone n l u) (hh : cost H ≤ exp (-(5*band n u 1))) :
    cost (Fault H u l) ≤ exp (-band n u 36) := by
  let G (w : Stuff n) := Rejected H u l (pick 1 w.1) w.2.2.1.val (pick 1 w.2.1)
    w.2.2.2.1.val w.2.2.2.2.val
  refine le_trans (cost_mono ?_) ((cost_exists G
    (fun w => rejected_cost hz hh w.1 _ _ _ _)).trans ?_)
  · rintro D r t ⟨f,g,a,c,e,ha,hc,he,hr⟩
    exact ⟨(f,g,⟨a,within_bins ha⟩,⟨c,within_bins hc⟩,⟨e,within_bins he⟩),hr⟩
  refine (mul_le_mul_of_nonneg_right (stuff_card hz) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hz.band_step 35,band_pos n u 36]

theorem no_fault (h : ¬Fault H u l D r t) (f g : Bool)
    (ha : |a| ≤ (Reverse.radius n:ℤ)) (hc : |c| ≤ (Reverse.radius n:ℤ))
    (he : |e| ≤ (Reverse.radius n:ℤ)) :
    ¬Rejected H u l (pick 1 f) a (pick 1 g) c e D r t :=
  fun hr => h ⟨f,g,a,c,e,ha,hc,he,hr⟩

theorem prepared_of (h : ¬Fault H u l D r t) (f : Bool) :
    Prepared u l D r (pick 1 f) := by
  have hz : |(0:ℤ)| ≤ (Reverse.radius n:ℤ) := by rw [abs_zero]; exact Int.natCast_nonneg _
  exact not_not.mp (fun he => no_fault h f false hz hz hz (Or.inl he))

end Bernoulli.Exchange
