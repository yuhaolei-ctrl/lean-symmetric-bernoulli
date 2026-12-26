module

public import Bernoulli.BandGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted enumeration of sets of small positive density
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}

noncomputable def thin (I : Type) [Fintype I] (δ : ℝ) : Finset (Finset I) := by
  classical
  exact univ.filter fun U => (#U:ℝ) ≤ δ*Fintype.card I

omit [DecidableEq I] in
theorem thin_mem (U : Finset I) : U ∈ thin I δ ↔ (#U:ℝ) ≤ δ*Fintype.card I := by
  classical
  simp [thin]

omit [DecidableEq I] in
theorem thin_bound (hc : 0 < c) (hq : 1 ≤ q) (hc' : c ≤ 1)
    (hd : δ * log (q/(c/2)) ≤ c/2) :
    ∑ U ∈ thin I δ, q^#U ≤ exp (c*Fintype.card I) := by
  classical
  have hp : 0 < q := by linarith
  have h0 : 0 < c/2 := by positivity
  have hl : 0 ≤ log (q/(c/2)) :=
    log_nonneg ((le_div_iff₀ h0).mpr (by linarith))
  have he (U : Finset I) (hU : U ∈ thin I δ) :
      q^#U ≤ exp ((c/2)*Fintype.card I) * (c/2)^#U := by
    have hm := mul_le_mul_of_nonneg_right (thin_mem U |>.mp hU) hl
    have hg := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    rw [← div_le_iff₀ (by positivity),← div_pow,← log_le_iff_le_exp (by positivity),log_pow]
    linarith only [hm,hg]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  have ht : ∑ U ∈ thin I δ, (c/2)^#U ≤ exp ((c/2)*Fintype.card I) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)) ?_
    rw [sum_subset_powers,mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem choose_density (hc : 0 < c) (hc' : c ≤ 1) (hq : 1 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ n : ℕ, ∑ U ∈ thin (Fin n) δ, q^#U ≤ exp (c*n) := by
  let d := log (q/(c/2))
  have hd : 0 ≤ d := log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  let δ := min (1/4) ((c/2)/(d+1))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hp,min_le_left _ _,fun n => ?_⟩
  have hl : δ*(d+1) ≤ c/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he : δ*d ≤ c/2 := by linarith
  simpa only [Fintype.card_fin] using thin_bound (I := Fin n) hc hq hc' he

end Bernoulli.Gap
