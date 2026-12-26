module

public import Bernoulli.DivisorTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic expected number of new small divisors
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

variable {x : I → Bool} {b : Bool}

theorem new_divisor (he : Eligible (intBits B) M k) (hq : q ≤ M)
    (hc : q.Coprime (disc B)) :
    mean (fun x => mean (fun b => ind (q ∣ disc (border B (pack b x))))) ≤ 2/(q:ℝ) := by
  obtain ⟨J,hJ,h⟩ := he.2.2
  have hu := hq.trans (Nat.le_self_pow (by decide : 2 ≠ 0) M)
  have ht := h q hu
  rw [← RingHom.mapMatrix_apply,cast_binary] at ht
  rw [← divisor_binary hc ht.symm]
  refine (ht.compare he.1 hJ (hu.trans he.2.1) _ _ _).trans ?_
  rw [divisor_uniform,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by
    have hh : error k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith) (Nat.cast_nonneg _)

theorem harmonic_one (M : ℕ) :
    ∑ q ∈ Icc 1 M, (2:ℝ)/q ≤ 4*log ((M:ℝ)+1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m+1),
      sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    have he : 1/((m:ℝ)+1+1) ≤ log ((m:ℝ)+1+1) - log ((m:ℝ)+1) := by
      rw [← log_div (by positivity) (by positivity)]
      refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div,le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity)]
      linarith
    have hh : 2/((m:ℝ)+1) ≤ 4*(1/((m:ℝ)+1+1)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith only [ih,he,hh]

def recent (M a b : ℕ) := (Icc 1 M).filter fun q => q.Coprime a ∧ q ∣ b

theorem recent_card (M a b : ℕ) :
    (#(recent M a b) : ℝ) = ∑ q ∈ (Icc 1 M).filter (fun q => q.Coprime a), ind (q ∣ b) := by
  rw [recent,sum_filter,← sum_boole]
  exact sum_congr rfl fun q _ => by
    unfold ind
    split_ifs <;> first | rfl | tauto

theorem divisor_mean (he : Eligible (intBits B) M k) :
    mean (fun x => mean (fun b =>
      (#(recent M (disc B) (disc (border B (pack b x)))):ℝ))) ≤ 4*log ((M:ℝ)+1) := by
  simp_rw [recent_card,Cube.mean_finset]
  refine (sum_le_sum (g := fun q : ℕ => 2/(q:ℝ)) ?_).trans (le_trans ?_ (harmonic_one M))
  · intro q hq
    obtain ⟨hh,hc⟩ := mem_filter.mp hq
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hh).1⟩
    exact new_divisor he (mem_Icc.mp hh).2 hc
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

end Bernoulli.Frame
