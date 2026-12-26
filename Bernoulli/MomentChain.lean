module

public import Bernoulli.GridMomentCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single event for the weighted estimates at every prime
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

open Module

variable {G H : Parity.Grid I} {R S A : Mat I}

open Orbit

variable {k n j M p : ℕ} {c : I → ℤ} {d : ℤ}

variable {a s : ℕ} {δ : ℝ}

def Stable (M k a n : ℕ) (δ : ℝ) := ∀ r : ℕ, a ≤ r → r < n →
  prob (fun B : Sample (Fin r) => ¬ Eligible (intBits B) M k) ≤ δ

theorem chain (h : Stable M k a (a+s) δ) :
    ∃ P : Sample (Fin (a+s)) → Prop,
      prob (fun B => ¬ P B) ≤ s * δ ∧
      ∀ p : ℕ, p.Prime → ∀ j : ℕ, 2*a+4 ≤ j+s →
        mean (fun B => ind (P B) * moment p M j (intBits B)) ≤ ceiling k s j := by
  induction s with
  | zero =>
    refine ⟨fun _ => True,?_,?_⟩
    · rw [prob_of_empty (fun _ h => h trivial),Nat.cast_zero,zero_mul]
    intro p _ j hj
    refine le_trans ?_ (ceiling_zero _ _)
    refine (mean_mono (g := fun _ => 8) ?_).trans_eq (mean_const _)
    intro B
    rw [ind_of_true trivial,one_mul]
    exact moment_base _ _ (intBits_symmetric B) (by rw [Fintype.card_fin]; omega)
  | succ s ih =>
    obtain ⟨P,hP,hQ⟩ := ih (fun r ha hr => h r ha (by omega))
    refine ⟨fun B => P (trim B) ∧ Eligible (intBits (trim B)) M k,?_,?_⟩
    · refine (prob_mono ?_).trans ((prob_or_le (fun B => ¬P (trim B))
        (fun B => ¬ Eligible (intBits (trim B)) M k)).trans ?_)
      · exact fun _ hx => not_and_or.mp hx
      rw [prob_trim (fun A => ¬P A),prob_trim (fun A => ¬Eligible (intBits A) M k),Nat.cast_succ]
      exact (add_le_add hP (h _ (Nat.le_add_right _ _) (by omega))).trans_eq (by ring)
    intro p hp j hj
    have hk := error_pos k
    exact (trim_step P hp M k j).trans ((mul_le_mul_of_nonneg_left
      (hQ p hp (j+1) (by omega)) (mul_nonneg (by positivity) (factor_pos _))).trans
        (ceiling_step _ _ _))

theorem estimated_chain (h : Stable M k a (a+s) δ) (hs : 2*a+4 ≤ s)
    (hk : (s:ℝ) ≤ 2^k) :
    ∃ P : Sample (Fin (a+s)) → Prop,
      prob (fun B => ¬ P B) ≤ s * δ ∧
      ∀ p : ℕ, p.Prime → mean (fun B => ind (P B) * moment p M 0 (intBits B)) ≤
        8*Real.exp 17 := by
  obtain ⟨P,hP,hQ⟩ := chain h
  refine ⟨P,hP,fun p hp => (hQ p hp 0 (by omega)).trans ?_⟩
  unfold ceiling
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have he : (s:ℝ)*error k ≤ 1 := by
    rw [error,_root_.one_div_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact hk.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [pow_zero]
  linarith only [he]

end Bernoulli.Frame
