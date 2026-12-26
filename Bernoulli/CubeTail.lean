module

public import Bernoulli.CubeBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluding unusually large binary atoms at large modular orders
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

variable {n l u : ℕ}

theorem found_prob (w : Scale n l u) (q : ℕ) [NeZero q] (U : Parity.Grid (Fin n))
    (J : Finset (Fin n)) :
    prob (Found q U l u J) ≤ exp (-8000*l*n*slots n l u) := by
  by_cases he : ∃ A, Found q U l u J A
  · obtain ⟨A,hj,hf,_⟩ := he
    have ht := prob_union_le (Fintype.piFinset (fun _ : Fin (slots n l u) => net U l))
      (Matches q U u J) _ (fun c _ => matches_prob w q U J c)
    refine (prob_mono (fun _ h => found_labels h)).trans (ht.trans ?_)
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (w.net_le hf) _)
      (w.row_cost hj) (by positivity) (by positivity)).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    exact le_of_eq (by ring)
  have hz := not_exists.mp he
  simp only [prob_eq_mean,ind_of_false (hz _),mean_const]
  positivity

/-- The exceptional probability is uniform in the modulus, with the modulus
fixed before the symmetric binary matrix is drawn. -/
theorem cube_tail (w : Scale n l u) (q : ℕ) [NeZero q] :
    prob (fun A : Sample (Fin n) => ¬BitSingular A ∧
      ¬Profile.Distributed q (height n l u) A) ≤ exp (-10*n) := by
  have he (s : Seed n u) (_ : s ∈ univ) :
      prob (fun A => ∃ J ∈ univ, Found q (plane s) l u J A) ≤
        (Fintype.card (Finset (Fin n)):ℝ) * exp (-8000*l*n*slots n l u) := by
    simpa only [card_univ] using prob_union_le univ (Found q (plane s) l u) _
      (fun J _ => found_prob w q (plane s) J)
  have ht := prob_union_le univ (fun (s : Seed n u) A =>
    ∃ J ∈ univ, Found q (plane s) l u J A) _ he
  rw [card_univ] at ht
  refine le_trans (prob_mono ?_) (ht.trans w.total_cost)
  rintro A ⟨ha,hd⟩
  obtain ⟨s,J,Y,hj,hf,hs,hy⟩ := assemble w ha hd
  exact ⟨s,mem_univ _,J,mem_univ _,hj,hf,Y,hs,hy⟩

open Filter

theorem cube_eventual :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, ∀ [NeZero q],
      prob (fun A : Sample (Fin n) => ¬BitSingular A ∧
        ¬Profile.Distributed q (height n (digits n) (digits (digits n))) A) ≤ exp (-10*n) := by
  filter_upwards [scale_eventual] with n w q hq
  exact cube_tail w q

end Bernoulli.Cube
