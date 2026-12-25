module

public import Bernoulli.PrimeRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A union bound for square divisors in an exponential interval
-/

@[expose] public section

namespace Bernoulli

open Matrix Filter

theorem inverse_square_step {x : ℝ} (hx : 0 < x) :
    4*(1/(x+1))^2 ≤ 4/x - 4/(x+1) := by
  field_simp
  linarith

theorem inverse_square_union {Ω : Type} [Finite Ω] (P : ℕ → Ω → Prop)
    {H : ℕ} (hh : 0 < H)
    (hp : ∀ q : ℕ, H+2 ≤ q → prob (P q) ≤ 4*(1/((q:ℝ)-1))^2)
    (k : ℕ) :
    prob (fun x => ∃ q : ℕ, H+2 ≤ q ∧ q < H+2+k ∧ P q x) ≤
      4/(H:ℝ) - 4/((H:ℝ)+k) := by
  induction k with
  | zero =>
    rw [prob_of_empty (by rintro _ ⟨q,h1,h2,_⟩; omega)]
    simp
  | succ k ih =>
    have hq := hp (H+2+k) (by omega)
    refine le_trans ?_ ((prob_or_le _ _).trans (add_le_add ih hq) |>.trans ?_)
    · apply prob_mono
      rintro x ⟨q,h1,h2,h3⟩
      rcases lt_or_eq_of_le (show q ≤ H+2+k by omega) with he|rfl
      · exact Or.inl ⟨q,h1,he,h3⟩
      · exact Or.inr h3
    push_cast
    rw [show (H:ℝ)+2+k-1 = (H:ℝ)+k+1 by ring,← add_assoc (H:ℝ) (k:ℝ) 1]
    have ht := inverse_square_step (show 0 < (H:ℝ)+k by positivity)
    linarith only [ht]

/-- A prime square in the range from H+2 through the exponential limit. -/
def MediumSquare (n H : ℕ) (d : ℤ) : Prop :=
  ∃ q : ℕ, H+2 ≤ q ∧ q ≤ primeLimit n ∧ q.Prime ∧ (q:ℤ)^2 ∣ d

theorem medium_square_bound :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 65536 ≤ H →
      ∀ T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, Tᵀ = T →
      prob (fun A => MediumSquare n H (intBits A + T).det) ≤ 4 / (H:ℝ) := by
  filter_upwards [square_uniform] with n hn H hh T hs
  let P := fun q (A : Sample (Fin (n+1))) =>
    q ≤ primeLimit n ∧ q.Prime ∧ (q:ℤ)^2 ∣ (intBits A + T).det
  have hp (q : ℕ) (hq : H+2 ≤ q) : prob (P q) ≤ 4*(1/((q:ℝ)-1))^2 := by
    by_cases he : q ≤ primeLimit n ∧ q.Prime
    · exact (prob_mono (fun _ h => h.2.2)).trans (hn q he.2 (by omega) he.1 T hs)
    rw [prob_of_empty (fun _ h => he ⟨h.1,h.2.1⟩)]
    positivity
  refine le_trans ?_ ((inverse_square_union P (by omega : 0 < H) hp (primeLimit n)).trans
    (sub_le_self _ (by positivity)))
  apply prob_mono
  rintro A ⟨q,hq,hu,hr,hd⟩
  exact ⟨q,hq,by omega,hu,hr,hd⟩

end Bernoulli
