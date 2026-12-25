module

public import Bernoulli.QuadLinear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exponential decay for shifted inverse quadratic forms

Resample two versions of a small block of the new column, keeping all
other entries fixed. If the versions differ, the difference of the two
inverse images solves a system with a fixed nonzero right hand side.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

theorem inverse_atom_arith {m n k : ℕ} (hk : 4*k ≤ m) (hn : 4*k ≤ n) :
    1 / (2:ℝ)^(2*k) + ((3/5:ℝ)^n + (1/4:ℝ)^n + 2^(2*k) * (1/2:ℝ)^m) ≤
      (2 * (1/2:ℝ)^k)^2 := by
  have h1 : (3/5:ℝ)^n ≤ (1/2:ℝ)^(2*k) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) hn).trans ?_
    rw [show 4*k = 2*(2*k) by omega,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (1/4:ℝ)^n ≤ (1/2:ℝ)^(2*k) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/4:ℝ) ≤ 1/2) n).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have h3 : (2:ℝ)^(2*k) * (1/2:ℝ)^m ≤ (1/2:ℝ)^(2*k) := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk)
      (by positivity : (0:ℝ) ≤ 2^(2*k))).trans_eq ?_
    rw [show 4*k = 2*k+2*k by omega,pow_add,← mul_assoc,← mul_pow]
    norm_num
  refine (add_le_add le_rfl (add_le_add (add_le_add h1 h2) h3)).trans_eq ?_
  rw [← one_div_pow, mul_pow,← pow_mul,mul_comm k 2]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q m k : ℕ} [Fact q.Prime]

theorem shifted_quad_bound (h : FieldRange q m) (hn : 2 * seedSize m ≤ Fintype.card ι / 128)
    (hk : 4*k ≤ m) (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T)
    (t : ι → ZMod q) (a : ZMod q) :
    prob (fun p : Sample ι × (ι → Bool) => QuadHit (binary (ZMod q) p.1 + T) t a p.2) ≤
      2 * (1/2:ℝ)^k := by
  have hn' : 4*k ≤ Fintype.card ι := by unfold seedSize batch at hn; omega
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (show 2*k ≤ #(univ : Finset ι) by rw [card_univ]; omega)
  let P := fun (A : Sample ι) x => QuadHit (binary (ZMod q) A + T) t a x
  let Q := fun (y : Sample ι × RestBits S) (u : S → Bool) => P y.1 (joinBits S (y.2,u))
  rw [prob_split_word S P]
  apply le_of_sq_le_sq _ (by positivity)
  have he : (Nat.card (S → Bool) : ℝ) = 2^(2*k) := by
    simp [Nat.card_eq_fintype_card,hS]
  refine le_trans (prob_decouple_bound Q (c :=
    (3/5:ℝ)^Fintype.card ι + (1/4:ℝ)^Fintype.card ι + 2^#S * (1/2:ℝ)^m)
    (by positivity) ?_) ?_
  rotate_left
  · rw [he,hS]
    exact inverse_atom_arith hk hn'
  intro u v hne
  rw [prob_prod (fun A x => Q (A,x) u ∧ Q (A,x) v)]
  refine (mean_mono (quad_pair_bound h T hs t a S u v hne)).trans ?_
  rw [mean_add,mean_const,← prob_eq_mean]
  exact add_le_add (rich_solution_bound h hn T _) le_rfl

end Bernoulli
