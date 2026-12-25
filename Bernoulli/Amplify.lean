module

public import Bernoulli.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensorizing the weighted sumset estimate

An iterated functional on nonnegative arrays replaces sets of large
Fourier coefficients. The two input functions need not be the same.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {q : ℕ} [NeZero q]

abbrev Grid (q k : ℕ) := Fin k → ZMod q

noncomputable def peak (a : ZMod q → ℝ) : ZMod q :=
  Classical.choose (exists_max_image univ a univ_nonempty)

theorem le_peak (a : ZMod q → ℝ) (x : ZMod q) : a x ≤ a (peak a) :=
  (Classical.choose_spec (exists_max_image univ a univ_nonempty)).2 x (mem_univ _)

noncomputable def combine (U : Finset (ZMod q)) (a : ZMod q → ℝ) : ℝ :=
  ∑ x, gain U (peak a) x * a x

theorem combine_nonneg (U : Finset (ZMod q)) {a : ZMod q → ℝ} (ha : ∀ x, 0 ≤ a x) :
    0 ≤ combine U a := sum_nonneg fun x _ => mul_nonneg (gain_nonneg _ _ _) (ha x)

def sectionAt {k : ℕ} (f : Grid q (k+1) → ℝ) (x : ZMod q) : Grid q k → ℝ :=
  fun v => f (Fin.cons x v)

theorem sum_sectionAt {k : ℕ} (f : Grid q (k+1) → ℝ) :
    ∑ v, f v = ∑ x, ∑ v, sectionAt f x v := by
  rw [← Fintype.sum_prod_type (fun p : ZMod q × Grid q k => sectionAt f p.1 p.2)]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => ZMod q))
    _ _ (fun _ => rfl)).symm

omit [NeZero q] in
theorem grid_cons_add {k : ℕ} (x y : ZMod q) (v w : Grid q k) :
    Fin.cons (x+y) (v+w) = (Fin.cons x v : Grid q (k+1)) + Fin.cons y w := by
  funext i
  cases i using Fin.cases <;> simp

/-- Apply the weighted sum first at the innermost coordinate. -/
noncomputable def amplify (U : Finset (ZMod q)) : (k : ℕ) → (Grid q k → ℝ) → ℝ
  | 0, f => f 0
  | k+1, f => combine U (fun x => amplify U k (sectionAt f x))

theorem amplify_nonneg (U : Finset (ZMod q)) {k : ℕ} (a : Grid q k → ℝ)
    (ha : ∀ x, 0 ≤ a x) : 0 ≤ amplify U k a := by
  induction k with
  | zero => exact ha 0
  | succ k ih =>
    rw [amplify]
    exact combine_nonneg _ fun x => ih (sectionAt a x) fun _ => ha _

theorem amplify_product (hq : q.Prime) {U : Finset (ZMod q)} (hU : 2 * #U ≤ q+1)
    {k : ℕ} (a b c : Grid q k → ℝ)
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v) (hc : ∀ v, 0 ≤ c v)
    (hs : ∀ v w, a v * b w ≤ c (v+w)^2) :
    amplify U k a * amplify U k b ≤ (∑ z, c z)^2 := by
  induction k with
  | zero =>
    rw [amplify,amplify,sum_eq_single (0:Grid q 0)]
    · simpa only [add_zero] using hs 0 0
    · exact fun i _ hi => (hi (Subsingleton.elim _ _)).elim
    · exact fun h => (h (mem_univ _)).elim
  | succ k ih =>
    rw [amplify,amplify,sum_sectionAt c]
    refine gain_product hq hU _ _ _ _ _
      (fun x => amplify_nonneg U (sectionAt a x) (fun _ => ha _))
      (fun x => amplify_nonneg U (sectionAt b x) (fun _ => hb _))
      (fun x => sum_nonneg fun _ _ => hc _) (le_peak _) (le_peak _) ?_
    intro x y
    apply ih _ _ (sectionAt c (x+y)) (fun _ => ha _) (fun _ => hb _) (fun _ => hc _)
    intro v w
    simp only [sectionAt,grid_cons_add]
    exact hs _ _

theorem amplify_le (hq : q.Prime) {U : Finset (ZMod q)} (hU : 2 * #U ≤ q+1)
    {k : ℕ} (a c : Grid q k → ℝ) (ha : ∀ v, 0 ≤ a v) (hc : ∀ v, 0 ≤ c v)
    (hs : ∀ v w, a v * a w ≤ c (v+w)^2) :
    amplify U k a ≤ ∑ z, c z := by
  have h := amplify_product hq hU a a c ha ha hc hs
  rw [← sq] at h
  exact le_of_sq_le_sq h (sum_nonneg fun _ _ => hc _)

end Bernoulli
