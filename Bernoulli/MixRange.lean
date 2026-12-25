module

public import Bernoulli.QuadUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters for local uniformity

For growing primes we can take both the bit length of the field and the
accuracy parameter proportional to the order of the matrix.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

structure MixRange (q m k n : ℕ) : Prop where
  field : FieldRange q m
  large : 65536 ≤ q
  seeds : 2 * seedSize (3*m) ≤ n / 128
  smooth : (2*k+2*k) * smoothPower ≤ n
  slack : 2*(5*m + 2*k) ≤ n

variable {q m k n l : ℕ}

theorem MixRange.mono (h : MixRange q m k n) (h' : n ≤ l) : MixRange q m k l :=
  ⟨h.field,h.large,h.seeds.trans (by omega),h.smooth.trans h',h.slack.trans h'⟩

theorem resonance_arith (h : MixRange q m k n) :
    (q:ℝ) * ((3/5:ℝ)^n + (1/4:ℝ)^n) ≤ 2*(1/2:ℝ)^(2*k) := by
  have h1 : (3/5:ℝ)^n ≤ (1/2:ℝ)^(5*m + 2*k) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) h.slack).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 := (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/4:ℝ) ≤ 3/5) _).trans h1
  have hq : (q:ℝ) ≤ (2:ℝ)^(5*m) := by exact_mod_cast h.field.2.2
  refine (mul_le_mul hq (add_le_add h1 h2) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,mul_add,← mul_assoc,← mul_pow]
  norm_num
  ring

theorem variance_arith (h : MixRange q m k n) :
    1 / (2:ℝ)^(2*k) + ((q:ℝ) * ((3/5:ℝ)^n + (1/4:ℝ)^n) + (1/2:ℝ)^(2*k)) ≤
      (2*(1/2:ℝ)^k)^2 := by
  refine (add_le_add le_rfl (add_le_add (resonance_arith h) le_rfl)).trans_eq ?_
  rw [← one_div_pow,mul_pow,← pow_mul,mul_comm k 2]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fact q.Prime]

theorem shifted_quad_uniform (h : MixRange q m k (Fintype.card ι))
    (T : Matrix ι ι (ZMod q)) (hs : Tᵀ = T) (t : ι → ZMod q) (a : ZMod q)
    (E : Sample ι → Prop) (hE : ∀ A, E A → (binary (ZMod q) A + T).det ≠ 0) :
    |prob (fun p : Sample ι × (ι → Bool) =>
      E p.1 ∧ modQuad (binary (ZMod q) p.1 + T) t p.2 = a) - prob E / (q:ℝ)| ≤
      2*(1/2:ℝ)^k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (shifted_quad_variance h.field h.large h.seeds h.smooth T hs t a E hE).trans
    (variance_arith h)

theorem dot_uniform (h : MixRange q m k (Fintype.card ι)) {v : ι → ZMod q}
    (hv : ¬Resonant v) (a : ZMod q) :
    |prob (fun x => wordVec (ZMod q) x ⬝ᵥ v = a) - 1 / (q:ℝ)| ≤ (1/2:ℝ)^k := by
  refine linear_uniform (by positivity) ?_ a
  intro r hr
  have hk : (#(∅ : Finset ι) + k) * smoothPower ≤ Fintype.card ι :=
    (Nat.mul_le_mul_right _ (by rw [card_empty]; omega : #(∅ : Finset ι) + k ≤ 2*k+2*k)).trans h.smooth
  simpa using rest_product hv ∅ hk hr

end Bernoulli
