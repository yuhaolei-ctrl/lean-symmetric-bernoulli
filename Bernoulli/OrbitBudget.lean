module

public import Bernoulli.BorderComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A geometric error term for each border comparison
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

variable {A : Matrix I I (ZMod q)} {b : Vec I q} {g : Vec I q → ℂ}
variable {K M δ : ℝ}

open Arc

variable {J : Finset I} {r : ZMod q} {c : Vec I q} {P : (I → Bool) → ℂ}

variable {k n l u m : ℕ}

noncomputable def slack (k : ℕ) := (1/2:ℝ)^(16*k)
noncomputable def loss (k : ℕ) := (1/2:ℝ)^(5*k)
noncomputable def error (k : ℕ) := (1/2:ℝ)^(3*k)

theorem slack_pos (k : ℕ) : 0 < slack k := by unfold slack; positivity
theorem loss_pos (k : ℕ) : 0 < loss k := by unfold loss; positivity
theorem error_pos (k : ℕ) : 0 < error k := by unfold error; positivity

theorem cost (hk : 0 < k) :
    ((1/2:ℝ)^(16*k) + 2^k*slack k) * (2^k)^2 ≤ (loss k)^2 := by
  rw [slack,loss,_root_.one_div_pow,_root_.one_div_pow,mul_comm 16,mul_comm 5,
    pow_mul,pow_mul]
  have h : 2 ≤ (2:ℝ)^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k from hk)
  field_simp
  nlinarith only [h,pow_le_pow_right₀ (by linarith : 1 ≤ (2:ℝ)^k) (by decide : 2 ≤ 4),
    sq_nonneg ((2:ℝ)^k-1)]

omit [NeZero q] in
theorem budget (hk : 0 < k) (hq : q ≤ 2^k) :
    (2:ℝ)^k * slack k + q*loss k ≤ error k := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (q:ℝ) ≤ 2^k)
    (loss_pos k).le)).trans ?_
  have hs : slack k ≤ loss k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega :
    5*k ≤ 16*k)
  refine (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^k)) le_rfl).trans ?_
  have h : 2 ≤ (2:ℝ)^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k from hk)
  rw [← two_mul,loss,error,_root_.one_div_pow,_root_.one_div_pow,mul_comm 3,mul_comm 5,
    pow_mul,pow_mul]
  field_simp
  exact h

structure Ready (A : Matrix I I (ZMod q)) (J : Finset I) (k : ℕ) : Prop where
  symm : Aᵀ = A
  size : #(fiber A 0) ≤ 2^k
  regular : Regular A J (slack k)

theorem Ready.margin (h : Ready A J k) (hk : 0 < k) (hj : #J = 16*k) :
    Margin A J (2^k) (slack k) (loss k) :=
  ⟨h.symm,by exact_mod_cast h.size,(slack_pos _).le,(loss_pos _).le,by rw [hj]; exact cost hk⟩

theorem Ready.compare (h : Ready A J k) (hk : 0 < k) (hj : #J = 16*k)
    (hq : q ≤ 2^k) (T : Test A) (c : Vec I q) (d : ZMod q) :
    T.binaryMean c d ≤ (1+error k)*T.mass := by
  refine (T.pure (h.margin hk hj) h.regular c d).trans ?_
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (budget hk hq)) T.pos

end Bernoulli.Orbit
