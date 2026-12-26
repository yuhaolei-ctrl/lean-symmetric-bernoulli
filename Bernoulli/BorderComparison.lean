module

public import Bernoulli.DiagonalBit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison of nonnegative tests with the uniform symmetric border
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

structure Margin (A : Matrix I I (ZMod q)) (J : Finset I) (K δ τ : ℝ) : Prop where
  symm : Aᵀ = A
  size : (#(fiber A 0):ℝ) ≤ K
  nonneg : 0 ≤ δ
  pos : 0 ≤ τ
  cost : ((1/2:ℝ)^#J + K*δ) * K^2 ≤ τ^2

variable {τ : ℝ}

namespace Test

variable (T : Test A)

theorem small (h : Margin A J K δ τ)
    (hp : ∀ x, ‖P x‖ ≤ 1) (hf : Decays A J r c P δ) :
    ‖cmean (T.block r c P)‖ ≤ τ*T.mass := by
  apply le_of_sq_le_sq _ (mul_nonneg h.pos T.pos)
  refine (T.resample h.symm h.size h.nonneg hp hf).trans ?_
  rw [mul_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.cost (sq_nonneg _)

theorem mixed (h : Margin A J K δ τ) (c : Vec I q) (d : ZMod q)
    (hp : ∀ x, ‖P x‖ ≤ 1) (hf : ∀ r, Decays A J r c P δ) :
    ‖T.integrate c d P‖ ≤ q*τ*T.mass := by
  refine (T.integrate_bound c d P (fun _ => τ*T.mass) (fun _ => mul_nonneg h.pos T.pos)
    (fun r _ => T.small h hp (hf r))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_assoc]

noncomputable def binaryMean (c : Vec I q) (d : ZMod q) :=
  mean (fun x => mean (fun b => T.val (column c x) (d+pick 1 b)))

theorem pure (h : Margin A J K δ τ) (hs : Regular A J δ) (c : Vec I q) (d : ZMod q) :
    T.binaryMean c d ≤ (1+K*δ+q*τ)*T.mass := by
  classical
  have hK : 0 ≤ K := (Nat.cast_nonneg _).trans h.size
  have hn := h.nonneg
  have hp := h.pos
  have hm := T.pos
  let U := fun r : ZMod q => (ind (r = 0) * (K*δ+1) + τ)*T.mass
  have hu (r) : 0 ≤ U r := by
    have := ind_nonneg (r = 0)
    unfold U
    positivity
  have he : T.binaryMean c d ≤ ‖T.integrate c d (fun _ => 1)‖ := by
    simp only [binaryMean,integrate,mul_one,cmean_real,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  refine he.trans ((T.integrate_bound c d _ U hu ?_).trans_eq ?_)
  · intro r hr
    rcases hr with rfl|hr
    · unfold U block
      rw [ind_of_true rfl,one_mul]
      simp only [mul_one]
      exact (T.unweighted h.symm h.size hn hs c).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp) hm)
    have hne : r ≠ 0 := by rintro rfl; simp at hr
    rw [show U r = τ*T.mass by simp [U,hne]]
    exact T.small h (fun _ => norm_one.le) (hs.decays hr c)
  · have hi : (∑ r : ZMod q, ind (r = 0)) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_univ _) (fun _ _ hr => ind_of_false hr),ind_of_true rfl]
    unfold U
    rw [← sum_mul,sum_add_distrib,← sum_mul,hi,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    ring

end Test

end Bernoulli.Orbit
