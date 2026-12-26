module

public import Bernoulli.SparseTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sparse two-interval grid is unlikely to contain a witness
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
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}

theorem thin_census (hd : Cheap δ 1 (1/32)) (n : ℕ) :
    (#(thin (Fin n) δ):ℝ) ≤ exp ((1/32)*n) := by
  simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using hd n

theorem grid_cost (hh : 0 < h) (hρ : ρ ≤ 1/4) (hδ : δ ≤ 1/4) (hd : Cheap δ 1 (1/32))
    (hm : M ≤ n) (hR : R ∈ thin (Fin n) ρ) :
    prob (fun B => ∃ S ∈ thin (Fin n) δ, SparseTest M h R S B) ≤
      ((n:ℝ)+1)^8 * ((4096:ℝ)*M)^#R * exp (-(2*(1/32)*n)) := by
  have hf (S) (hS : S ∈ thin (Fin n) δ) :
      prob (SparseTest M h R S) ≤ ((4096:ℝ)*M)^#R *
        (((n:ℝ)+1)^4 * (((n:ℝ)+1)^4 * exp (-((n:ℝ)/8)))) := by
    have hc : (#(supported R M):ℝ) ≤ ((4096:ℝ)*M)^#R := by exact_mod_cast supported_card R M
    refine (test_estimate hh M R S).trans ?_
    exact mul_le_mul hc (mul_le_mul (grid_size n M hm)
      (mul_le_mul (grid_size n M hm) (test_gain hρ hδ hR hS) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)
  refine (prob_union_le (thin (Fin n) δ) (fun S => SparseTest M h R S) _ hf).trans ?_
  refine (mul_le_mul_of_nonneg_right (thin_census hd n) (by positivity)).trans ?_
  have he : exp ((1/32)*(n:ℝ)) * exp (-((n:ℝ)/8)) ≤ exp (-(2*(1/32)*n)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ ((n:ℝ)+1)^8 * ((4096:ℝ)*M)^#R))
  exact le_of_eq (by ring)

def Detect (ρ δ h : ℝ) (M : ℕ) (B : Sample (Fin n)) :=
  ∃ R ∈ thin (Fin n) ρ, ∃ S ∈ thin (Fin n) δ, SparseTest M h R S B

theorem detect_small (hd : Cheap δ 1 (1/32)) (hδ : δ ≤ 1/4) (hh : 0 < h) (hm : 0 < M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧
      Small (fun n => prob (Detect (n := n) ρ δ h M)) := by
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  obtain ⟨ρ,hρ,hρ',hf⟩ := choose_density (by norm_num : (0:ℝ) < 1/32)
    (by norm_num) (by linarith : (1:ℝ) ≤ 4096*M)
  refine ⟨ρ,hρ,hρ',thin_union (P := fun n R B =>
    ∃ S ∈ thin (Fin n) δ, SparseTest M h R S B) (by norm_num : (0:ℝ) < 1/32)
    (by decide : 8 ≤ 1000000) hf ?_⟩
  filter_upwards [eventually_ge_atTop M] with n hn R hR
  exact grid_cost hh hρ' hδ hd hn hR

end Bernoulli.Gap
