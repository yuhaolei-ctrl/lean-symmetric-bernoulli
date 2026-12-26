module

public import Bernoulli.ReducedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy and special coordinate bounds for the three point construction
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
open Bernoulli.Exchange Bernoulli.Frame
variable {e : Transfer.Triple n ≃ Pos n} {p t₀ : Pos n} {b₀ : Fin n → ℝ}
set_option maxHeartbeats 500000
open Bernoulli.Plane
variable {P Q : Point n}

theorem Range.increase (hR : Range n K τ) (a : ℕ) :
    100 * K^a ≤ K^(a+1) := by
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hR.big (pow_nonneg hR.pos.le _)

theorem Range.afford (hR : Range n K τ) {l : ℕ} (hl : l ≤ 499) :
    K^l * sizeR n ≤ K^500 * n := by
  have hp := hR.pos
  have hn : sizeR n ≤ 100 * n := by unfold sizeR; linarith only [hR.n100]
  refine (mul_le_mul_of_nonneg_left hn (pow_nonneg hp.le _)).trans ?_
  rw [← mul_assoc,mul_comm _ (100:ℝ)]
  exact mul_le_mul_of_nonneg_right ((hR.increase _).trans (hR.pow (by omega))) (Nat.cast_nonneg _)

theorem Range.axis_energy (hR : Range n K τ) (hv : rms v ≤ K^205) :
    energy v ≤ K^500 * n := by
  rw [rms_energy]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rms_nn _) hv 2)
    (size_pos _).le).trans ?_
  rw [← pow_mul]
  exact hR.afford (by decide)

theorem Range.row_bound (hR : Range n K τ) (hv : rms v ≤ K^205)
    (A : Sample (Pos n)) (i : Pos n) :
    |(bits A *ᵥ v) i| ≤ K^500 * n := by
  have he : energy (bits A i) ≤ sizeR n := by
    rw [← card_pos_real]
    exact Bulk.bit_energy (row i A)
  have hx : rms (bits A i) ≤ 1 :=
    rms_bound zero_le_one (by rw [one_pow,one_mul]; exact he)
  refine (abs_dot_norm (bits A i) v).trans ?_
  have hp := hR.pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hx hv (rms_nn _) zero_le_one)
    (size_pos _).le).trans ?_
  rw [one_mul]
  exact hR.afford (by decide)

theorem Regular.inv_bound (hi : Regular K u i) (hk : 0 < K) : |(u i)⁻¹| ≤ K := by
  rw [abs_inv,← one_div,div_le_iff₀ (abs_pos.mpr (hi.ne hk))]
  exact hi.weight hk

theorem Data.frame_solution (H : Data A u) (hh : u (head e) ≠ 0) (i : Idx n) :
    u (e (inr i)) = -u (head e) * (extra A e).z i :=
  congrFun (tail_eq_solve (A := relabel e A) (H.frame_inv hh) (mem_null_relabel e H.kernel)) i

theorem Data.frame_light (H : Data A u) (hR : Range n K τ)
    (hh : Regular K u (head e)) :
    Transfer.Light (frame A e) (rowAt A e) := by
  have hin := hh.ne hR.pos
  refine ⟨H.frame_fits hin,?_⟩
  have ht := energy_pivot (A := relabel e A) (H.frame_inv hin) (mem_null_relabel e H.kernel)
  rw [energy_comp,H.length] at ht
  change sizeR n = u (head e)^2 * (1+energy (extra A e).z) at ht
  have he : 1+energy (extra A e).z ≤ K^2 * sizeR n := by
    rw [ht,← mul_assoc]
    exact le_mul_of_one_le_left (by linarith only [energy_nonneg (extra A e).z]) (hh.squared hR.pos)
  have hn : K^2 ≤ (n:ℝ) := (hR.pow (by decide : 2 ≤ 10)).trans hR.large
  have hb := he.trans (mul_le_mul_of_nonneg_right hn (size_pos n).le)
  change energy (extra A e).z ≤ (Fintype.card (Idx n):ℝ)^2
  rw [idx_card,Nat.cast_add,Nat.cast_ofNat]
  rw [sizeR] at hb
  linarith only [hb,hR.n100]

end Bernoulli.Pole
