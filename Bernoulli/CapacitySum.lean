module

public import Bernoulli.LayerCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the capacities over all passing sources and scales
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}
variable {Z W' : Vec n} {i' j' : Idx n}
variable {U V' : MapR n}
variable {γ : Gauge X} {α β ε δ : ℝ} {M : ℕ}
variable {ζ : ℤ × ℤ}
variable {b₀ : Bool}
variable {r s : Trip n} {B : Label} {w : Base (Fin n)} {Zs : Finset (Trip n)}
open Bernoulli.Profile
variable {L₀ : Form n} {T₀ : MapR n} {a₁ a₂ : Idx n → ℤ}
variable {d₀ : ℕ}
variable {o : Source n} {Z : Finset (Source n)}

theorem pick_layer (ho : Active o H l u v) (hz : Zone n l u) (h : 0 < capacity K o) :
    ∃ j ∈ range (10*slots n u 1), Layer o H l u v K (2^j) := by
  let j := Nat.log 2 (capacity K o)
  have h1 : 2^j ≤ capacity K o := Nat.pow_log_le_self 2 h.ne'
  have h2 : capacity K o < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at h2
  refine ⟨j,mem_range.mpr ?_,ho,h1,h2.le⟩
  have hh : (2:ℝ)^j ≤ exp (4*band n u 1) :=
    (by exact_mod_cast h1 : (2:ℝ)^j ≤ capacity K o).trans (capacity_bound ho.pass hz K)
  rw [← log_le_iff_le_exp (by positivity),log_pow] at hh
  suffices (j:ℝ) < 10*slots n u 1 by exact_mod_cast this
  linarith only [hh,band_lt n u 1,hz.big_band (i := 1) (by decide),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j),
    Nat.cast_nonneg (α := ℝ) j]

noncomputable def sumCost (n l u : ℕ) (K : ℝ) := 10 * band n u 1 * layerCost n l K

theorem capacity_sum (hZ : ∀ o ∈ Z, Active o H l u v) (hw : Tower n l u v t)
    (hk : Budget n K) (ht : Terminal t H) :
    ∑ o ∈ Z, (capacity K o:ℝ) ≤ sumCost n l u K := by
  classical
  let V := fun j : ℕ => Z.filter (fun o => Layer o H l u v K (2^j))
  let price := fun j o => if o ∈ V j then (capacity K o:ℝ) else 0
  let J := range (10*slots n u 1)
  have he (j) : ∑ o ∈ Z, price j o ≤ layerCost n l K := by
    have hh : ∀ o ∈ V j, Layer o H l u v K (2^j) := fun _ ho => (mem_filter.mp ho).2
    have hu : Z.filter (fun o => o ∈ V j) = V j := by
      ext o
      rw [mem_filter,and_iff_right_of_imp (fun h => (mem_filter.mp h).1)]
    unfold price
    rw [← sum_filter,hu]
    exact layer_cost hh hw hk ht (by positivity)
  have hi (o) (ho : o ∈ Z) : (capacity K o:ℝ) ≤ ∑ j ∈ J, price j o := by
    have hh (j : ℕ) (_ : j ∈ J) : 0 ≤ price j o := by unfold price; split <;> positivity
    by_cases hm : 0 < capacity K o
    · obtain ⟨j,hj,hf⟩ := pick_layer (hZ _ ho) hw.first hm
      have hc : o ∈ V j := mem_filter.mpr ⟨ho,hf⟩
      refine le_trans ?_ (single_le_sum hh hj)
      unfold price
      rw [ite_eq_left hc]
    rw [Nat.eq_zero_of_not_pos hm,Nat.cast_zero]
    exact sum_nonneg hh
  refine (sum_le_sum hi).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => he j)).trans ?_
  unfold J
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat,sumCost]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (slots_le _ _ _) (by norm_num))
    (layerCost_pos _ _ _).le

end Bernoulli.Plane
