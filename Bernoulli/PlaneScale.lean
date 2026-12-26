module

public import Bernoulli.PlaneCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic coordinates relative to a retained point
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

noncomputable def shade (α β : ℝ) : ℤ := ⌊2*(log β-log α)⌋

theorem shade_close (hp : 0 < α) (hq : 0 < β) (he : shade δ α = shade δ β) :
    α ≤ 2*β := by
  rw [← log_le_log_iff hp (by positivity),Real.log_mul (by norm_num) hq.ne']
  have hh := Int.lt_floor_add_one (2*(log α-log δ))
  unfold shade at he
  rw [he] at hh
  linarith only [hh,Int.floor_le (2*(log β-log δ)),log_two_gt_d9]

theorem log_bound (w : Window n l u) (hk : Budget n K)
    (ha : 0 < α) (hb : 0 < β) (he : α ≤ (4*K)*((n:ℝ)+1)^100*β) :
    log α - log β ≤ 104*l := by
  have ht : 4*K ≤ ((n:ℝ)+1)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [hk.large,hk.small]) (by linarith only [hk.small])
      hk.pos.le (by positivity)
  have hu : α ≤ ((n:ℝ)+1)^102*β := by
    refine he.trans (mul_le_mul_of_nonneg_right ?_ hb.le)
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((n:ℝ)+1)^100)).trans_eq
      (pow_add _ 2 100).symm
  have hh := log_le_log ha hu
  rw [Real.log_mul (by positivity) hb.ne',log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,w.log_upper,Nat.cast_nonneg (α := ℝ) l]

theorem shade_mem (w : Window n l u) (hk : Budget n K)
    (ha : 0 < α) (hb : 0 < β)
    (he : α ≤ (4*K)*((n:ℝ)+1)^100*β) (he' : β ≤ (4*K)*((n:ℝ)+1)^100*α) :
    shade α β ∈ box (210*l+1) := by
  rw [mem_box,← Int.cast_le (R := ℝ),Int.cast_abs,shade,abs_le]
  push_cast
  constructor <;> linarith only [log_bound w hk ha hb he,log_bound w hk hb ha he',
    Int.floor_le (2*(log β-log α)),Int.lt_floor_add_one (2*(log β-log α)),
    Nat.cast_nonneg (α := ℝ) l]

theorem coordinate_le (ha : 0 ≤ α) (hb : 0 < β) (he : 0 < S)
    (hle : S ≤ β*δ*((n:ℝ)+1)^100) (hub : α*δ ≤ 4*(K*S)) :
    α ≤ (4*K)*((n:ℝ)+1)^100*β := by
  have hl : 0 ≤ ((n:ℝ)+1)^100 := by positivity
  generalize ((n:ℝ)+1)^100 = A at hl hle ⊢
  apply le_of_mul_le_mul_right _ he
  calc
    _ ≤ α*(β*δ*A) := mul_le_mul_of_nonneg_left hle ha
    _ = (α*δ)*(β*A) := by ring
    _ ≤ (4*(K*S))*(β*A) := mul_le_mul_of_nonneg_right hub (by positivity)
    _ = _ := by ring

end Bernoulli.Plane
