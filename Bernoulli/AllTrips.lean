module

public import Bernoulli.TargetTrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing over the terminal corner and ordinary columns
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

noncomputable def total (n : ℕ) : ℝ := Nat.card (Sample (Idx n))
noncomputable def unitCost : ℝ := 8*(144*exp 17)
noncomputable def codeCost (K : ℝ) := 4*(4*K^2+1)
noncomputable def expenseAt (n l M p : ℕ) :=
  (visits l M:ℝ) * (unitCost / (p:ℝ)^2) * total n

theorem total_pos (n : ℕ) : 0 < total n := Nat.cast_pos.mpr Nat.card_pos
theorem unitCost_pos : 0 < unitCost := by unfold unitCost; positivity
theorem codeCost_pos (K : ℝ) : 0 < codeCost K := by unfold codeCost; positivity

theorem codes_bound (n : ℕ) (K : ℝ) : (#(codes n K):ℝ) ≤ codeCost K * (n+1) := by
  rw [codes,card_product,card_product,card_box,card_univ,Fintype.card_bool,codeCost]
  push_cast
  have he : (width n K:ℝ) ≤ 2*K^2*n := Nat.floor_le (by positivity)
  linarith only [he,sq_nonneg K,Nat.cast_nonneg (α := ℝ) n]

theorem trips_code (hk : Budget n K) (hw : Window n l u) (ht : Terminal t H)
    (hp : p = 1 ∨ p.Prime) (hl : p ≤ limit (n+1) t)
    (hh : ∀ r ∈ Zs, Travels r H l u v K M p) (hb : B ∈ codes n K)
    (hc : ∀ r ∈ Zs, r.info = B) : (#Zs:ℝ) ≤ expenseAt n l M p := by
  classical
  have hd := ht B.1 B.2.1 B.2.2 (label_width hk hb)
  let F := fun w => ind (Exchange.Outside H w) * mass p (readTable B w)
  have he : mean F ≤ unitCost / (p:ℝ)^2 := hd.weight p hp hl
  have hu : ∑ w, F w ≤ unitCost / (p:ℝ)^2 * total n := by
    have h1 := (div_le_iff₀ (by exact Nat.cast_pos.mpr Nat.card_pos :
      0 < (Nat.card (Base (Fin n)):ℝ))).mp he
    exact h1.trans (mul_le_mul_of_nonneg_left (data_smaller n) (div_nonneg
      unitCost_pos.le (sq_nonneg _)))
  have hm : Set.MapsTo (Trip.data (n := n)) ↑Zs ↑(univ : Finset (Base (Fin n))) := by
    intro r _
    exact mem_univ _
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum,expenseAt,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  exact sum_le_sum fun w _ => trips_at hk hw (fun _ hr => hh _ (mem_filter.mp hr).1)
    (fun _ hr => hc _ (mem_filter.mp hr).1) (w := w) (fun _ hr => (mem_filter.mp hr).2)
    (hd.finite w)

theorem all_trips (hk : Budget n K) (hw : Window n l u) (ht : Terminal t H)
    (hp : p = 1 ∨ p.Prime) (hl : p ≤ limit (n+1) t)
    (hh : ∀ r ∈ Zs, Travels r H l u v K M p) :
    (#Zs:ℝ) ≤ codeCost K * (n+1) * expenseAt n l M p := by
  classical
  have hm : Set.MapsTo (Trip.info (n := n)) ↑Zs (codes n K) := fun _ hr => (hh _ hr).code
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  have he : 0 ≤ expenseAt n l M p := by
    unfold expenseAt
    have := unitCost_pos
    have := total_pos n
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (codes_bound n K) he)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun b hb => trips_code hk hw ht hp hl (fun _ hr => hh _ (mem_filter.mp hr).1)
    hb (fun _ hr => (mem_filter.mp hr).2)

end Bernoulli.Plane
