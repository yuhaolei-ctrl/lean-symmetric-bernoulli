module

public import Bernoulli.KeySum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The square-root scale up to a power of the binary length
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b m k n l u : ℕ}

open Parity

def precision (l u : ℕ) := l / 2 - 4*u

theorem below (w : Window n l u) :
    4^(precision l u) * 2^(8*u) ≤ 2*n := by
  have := w.linear
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by unfold precision; omega :
    2*precision l u+8*u ≤ l)).trans w.lo

theorem above (w : Window n l u) :
    n ≤ (2^precision l u * 2^(5*u))^2 := by
  have := w.small
  rw [← pow_add,← pow_mul]
  exact w.hi.le.trans (Nat.pow_le_pow_right (by decide) (by unfold precision; omega))

theorem room (w : Window n l u) (hm : 0 < m) (hm' : m * 2^(3*u) ≤ n) :
    2*kept m (precision l u) * 2^u ≤ n := by
  have h := w.small
  have h1 : 4*seedSize m * 2^u ≤ n := by
    calc
      _ ≤ 2^30*m*2^u := Nat.mul_le_mul_right _ (by unfold seedSize batch; omega)
      _ = m*2^(30+u) := by rw [pow_add]; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show 30+u ≤ 3*u by omega))).trans hm'
  have h2 : 4*(4*4^(precision l u)*precision l u)*2^u ≤ n := by
    have he : precision l u ≤ 2^u := le_trans (by unfold precision; omega : precision l u ≤ l) w.mid
    have hl : 2 * (4*(4*4^(precision l u)*precision l u)*2^u) ≤ 2*n := by
      calc
        _ = 2^5*4^(precision l u)*precision l u*2^u := by ring
        _ ≤ 2^5*4^(precision l u)*2^u*2^u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
        _ = 4^(precision l u)*2^(5+u+u) := by rw [pow_add,pow_add]; ring
        _ ≤ _ := (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
            (show 5+u+u ≤ 8*u by omega))).trans (below w)
    omega
  unfold kept
  have ht := Nat.add_le_add h1 h2
  rw [show 4 * seedSize m * 2 ^ u + 4 * (4 * 4 ^ precision l u * precision l u) * 2 ^ u =
    2 * (2 * (seedSize m + 4 * 4 ^ precision l u * precision l u) * 2 ^ u) by ring] at ht
  omega

theorem collisions  (hn : Fintype.card ι ≤ 2^m) {v : ι → ℤ}
    (hv : ∀ i, v i ∈ box (2^m)) : rate ^ seedSize m < collision (walk v univ) := by
  have he := collision_card (walk v univ) (walk_box hv)
  rw [card_box] at he
  have hnat : 2 * (Fintype.card ι * 2^m) + 1 < 2^(2*m+2) := by
    rw [pow_add, two_mul m, pow_add]
    have hp : 0 < (2:ℕ)^m := by positivity
    nlinarith [Nat.mul_le_mul_right (2^m) hn]
  have hsize : (((2 * (Fintype.card ι * 2^m) + 1 : ℕ)):ℝ) < 2^(2*m+2) := by exact_mod_cast hnat
  rw [seedSize,pow_mul]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (pow_nonneg rate_pos.le _) rate_batch _) ?_
  rw [div_pow,one_pow,div_lt_iff₀ (by positivity),mul_comm (collision _)]
  have hp : 0 < collision (walk v univ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ)
      (2 * (Fintype.card ι * 2^m) + 1)) h
    linarith only [hh,he]
  exact he.trans_lt (mul_lt_mul_of_pos_right hsize hp)

theorem refined_sum
    (w : Window (Fintype.card ι) l u) (hm : 0 < m) (hm' : m * 2^(3*u) ≤ Fintype.card ι)
    (hu : Fintype.card ι ≤ 2^m)
    (V : Finset (ι → ℤ)) (z : (ι → ℤ) → ι → ℤ)
    (hb : ∀ v ∈ V, ∀ i, |v i| ≤ ((2^m:ℕ):ℤ))
    (hs : ∀ v ∈ V, Outside (Fintype.card ι / 2^u) v) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤
      (512 / 2^precision l u:ℝ)^Fintype.card ι := by
  let b := precision l u
  have h := room w hm hm'
  have h' : 2*kept m b ≤ Fintype.card ι :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^u)).trans h
  have hk : 40000*m ≤ kept m b := by unfold kept seedSize batch; omega
  have hc : 2*kept m b * b ≤ Fintype.card ι :=
    (Nat.mul_le_mul_left _ ((show b ≤ l by unfold b precision; omega).trans w.mid)).trans h
  obtain ⟨q,hq,hf,hM⟩ := field_exists hm
  have : Fact q.Prime := ⟨hq⟩
  exact (key_sum hf h' hk hM V z (fun v hv i => mem_box.mpr (hb v hv i))
    (fun v hv => collisions hu (fun i => mem_box.mpr (hb v hv i)))
    (fun v hv S hS => hs v hv S
      (hS.trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^u)).mpr h)))).trans
    (key_cost (by omega) h' hc)

end Bernoulli.Arc
