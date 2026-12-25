module

public import Bernoulli.AtomSum
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quantitative choices for integer coefficients

For sufficiently large `n` we allow every coefficient of magnitude at most
`2^(⌊√n / 2²⁰⌋)`. At this scale the two selected sets are short enough for
the cost of their arbitrary entries to be absorbed. No enumeration is used.
-/

@[expose] public section

namespace Bernoulli

open Finset Filter Topology

/-- Exponent of the integer height bound. -/
def heightBits (n : ℕ) : ℕ := n.sqrt / 1048576

/-- The integer height cutoff, exponential in the square root of the order. -/
def height (n : ℕ) : ℕ := 2 ^ heightBits n

/-- Alphabet of integers of absolute value at most `M`. -/
def box (M : ℕ) : Finset ℤ := Icc (-(M:ℤ)) (M:ℤ)

@[simp] theorem mem_box {x : ℤ} {M : ℕ} : x ∈ box M ↔ |x| ≤ (M:ℤ) := by
  rw [box,mem_Icc,abs_le]

@[simp] theorem card_box (M : ℕ) : #(box M) = 2*M+1 := by
  rw [box,Int.card_Icc]
  omega

@[simp] theorem zero_box (M : ℕ) : (0 : ℤ) ∈ box M := by simp

theorem walk_box {ι : Type} [Fintype ι] {v : ι → ℤ} {M : ℕ}
    (hv : ∀ i, v i ∈ box M) (x : ι → Bool) :
    walk v univ x ∈ box (Fintype.card ι * M) := by
  rw [mem_box,walk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, (M:ℤ) := by
      apply sum_le_sum
      intro i _
      cases x i
      · simp
      · exact mem_box.mp (hv i)
    _ = _ := by simp

/-- Batch length for a fixed factor reduction in collision probability. -/
def batch : ℕ := 67108864

theorem rate_batch : rate ^ batch ≤ 1/2 := by
  have h : 1 + (batch:ℝ) * (rate⁻¹ - 1) ≤ (1 + (rate⁻¹ - 1)) ^ batch :=
    one_add_mul_le_pow (by norm_num [rate]) _
  rw [add_sub_cancel,inv_pow] at h
  have hp : 0 < rate ^ batch := pow_pos rate_pos _
  have h' : (2:ℝ) ≤ (rate ^ batch)⁻¹ :=
    le_trans (by norm_num [rate,batch]) h
  rw [← one_div,le_div_iff₀ hp] at h'
  linarith only [h']

/-- Maximum allowed size of one selected set, for height `2^m`. -/
def seedSize (m : ℕ) : ℕ := batch * (2*m+2)

theorem collision_box {n m : ℕ} (hn : n ≤ 2^m) {v : Fin n → ℤ}
    (hv : ∀ i, v i ∈ box (2^m)) : rate ^ seedSize m < collision (walk v univ) := by
  have he := collision_card (walk v univ) (walk_box hv)
  rw [card_box,Fintype.card_fin] at he
  have hnat : 2 * (n * 2^m) + 1 < 2^(2*m+2) := by
    rw [pow_add, two_mul m, pow_add]
    have hp : 0 < (2:ℕ)^m := by positivity
    nlinarith [Nat.mul_le_mul_right (2^m) hn]
  have hsize : (((2 * (n * 2^m) + 1 : ℕ)):ℝ) < 2^(2*m+2) := by exact_mod_cast hnat
  rw [seedSize,pow_mul]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (pow_nonneg rate_pos.le _) rate_batch _) ?_
  rw [div_pow,one_pow,div_lt_iff₀ (by positivity),mul_comm (collision _)]
  have hp : 0 < collision (walk v univ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ)
      (2 * (n * 2^m) + 1)) h
    linarith only [hh,he]
  exact he.trans_lt (mul_lt_mul_of_pos_right hsize hp)

theorem seed_cost {n m : ℕ} (hn : 68719476736 * (m+2)^2 ≤ n) :
    2 * seedSize m ≤ n/128 ∧ 4 * seedSize m ≤ n ∧
    (#(box (2^m)))^(2 * seedSize m) ≤ 2^n := by
  have hs : 128 * (2 * seedSize m) ≤ n := by
    unfold seedSize batch
    nlinarith
  refine ⟨by omega,by omega,?_⟩
  have ha : #(box (2^m)) ≤ 2^(m+2) := by
    rw [card_box,pow_add]
    have : 0 < (2:ℕ)^m := by positivity
    omega
  refine (Nat.pow_le_pow_left ha _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold seedSize batch; nlinarith)

theorem heightBits_tendsto : Tendsto heightBits atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((1048576*b)^2)] with n hn
  rw [heightBits]
  have : 1048576*b ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rwa [← sq])
  omega

theorem eventual_height_parameters :
    ∀ᶠ n in atTop, 68719476736 * (heightBits n+2)^2 ≤ n ∧ n ≤ height n := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (4398046511104:ℝ)
  rw [mul_zero] at ht
  have he : ∀ᶠ m : ℕ in atTop, 4398046511104 * m^2 ≤ 2^m := by
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with m hm
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,← mul_div_assoc,div_lt_iff₀ (by positivity),
      one_mul] at hm
    exact_mod_cast hm.le
  filter_upwards [heightBits_tendsto.eventually he, heightBits_tendsto.eventually
    (eventually_ge_atTop 1)] with n hpow hmin
  have hl : 1048576 * heightBits n ≤ n.sqrt := by unfold heightBits; omega
  have hu : n.sqrt + 1 ≤ 2097152 * heightBits n := by unfold heightBits at *; omega
  constructor
  · refine le_trans ?_ (Nat.sqrt_le' n)
    have hs := Nat.pow_le_pow_left hl 2
    nlinarith
  · exact (Nat.lt_succ_sqrt' n).le.trans ((Nat.pow_le_pow_left hu 2).trans
      (by rw [mul_pow]; exact hpow))

end Bernoulli
