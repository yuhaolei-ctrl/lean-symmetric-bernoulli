module

public import Bernoulli.GridEntropy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A height bound for a packed lattice

The number of digit words pays for the large factor 2^m in their
radius. Only the entropy deficit of the individual digits enters
the final bound.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module

theorem width_radius (K b m r : ℕ) (hr : r ≤ 2^m) :
    width r K (radius K b m) ≤ 2^m * 2^(20*b) * (8*K+1) := by
  have hh : 1 ≤ (2:ℕ)^(20*b) := Nat.one_le_pow _ _ (by decide)
  have hl : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  have hu : r ≤ 2^m * 2^(20*b) := hr.trans (Nat.le_mul_of_pos_right _ hh)
  unfold width radius
  nlinarith only [Nat.mul_le_mul_right K hu,Nat.mul_le_mul hl hh]

theorem log_div_count {n r d w : ℕ} {a : ℤ} (ha : 0 < a)
    (hr : 0 < r) (hn : r ≤ n) (hd : 0 < d) (_hw : 0 < w)
    (h : a ≤ (n.choose r:ℤ) * ((w^r/d:ℕ):ℤ)^2) :
    Real.log (a:ℝ) ≤ r * (1 + Real.log ((n:ℝ)/r)) +
      2 * (r * Real.log (w:ℝ) - Real.log (d:ℝ)) := by
  have ht : 0 < n.choose r := Nat.choose_pos hn
  have hb : 0 < w^r/d := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf] at h
    simp at h
    omega
  have h1 := Real.log_le_log (show 0 < (a:ℝ) by positivity)
    (show (a:ℝ) ≤ (n.choose r:ℝ) * ((w^r/d:ℕ):ℝ)^2 by
      simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr h)
  have h2 := Real.log_le_log (show (0:ℝ) < ((w^r/d:ℕ):ℝ)*(d:ℝ) by positivity)
    (show ((w^r/d:ℕ):ℝ)*(d:ℝ) ≤ (w:ℝ)^r by exact_mod_cast Nat.div_mul_le_self (w^r) d)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h1 h2
  push_cast at h1
  linarith only [h1,h2,choose_log n r hr hn]

noncomputable def heightCost (n r K b m : ℕ) : ℝ :=
  r * (1 + Real.log ((n:ℝ)/r)) +
  2 * (r * (20*b*Real.log 2 + Real.log (8*(K:ℝ)+1)) +
    m * ((1/2:ℝ)^b * (r * Real.log 2) + 2^(20*b)))

variable {I J : Type} [Fintype I] {K b m : ℕ} {S : Set J} {x : J → I → ℤ}

noncomputable def logSq (L : Grid I) := Real.log (sqvol L:ℝ)

theorem packed_height (hx : ∀ j i, |x j i| ≤ (K:ℤ)) (hs : Packed (lattice x S) K b)
    (hr : 0 < finrank ℤ (lattice x S)) (hm : Fintype.card I ≤ 2^m) :
    logSq (lattice x S) ≤ heightCost (Fintype.card I) (finrank ℤ (lattice x S)) K b m := by
  let L := lattice x S
  let r := finrank ℤ L
  let w := width r K (radius K b m)
  obtain ⟨U,hU,hU',v,hi,hb,he⟩ := hs m
  have hn : r ≤ Fintype.card I := grid_le L
  have hw : 0 < w := Nat.succ_pos _
  have h := log_div_count (sqvol_pos L) hr hn Nat.card_pos hw (packed_det hx v hi hb)
  have hl := Real.log_le_log (show (0:ℝ) < w by positivity)
    (Nat.cast_le.mpr (width_radius K b m r (hn.trans hm)))
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  change (m:ℝ) * digitLog r b ≤ Real.log (Nat.card U:ℝ) at he
  change Real.log (sqvol L:ℝ) ≤ heightCost (Fintype.card I) r K b m
  unfold digitLog at he
  unfold heightCost
  linarith only [h,he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)]

end Bernoulli.Parity
