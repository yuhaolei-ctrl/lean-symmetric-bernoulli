module

public import Bernoulli.TestWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound on the normalization without a modulus loss
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

open Matrix Profile

omit [NeZero q] in
theorem pairing_mul (a : ZMod q) (v : Fin n → ZMod q) (x : Fin n → ℤ) :
    a * pairing v x = pairing (a • v) x := by
  rw [pairing_eq,pairing_eq,dotProduct_smul,smul_eq_mul]

def orbitMap (v : Fin n → ZMod q) : ZMod q →+ (Fin n → ZMod q) where
  toFun x := x • v
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

theorem weight_unit {a : ZMod q} (ha : a • v = 0) (U : Parity.Grid (Fin n)) (l : ℕ) :
    weight v U l a = 1 := by
  have he (i : Checks n l) : half (phase v U l a i) = 1 := by
    rw [phase,pairing_mul,ha,pairing_eq,dotProduct_zero]
    norm_num [half]
  simp [weight,fan,he]

theorem weight_floor (w : Scale n l u) {A : Sample (Fin n)} (hA : ¬BitSingular A)
    (hv : v ∈ nullGroup q A) (U : Parity.Grid (Fin n)) :
    exp (-(n:ℝ)*l) ≤ mean (weight v U l) := by
  classical
  let f := orbitMap v
  let : Fintype f.range := f.fintypeRange
  have hs : f.range ≤ nullGroup q A := by
    rintro y ⟨a,rfl⟩
    change a • v ∈ nullGroup q A
    rw [mem_nullGroup,mulVec_smul,mem_nullGroup.mp hv,smul_zero]
  have ht : log (Nat.card f.range) ≤ (n:ℝ)*l :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (AddSubgroup.card_le_of_le hs))).trans (det_budget w.window hA q)
  have hl : exp (-(n:ℝ)*l) ≤ 1 / (Nat.card f.range:ℝ) := by
    rw [neg_mul,exp_neg,← one_div]
    have hp : (0:ℝ) < Nat.card f.range := Nat.cast_pos.mpr Nat.card_pos
    exact one_div_le_one_div_of_le hp ((log_le_iff_le_exp hp).mp ht)
  rw [← prob_fixed (0 : f.range),prob_eq_mean,← Spectrum.mean_surjection f.rangeRestrict
    f.rangeRestrict_surjective] at hl
  refine hl.trans (mean_mono ?_)
  intro a
  by_cases ha : (0 : f.range) = f.rangeRestrict a
  · have he : a • v = 0 := congrArg Subtype.val ha.symm
    rw [ind_of_true ha,weight_unit he]
  · rw [ind_of_false ha]
    exact weight_nonneg _ _ _ _

end Bernoulli.Cube
