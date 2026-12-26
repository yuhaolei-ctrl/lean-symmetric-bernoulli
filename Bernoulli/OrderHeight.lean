module

public import Bernoulli.ExtendRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Each extra dimension costs at most one short relation
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open Matrix
variable {A : Sample (Fin n)} {η : Fin n → Fin n → ℤ}

theorem order_height {b : ℝ} (hb : 0 ≤ b) (ha : ¬ BitSingular A)
    {z : Fin n → ZMod q} (hz : z ∈ Profile.nullGroup q A)
    (he : ∀ i, pairing v (η i) = z i)
    (hs : ∀ i, η i ∈ V) (hc : ∀ i, lengthSq (combine A η i) ≤ exp b)
    (hh : U ≤ (pairing v).ker) (hu : U ≤ V) :
    2*log (addOrderOf z) ≤ logSq U + ((finrank ℤ V:ℝ)-finrank ℤ U)*b := by
  induction d : finrank ℤ V - finrank ℤ U using Nat.strong_induction_on generalizing U with
  | h m ih =>
    obtain ⟨W,hw,hw',hr,_⟩ := enlarge U
    by_cases ht : ∀ i, η i ∈ W
    · obtain ⟨a,ha',hl,hk⟩ := killed_enlargement hh hw hr ht
      have hd : addOrderOf z ∣ a := by
        rw [addOrderOf_dvd_iff_nsmul_eq_zero]
        exact funext fun i => by rw [Pi.smul_apply,← he]; exact hk i
      have hl' := log_le_log (Nat.cast_pos.mpr (addOrderOf_pos _))
        (Nat.cast_le.mpr (Nat.le_of_dvd ha' hd))
      have hg := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr
        (Submodule.finrank_mono hu))) hb
      linarith only [hl,hl',hg]
    obtain ⟨i,hi⟩ := not_forall.mp ht
    obtain ⟨f,hf,hn⟩ := hw' _ hi
    obtain ⟨j,hj⟩ := combine_detect ha hn
    let x := combine A η j
    have hv : grow U x ≤ V := sup_le hu (span_le.mpr (Set.singleton_subset_iff.mpr
      (V.sum_mem fun k _ => V.smul_mem _ (hs k))))
    have hk : grow U x ≤ (pairing v).ker := sup_le hh (span_le.mpr (Set.singleton_subset_iff.mpr
      (combine_killed hz he j)))
    have ht : finrank ℤ (grow U x) = finrank ℤ U + 1 := grow_rank f (hw.trans hf) hj
    have hd := Submodule.finrank_mono hv
    have hg := ih _ (by omega : finrank ℤ V - finrank ℤ (grow U x) < m) hk hv rfl
    rw [ht,Nat.cast_add,Nat.cast_one] at hg
    have hm : logSq (grow U x) ≤ logSq U + b := append_cost (hw.trans hf) hj (hc j)
    linarith only [hg,hm]

theorem combine_box {H : ℕ} (he : ∀ i j, |η i j| ≤ (H:ℤ)) (i j : Fin n) :
    |combine A η i j| ≤ ((n*H:ℕ):ℤ) := by
  rw [combine,Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (k : Fin n) (_ : k ∈ (univ : Finset (Fin n))) :
      |(intBits A i k • η k) j| ≤ (H:ℤ) := by
    rw [Pi.smul_apply,smul_eq_mul,intBits,Matrix.of_apply]
    cases A s(i,k) <;> simp [he]
  exact (sum_le_sum h).trans_eq (by simp)

theorem box_sq {x : Fin n → ℤ} {H : ℕ} (hx : ∀ i, |x i| ≤ (H:ℤ)) :
    lengthSq x ≤ n*(H:ℝ)^2 := by
  have h (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      realVec x i * realVec x i ≤ (H:ℝ)^2 := by
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by unfold realVec; exact_mod_cast hx i) _
  exact (sum_le_sum h).trans_eq (by simp)

end Bernoulli.Cube
