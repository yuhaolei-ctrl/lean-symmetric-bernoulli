module

public import Bernoulli.RecoverBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating a low-height lattice from a short tuple of ternary vectors
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}

noncomputable def recover (u : ℕ) (x : Fin (seeds n u) → Fin n → ℤ) :=
  Parity.minimum (span ℤ (Set.range x)) (level u)

structure Close (u : ℕ) (U V : Parity.Grid (Fin n)) : Prop where
  height : logSq U ≤ 2*n*(u:ℝ)^6
  meet : logSq (U ⊓ V) ≤ 3*n*(u:ℝ)^6
  loss : ((finrank ℤ U:ℝ)-finrank ℤ (U ⊓ V : Parity.Grid (Fin n))) * (u:ℝ)^5 ≤ 500*n

theorem recovered_close (w : Scale n l u) {x : Fin (seeds n u) → Fin n → ℤ}
    (hv : logSq V ≤ 250*n*(u:ℝ)) (hx : ∀ i, x i ∈ V) : Close u (recover u x) V := by
  let T := span ℤ (Set.range x)
  have ht : T ≤ V := span_le.mpr (Set.range_subset_iff.mpr hx)
  let U := recover u x
  have hp : 0 < level u := Nat.two_pow_pos _
  have hc : Cheapest T (level u) U := minimum_spec T hp
  have h1 := hc.le_charge hp ht
  have h2 := hc.le_charge hp (le_inf hc.1 ht)
  have h3 := charge_submod hc.2.1 V (level u)
  have h4 := log_submod hc.2.1 V
  have h5 := logSq_nonneg (U ⊔ V)
  have h6 : finrank ℤ V ≤ n := (grid_le _).trans_eq (Fintype.card_fin _)
  have h7 : (finrank ℤ V:ℝ)*log (level u) ≤ n*(u:ℝ)^6 :=
    mul_le_mul (Nat.cast_le.mpr h6) (Scale.level_hi u)
      (log_natCast_nonneg _) (by positivity)
  have h8 : 250*(n:ℝ)*u ≤ n*(u:ℝ)^6 := by
    have hg := mul_le_mul_of_nonneg_right w.hu (Nat.cast_nonneg (α := ℝ) u)
    have he := pow_le_pow_right₀ w.window.u_real (show (2:ℕ) ≤ 6 by decide)
    have hh : 250*(u:ℝ) ≤ (u:ℝ)^6 := by linarith only [hg,he,w.hu]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]
  unfold charge at h1 h2 h3
  have hu : logSq U ≤ 2*n*(u:ℝ)^6 := by
    linarith only [hv,h1,h7,h8,mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℤ U))
      (log_natCast_nonneg (level u))]
  refine ⟨hu,by change logSq (U ⊓ V) ≤ _; linarith only [hu,h4,h5,h8,hv],?_⟩
  let d := (finrank ℤ U:ℝ)-finrank ℤ (U ⊓ V : Parity.Grid (Fin n))
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left))
  have hr := congrArg (fun k : ℕ => (k:ℝ)) (volume_submod hc.2.1 V).1
  rw [Nat.cast_add,Nat.cast_add] at hr
  have hl : d * log (level u) ≤ 250*n*(u:ℝ) := by
    unfold d
    linarith only [hv,h2,h3,h5,congrArg (fun z => z * log (level u)) hr]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr w.up)
  change d * _ * _ ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_left (Scale.level_lo u) hd]

theorem small_charge (w : Scale n l u) (h : Close u U V) (ht : finrank ℤ U ≤ target n) :
    charge (secondPrice (u^8)) U ≤ 2*target n * log (secondPrice (u^8)) := by
  have hl : (10^26:ℝ)*(u:ℝ)^8 ≤ 2*log (secondPrice (u^8)) := by
    have he := log_power_lower (10^26 * u^8)
    change _ ≤ 2*log (secondPrice (u^8)) at he
    push_cast at he
    linarith only [he]
  have hh : 2*n*(u:ℝ)^6 ≤ target n * log (secondPrice (u^8)) := by
    have hg := mul_le_mul w.target_upper.2 (pow_le_pow_right₀ w.window.u_real
      (show (6:ℕ) ≤ 8 by decide)) (by positivity) (by positivity)
    linarith only [hg,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (target n)),
      show (0:ℝ) ≤ (target n:ℝ)*(u:ℝ)^8 by positivity]
  rw [charge]
  linarith only [hh,h.height,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
    (log_natCast_nonneg (secondPrice (u^8)))]

end Bernoulli.Cube
