module

public import Bernoulli.Submodular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Minimum squared volume with a price for each dimension

Use an integer objective so existence of a minimizer follows from
well ordering. A saturated minimizer can always be chosen.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {I : Type} [Fintype I] {b : ℕ} {U V T : Grid I}

noncomputable def price (b : ℕ) (L : Grid I) : ℤ := sqvol L * (b:ℤ)^finrank ℤ L

theorem price_pos (hb : 0 < b) (L : Grid I) : 0 < price b L :=
  mul_pos (sqvol_pos L) (pow_pos (by positivity) _)

def Cheapest (T : Grid I) (b : ℕ) (U : Grid I) : Prop :=
  T ≤ U ∧ Separated U ∧ ∀ V : Grid I, T ≤ V → price b U ≤ price b V

theorem cheapest_exists (T : Grid I) (hb : 0 < b) : ∃ U, Cheapest T b U := by
  classical
  let P := fun a : ℕ => ∃ V : Grid I, T ≤ V ∧ price b V = (a:ℤ)
  have he : ∃ a, P a := ⟨(price b T).toNat,T,le_rfl,
    (Int.toNat_of_nonneg (price_pos hb T).le).symm⟩
  obtain ⟨V,hV,hm⟩ := Nat.find_spec he
  obtain ⟨U,hu,hs,hr,hl⟩ := enlarge V
  refine ⟨U,hV.trans hu,hs,?_⟩
  intro W hw
  have h1 : price b U ≤ price b V := by
    rw [price,price,hr]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hp := price_pos hb W
  have h2 := Nat.find_min' he (m := (price b W).toNat)
    ⟨W,hw,(Int.toNat_of_nonneg hp.le).symm⟩
  omega

noncomputable def minimum (T : Grid I) (b : ℕ) : Grid I :=
  if h : 0 < b then (cheapest_exists T h).choose else T

theorem minimum_spec (T : Grid I) (hb : 0 < b) :
    Cheapest T b (minimum T b) := by
  rw [minimum,dite_eq_left hb]
  exact (cheapest_exists T hb).choose_spec

noncomputable def charge (b : ℕ) (L : Grid I) :=
  logSq L + (finrank ℤ L:ℝ) * Real.log (b:ℝ)

theorem charge_log (hb : 0 < b) (U : Grid I) :
    charge b U = Real.log (price b U:ℝ) := by
  have hp : (0:ℝ) < sqvol U := Int.cast_pos.mpr (sqvol_pos _)
  rw [charge,price,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Real.log_mul hp.ne' (by positivity),Real.log_pow,logSq]

theorem logSq_nonneg (U : Grid I) : 0 ≤ logSq U :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ sqvol U from sqvol_pos U))

theorem charge_nonneg (hb : 0 < b) (U : Grid I) : 0 ≤ charge b U :=
  add_nonneg (logSq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ b from hb))))

theorem Cheapest.le_charge (h : Cheapest T b U) (hb : 0 < b) (hV : T ≤ V) :
    charge b U ≤ charge b V := by
  rw [charge_log hb,charge_log hb]
  exact Real.log_le_log (Int.cast_pos.mpr (price_pos hb _)) (Int.cast_le.mpr (h.2.2 _ hV))

theorem charge_square (hb : 0 < b) (U : Grid I) :
    charge (b*b) U = charge b U + finrank ℤ U * Real.log (b:ℝ) := by
  rw [charge,charge,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  ring

theorem charge_submod (h : Separated U) (V : Grid I) (b : ℕ) :
    charge b (U ⊔ V) + charge b (U ⊓ V) ≤ charge b U + charge b V := by
  have hr := congrArg (fun n : ℕ => (n:ℝ)) (volume_submod h V).1
  simp only [Nat.cast_add] at hr
  unfold charge
  linarith only [log_submod h V,congrArg (fun t => t * Real.log (b:ℝ)) hr]

end Bernoulli.Parity
