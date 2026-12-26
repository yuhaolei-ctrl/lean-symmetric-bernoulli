module

public import Bernoulli.PolynomialCluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust clustering under a bounded error on the retained differences
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

open Module Submodule
variable {P Q : Matrix I I ℝ} {L : Parity.Grid I} {B : Sample (Fin n)}

open Bulk
variable {x : J → Fin n → Bool} {r : ℕ} {T : ℝ}

variable {R : Matrix (Fin n) (Fin n) ℝ}

theorem mod_cap (w : Window n l u) {x y : Fin n → Bool} {v : Fin n → ℝ} {t : ℤ}
    (h : |(t:ℝ) - (colVec x - colVec y) ⬝ᵥ v| ≤ 1)
    (hv : Bulk.cutoff u * energy v ≤ 22*n) : |t| ≤ (cap n u:ℤ) := by
  have hx : energy (colVec x - colVec y) ≤ 4*n := by
    have h1 := bit_energy x
    have h2 := bit_energy y
    rw [Fintype.card_fin] at h1 h2
    linarith only [h1,h2,energy_sub_bound (colVec x) (colVec y)]
  let a := (colVec x - colVec y) ⬝ᵥ v
  have h0 : a^2 * Bulk.cutoff u ≤ 88 * (n:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right
      ((dot_sq (colVec x - colVec y) v).trans (mul_le_mul_of_nonneg_right hx (energy_nonneg _)))
      (show 0 ≤ Bulk.cutoff u by unfold Bulk.cutoff; positivity)
    unfold a
    linarith only [hh,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]
  have h1 : (t:ℝ)^2 * Bulk.cutoff u ≤ 178 * (n:ℝ)^2 := by
    have ht : ((t:ℝ)-a)^2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow _)
    have hs : (t:ℝ)^2 ≤ 2*a^2 + 2 := by
      linarith only [ht,sq_nonneg ((t:ℝ)-2*a)]
    have hp : 0 ≤ Bulk.cutoff u := by unfold Bulk.cutoff; positivity
    linarith only [mul_le_mul_of_nonneg_right hs hp,h0,cutoff_le w]
  have h2 : (178:ℝ) ≤ ((2:ℝ)^u)^2 := by
    refine le_trans ?_ (pow_le_pow_right₀ w.one (show 1 ≤ 2 by decide))
    rw [pow_one]
    linarith only [w.base]
  have h3 : |(t:ℝ)| * ((2:ℝ)^u)^110 ≤ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,← pow_mul _ 110 2]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((2:ℝ)^u)^2 by positivity)
    rw [mul_assoc,← pow_add]
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hh : t.natAbs ≤ cap n u := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact h3
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh


def Cloud (u l : ℕ) (A : Sample (Fin n)) : Prop :=
  ¬BitSingular A ∧ ¬SpectralFailure l u A ∧ ¬ModifiedFailure u A

theorem cloud_tail (w : Window n l u) :
    prob (fun A : Sample (Fin n) => ¬BitSingular A ∧ ¬ Cloud u l A) ≤
      (1+((n:ℝ)+1)^2) * (1/2:ℝ)^(n*u) := by
  rw [add_mul,one_mul]
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans
    (add_le_add (spectral_tail w) (modified_tail w)))
  exact fun _ ⟨ha,h⟩ => by unfold Cloud at h; tauto

noncomputable def patch (R : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → Bool) : ℝ :=
  (colVec x - colVec z) ⬝ᵥ R *ᵥ (colVec y - colVec z)

theorem patch_base (B : Sample (Fin n)) (x y z : Fin n → Bool) :
    patch (bits B)⁻¹ x y z = (colVec x - colVec z) ⬝ᵥ (solveCol B y - solveCol B z) := by
  rw [patch,mulVec_sub]
  rfl

end Bernoulli.Reverse
