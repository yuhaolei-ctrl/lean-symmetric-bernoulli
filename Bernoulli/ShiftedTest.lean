module

public import Bernoulli.Simultaneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing one new column with arbitrary prescribed shifts
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

variable {J : Finset (Fin n)} {k : ℕ} {A : Sample (Fin n)}

theorem shifted_cost (w : Scale n l u) (h : Frame U (rows U)) (hs : Stable v U l u J)
    {p : ℤ} (hp : |p| ≤ (Freq l:ℤ)) (hp' : p ≠ 0) (z : Fin n → ZMod q) :
    mean (fun x => weight v U l x * ‖fan J (fun i => p • (x * v i) + z i)‖^2) ≤
      mean (weight v U l) / exp (5 * grain n u) := by
  obtain ⟨S,hj,ha,he⟩ := hs p (mem_tones.mpr hp) hp'
  have ht := weight_apart h ha z
  refine le_trans ?_ ((le_of_eq ht).trans (div_le_div_of_nonneg_left
    (mean_nonneg (weight_nonneg _ _ _)) (exp_pos _) (w.grain_sep he)))
  exact mean_mono fun _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (fan_sub hj _) _) (weight_nonneg _ _ _ _)

theorem choose_shift (w : Scale n l u) (h : Frame U (rows U)) (hs : Stable v U l u J)
    (ha : ¬BitSingular A) (hv : v ∈ Profile.nullGroup q A)
    (d : Fin (slots n l u)) (z : (Fin (slots n l u) → ℤ) → Fin n → ZMod q) :
    ∃ a : ZMod q, Narrow U l (a • v) ∧ ∀ t ∈ boxT l (slots n l u), t d ≠ 0 →
      ‖fan J (fun i => t d • (a * v i) + z t i)‖ ≤ exp (-(grain n u)) := by
  let T := (boxT l (slots n l u)).filter (fun t => t d ≠ 0)
  have ht : (#T:ℝ) ≤ exp (grain n u) :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans w.boxT_cost
  let f := fun t (x : ZMod q) => ‖fan J (fun i => t d • (x * v i) + z t i)‖
  have hf := weight_floor w ha hv U
  obtain ⟨a,hw,he⟩ := simultaneous (weight_nonneg _ _ _) ((exp_pos _).trans_le hf) w.grain_big
    T ht f (fun t h₀ => shifted_cost w h hs (mem_boxT.mp (mem_filter.mp h₀).1 d)
      (mem_filter.mp h₀).2 (z t))
  exact ⟨a,narrow_of_weight w ((div_le_div_of_nonneg_right hf (by norm_num)).trans hw),
    fun t h₁ h₂ => he t (mem_filter.mpr ⟨h₁,h₂⟩)⟩

def mix (S : Finset (Fin k)) (Y : Fin k → Fin n → ZMod q) (t : Fin k → ℤ)
    (i : Fin n) := ∑ j ∈ S, t j • Y j i

def Screen (U : Parity.Grid (Fin n)) (l u : ℕ) (J : Finset (Fin n))
    (Y : Fin k → Fin n → ZMod q) :=
  (∀ d, Narrow U l (Y d)) ∧
  ∀ t ∈ boxT l k, t ≠ 0 → ‖fan J (mix univ Y t)‖ ≤ exp (-(grain n u))

end Bernoulli.Cube
