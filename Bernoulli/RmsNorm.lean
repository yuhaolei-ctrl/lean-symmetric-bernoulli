module

public import Bernoulli.LocalColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The root mean square norm on full columns
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}
open Bulk

noncomputable def rms (x : Full n) := √(energy x / sizeR n)

theorem rms_nn (x : Full n) : 0 ≤ rms x := sqrt_nonneg _

theorem rms_pos (hx : x ≠ 0) : 0 < rms x :=
  sqrt_pos.mpr (div_pos (energy_pos hx) (size_pos n))

theorem rms_sq (x : Full n) : rms x ^ 2 = energy x / sizeR n :=
  sq_sqrt (div_nonneg (energy_nonneg _) (size_pos _).le)

theorem rms_energy (x : Full n) : energy x = (rms x)^2 * sizeR n := by
  rw [rms_sq,div_mul_cancel₀ _ (size_pos _).ne']

theorem rms_zero (n : ℕ) : rms (0 : Full n) = 0 := by simp [rms,energy]

theorem rms_bound (ha : 0 ≤ a) (he : energy x ≤ a^2 * sizeR n) : rms x ≤ a :=
  sqrt_le_iff.mpr ⟨ha,(div_le_iff₀ (size_pos n)).mpr he⟩

theorem rms_smul (a : ℝ) (x : Full n) : rms (a • x) = |a| * rms x := by
  rw [rms,energy_smul,mul_div_assoc,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  rfl

theorem rms_neg (x : Full n) : rms (-x) = rms x := by
  simpa using rms_smul (-1) x

theorem abs_dot_norm (x y : Full n) :
    |x ⬝ᵥ y| ≤ rms x * rms y * sizeR n := by
  have hp := dot_sq x y
  rw [rms_energy x,rms_energy y] at hp
  have hx := rms_nn x
  have hy := rms_nn y
  have hn := size_pos n
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith only [hp]) (by positivity)

theorem rms_add (x y : Full n) : rms (x+y) ≤ rms x + rms y := by
  refine rms_bound (add_nonneg (rms_nn _) (rms_nn _)) ?_
  rw [← dot_self,add_dotProduct,dotProduct_add,dotProduct_add,
    dot_self,dot_self,dotProduct_comm y x,rms_energy x,rms_energy y]
  linarith only [(le_abs_self _).trans (abs_dot_norm x y)]

theorem rms_sub (x y : Full n) : rms (x-y) ≤ rms x + rms y := by
  rw [sub_eq_add_neg]
  exact (rms_add x (-y)).trans_eq (by rw [rms_neg])

theorem rms_point (x : Full n) (i : Pos n) : |x i| ≤ rms x * sizeR n := by
  have hx : x i ^ 2 ≤ energy x :=
    single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [rms_energy] at hx
  have hn : 1 ≤ sizeR n := by unfold sizeR; linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nn _) (size_pos _).le)
  rw [sq_abs,mul_pow]
  exact hx.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) (sq_nonneg _))

theorem Data.unit (H : Data A u) : rms u = 1 := by
  rw [rms,H.length,div_self (size_pos _).ne',sqrt_one]

end Bernoulli.Pole
