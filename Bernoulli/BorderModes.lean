module

public import Bernoulli.LawAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier modes of an invariant border test
-/

@[expose] public section

namespace Bernoulli.Orbit

open Finset

open Matrix Real Cube ZMod
open scoped ComplexConjugate

variable {I Ω Γ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Γ]
variable {q : ℕ} [NeZero q]

variable {A : Matrix I I (ZMod q)} {b : Vec I q} {g : Vec I q → ℂ}
variable {K M δ : ℝ}

def offset (A : Matrix I I (ZMod q)) (x k : Vec I q) :=
  2 * (x ⬝ᵥ k) + (k ⬝ᵥ A *ᵥ k)

/-- A nonnegative test invariant under adding a combination of old
basis vectors to the last basis vector. -/
structure Test (A : Matrix I I (ZMod q)) where
  val : Vec I q → ZMod q → ℝ
  nonneg : ∀ x d, 0 ≤ val x d
  stable : ∀ x d k, val (x + A *ᵥ k) (d + offset A x k) = val x d

namespace Test

variable (T : Test A)

noncomputable def mass := mean (fun x => mean (T.val x))

theorem pos : 0 ≤ T.mass := mean_nonneg fun x => mean_nonneg (T.nonneg x)

noncomputable def mode (r : ZMod q) (x : Vec I q) : ℂ :=
  cmean (fun d => T.val x d * stdAddChar (-(r*d)))

omit [DecidableEq I] in
theorem mode_zero (x) : T.mode 0 x = (mean (T.val x):ℂ) := by
  simp only [mode,zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one,cmean_real]

omit [DecidableEq I] in
theorem mode_norm (x) : ‖T.mode 0 x‖ = mean (T.val x) := by
  rw [mode_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mean_nonneg (T.nonneg x))]

theorem mode_mass : mean (fun x => ‖T.mode 0 x‖) = T.mass := by simp only [mode_norm,mass]

omit [DecidableEq I] in
theorem bound (r x) : ‖T.mode r x‖ ≤ ‖T.mode 0 x‖ := by
  rw [mode_norm]
  refine (avg_norm _).trans (mean_mono ?_)
  intro d
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (T.nonneg x d)]

omit [DecidableEq I] in
theorem translate (r : ZMod q) (x k : Vec I q) :
    T.mode r (x + A *ᵥ k) = T.mode r x * stdAddChar (-(r * offset A x k)) := by
  rw [mode,mode,← avg_mul]
  symm
  apply avg_equiv (Equiv.addRight (offset A x k))
  intro d
  rw [show (Equiv.addRight (offset A x k)) d = d + offset A x k from rfl,T.stable,mul_add,neg_add,AddChar.map_add_eq_mul,mul_assoc]

omit [DecidableEq I] in
theorem zero_law : Law A 0 (T.mode 0) := by
  intro x u
  rw [T.translate,zero_mul,neg_zero,zero_dotProduct]

theorem max_mode (hs : Aᵀ = A) (hK : (#(fiber A 0):ℝ) ≤ K) (r x) :
    ‖T.mode r x‖ ≤ K*T.mass :=
  (T.bound r x).trans (T.zero_law.max hs hK T.mode_mass.le x)

noncomputable def diff (r : ZMod q) (y x : Vec I q) :=
  T.mode r (x + y) * conj (T.mode r x)

omit [DecidableEq I] in
theorem diff_law (r : ZMod q) (y) : Law A ((-2*r) • y) (T.diff r y) := by
  intro x k
  rw [diff,diff,add_right_comm x _ y,T.translate,T.translate,map_mul,← char_neg_conj,
    smul_dotProduct,smul_eq_mul]
  rw [mul_mul_mul_comm,← AddChar.map_add_eq_mul]
  congr 2
  rw [offset,offset,add_dotProduct]
  ring

theorem diff_bound (hs : Aᵀ = A) (hK : (#(fiber A 0):ℝ) ≤ K) (r y) :
    mean (fun x => ‖T.diff r y x‖) ≤ (K*T.mass)^2 := by
  refine (mean_mono (g := fun _ => (K*T.mass)^2) ?_).trans_eq (mean_const _)
  intro x
  rw [diff,norm_mul,RCLike.norm_conj,sq]
  exact mul_le_mul (T.max_mode hs hK _ _) (T.max_mode hs hK _ _)
    (norm_nonneg _) ((norm_nonneg _).trans (T.max_mode hs hK r x))

end Test

end Bernoulli.Orbit
