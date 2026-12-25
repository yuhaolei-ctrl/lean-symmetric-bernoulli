module

public import Bernoulli.RandomTags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer information needed to specify a vanishing relation
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D J : Type} [Fintype J] {a a' : J → D → ZMod q} {z : J → ℤ}

def liftForm (a : J → D → ZMod q) : (J → ℝ) →ₗ[ℝ] (D → ℝ) :=
  (Matrix.of fun d j => ((a j d).val : ℝ)).mulVecLin

def lifted (a : J → D → ZMod q) (z : J → ℤ) (d : D) : ℤ :=
  ∑ j, (a j d).val * z j

theorem eval_lift (a : J → D → ZMod q) (z : J → ℤ) (d : D) :
    evalVec a z d = (lifted a z d : ZMod q) := by
  rw [evalVec,lifted,Finset.sum_apply,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,Pi.smul_apply,zsmul_eq_mul,mul_comm]

omit [NeZero q] in
theorem lift_apply (a : J → D → ZMod q) (z : J → ℤ) (d : D) :
    liftForm a (realVec z) d = (lifted a z d:ℝ) := by
  simp [liftForm,mulVec,dotProduct,realVec,lifted]

theorem lift_transfer (h : liftForm a (realVec z) = liftForm a' (realVec z)) :
    evalVec a z = evalVec a' z := by
  funext d
  have hd := congrFun h d
  rw [lift_apply,lift_apply,Int.cast_inj] at hd
  rw [eval_lift,eval_lift,hd]

theorem lift_record {M : ℕ} (hs : ∀ i, |z i| ≤ (M:ℤ)) (h : evalVec a z = 0) :
    ∃ w : D → ℤ, (∀ d, |w d| ≤ (Fintype.card J:ℤ) * M) ∧
      liftForm a (realVec z) = (q:ℝ) • realVec w := by
  have hq := NeZero.pos q
  have hd (d : D) : (q:ℤ) ∣ lifted a z d :=
    (intCast_zmod_eq_zero_iff_dvd _ _).mp ((eval_lift _ _ d).symm.trans (congrFun h d))
  choose w hw using hd
  refine ⟨w,?_,?_⟩
  · intro d
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < q)
    rw [← abs_of_pos (by positivity : (0:ℤ) < q)]
    rw [← abs_mul,← hw]
    have hu : |lifted a z d| ≤ ∑ _j : J, (q:ℤ) * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ (a j d).val)]
      exact mul_le_mul (by exact_mod_cast (a j d).val_lt.le) (hs _) (abs_nonneg _) (by positivity)
    rw [sum_const,card_univ,nsmul_eq_mul] at hu
    rw [abs_of_pos (by positivity : (0:ℤ) < q),mul_left_comm]
    exact hu
  · ext d
    rw [lift_apply,hw,Int.cast_mul,Int.cast_natCast]
    rfl

omit [NeZero q] [Fintype I] in
theorem eval_relations {v : I → D → ZMod q} (X : I → J → ℤ) (h : ∀ i, evalVec a (X i) = v i)
    (T : Finset I) : evalVec a (∑ i ∈ T, X i) = ∑ i ∈ T, v i := by
  simp_rw [← h]
  unfold evalVec
  simp only [Finset.sum_apply,Finset.sum_smul]
  rw [sum_comm]

end Bernoulli.Spectrum
