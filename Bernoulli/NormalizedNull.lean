module

public import Bernoulli.SolutionSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalizing a generator of the null space and deleting one coordinate
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000

abbrev Full (n : ℕ) := Pos n → ℝ
noncomputable def sizeR (n : ℕ) : ℝ := n + 3

theorem size_pos (n : ℕ) : 0 < sizeR n := by unfold sizeR; positivity

theorem card_pos_real (n : ℕ) : (Fintype.card (Pos n):ℝ) = sizeR n := by simp [Pos,sizeR]

structure Data (A : Sample (Pos n)) (u : Full n) : Prop where
  exceptional : Exceptional A
  one : corank A = 1
  kernel : u ∈ nullSpace A
  length : energy u = sizeR n

variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k : Pos n}

theorem normalized (he : Exceptional A) (hc : corank A = 1) :
    ∃ u, Data A u := by
  obtain ⟨v,hv,h⟩ := exists_mulVec_eq_zero_iff.mpr he.1
  have hp := energy_pos hv
  let a := √(sizeR n / energy v)
  refine ⟨a • v,he,hc,(nullSpace A).smul_mem _ (mem_nullSpace.mpr h),?_⟩
  rw [energy_smul,show a^2 = sizeR n / energy v from sq_sqrt
    (div_nonneg (size_pos _).le hp.le),div_mul_cancel₀ _ hp.ne']

theorem Data.ne (H : Data A u) : u ≠ 0 := by
  intro e
  have h := H.length
  rw [e,energy] at h
  simp at h
  exact (size_pos n).ne' h.symm

def exposed (A : Sample (Pos n)) (k : Pos n) := relabel (moveFirst k) A
def minor (A : Sample (Pos n)) (k : Pos n) := core (exposed A k)
def leaf (A : Sample (Pos n)) (k : Pos n) := cross (headRow (exposed A k))
noncomputable def solution (A : Sample (Pos n)) (k : Pos n) :=
  solveCol (minor A k) (leaf A k)

theorem Data.invertible (H : Data A u) (hk : u k ≠ 0) : ¬BitSingular (minor A k) := by
  have hc : corank (exposed A k) = 1 := (corank_relabel _ _).trans H.one
  exact (core_invertible_iff hc (mem_null_relabel _ H.kernel) (comp_ne_zero _ H.ne)).mpr
    (by simpa only [Function.comp_apply,moveFirst_inl] using hk)

theorem Data.fits (H : Data A u) (hk : u k ≠ 0) :
    Fits Fresh (minor A k) (headRow (exposed A k)) :=
  (fitsFreshFirst_iff _).mpr ⟨(exceptional_relabel _ _).mpr H.exceptional,H.invertible hk⟩

theorem Data.position (H : Data A u) (hk : u k ≠ 0) (i : Fin (n+2)) :
    u (k.succAbove i) = -u k * solution A k i := by
  have he := congrFun (tail_eq_solve (A := exposed A k)
    (H.invertible hk) (mem_null_relabel (moveFirst k) H.kernel)) i
  simp only [tailVec,Function.comp_apply,moveFirst_inl,moveFirst_inr,Pi.smul_apply,smul_eq_mul] at he
  exact he

theorem Data.scale (H : Data A u) (hk : u k ≠ 0) :
    sizeR n = u k ^ 2 * (1 + energy (solution A k)) := by
  have he := energy_pivot (A := exposed A k) (H.invertible hk)
    (mem_null_relabel (moveFirst k) H.kernel)
  rw [energy_comp,H.length,Function.comp_apply,moveFirst_inl] at he
  exact he

end Bernoulli.Pole
