module

public import Bernoulli.PhaseGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small phases and the size of a rectangular frequency set
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

variable {J : Finset (Fin n)} {k : ℕ} {A : Sample (Fin n)}

abbrev Stamp (l k : ℕ) := Fin k → Fin (Freq l)

instance (l : ℕ) : NeZero (Freq l) := ⟨(freq_pos l).ne'⟩

theorem stamp_card (l k : ℕ) : Fintype.card (Stamp l k) = Freq l ^ k := by
  simp [Stamp]

def probe (a : Stamp l k) (z : Fin k → ZMod q) := ∑ j, (a j).val • z j

def diff (a b : Stamp l k) (j : Fin k) : ℤ := (a j).val - ((b j).val:ℤ)

theorem diff_mem (a b : Stamp l k) : diff a b ∈ boxT l k := by
  rw [mem_boxT]
  intro j
  rw [diff,abs_le]
  have ha := (a j).isLt
  have hb := (b j).isLt
  omega

theorem diff_ne {a b : Stamp l k} (h : a ≠ b) : diff a b ≠ 0 := by
  intro he
  apply h
  funext j
  apply Fin.ext
  have ht := congrFun he j
  rw [diff,Pi.zero_apply] at ht
  omega

omit [NeZero q] in
theorem probe_sub (a b : Stamp l k) (z : Fin k → ZMod q) :
    probe a z - probe b z = ∑ j, diff a b j • z j := by
  simp only [probe,← sum_sub_distrib,diff,sub_smul,natCast_zsmul]

namespace Scale

variable (w : Scale n l u)
include w

theorem stamp_cost : (Fintype.card (Stamp l (slots n l u)):ℝ) ≤ exp (grain n u) := by
  have hp := freq_pos l
  rw [stamp_card,Nat.cast_pow,← log_le_iff_le_exp (by positivity),log_pow]
  linarith only [w.slots_cost,mul_le_mul_of_nonneg_left (freq_log l)
    (Nat.cast_nonneg (α := ℝ) (slots n l u)),w.grain_big]

theorem width_budget : (slots n l u:ℝ)*((Freq l:ℝ)*width n l) ≤ 1/2 := by
  have hs : slots n l u ≤ n := Nat.div_le_self _ _
  have ht : 32*slots n l u*n*Freq l ≤ resolution l := by
    have hd : 32 ≤ n := by
      exact_mod_cast (show (32:ℝ) ≤ n by linarith only [w.hn])
    have hb : 32*slots n l u*n ≤ 2^(4*l) := by
      rw [mul_comm 4,pow_mul]
      refine (Nat.mul_le_mul_right n (Nat.mul_le_mul hd hs)).trans ?_
      rw [← sq,← pow_succ]
      exact (Nat.pow_le_pow_left w.window.hi.le _).trans
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide : (3:ℕ) ≤ 4))
    rw [resolution,add_mul,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ hb
  have hr : (0:ℝ)<resolution l := Nat.cast_pos.mpr (res_pos _)
  have he : 32*(slots n l u:ℝ)*n*Freq l ≤ resolution l := by exact_mod_cast ht
  unfold width
  field_simp
  linarith only [he]

theorem probe_near (a : Stamp l (slots n l u)) (z : Fin (slots n l u) → ZMod q)
    (h : ∀ j, Cube.gap (z j) ≤ width n l) : Cube.gap (probe a z) ≤ 1/2 := by
  refine (gap_sum _ _).trans ?_
  have ht (j) (_ : j ∈ univ) : Cube.gap ((a j).val • z j) ≤ (Freq l:ℝ)*width n l :=
    (gap_multiple _ _).trans (mul_le_mul (Nat.cast_le.mpr (a j).isLt.le) (h j)
      (norm_nonneg _) (Nat.cast_nonneg _))
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact w.width_budget

end Scale

end Bernoulli.Cube
