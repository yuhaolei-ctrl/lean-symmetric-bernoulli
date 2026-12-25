module

public import Bernoulli.TestWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform large quotient estimate for the bit cube
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

variable {D : Type} [Fintype D] [DecidableEq D]
variable [DecidableEq I] {d : ℕ} [NeZero d]
variable {g s t : ℝ} {S U L : Finset I}

variable {m : ℕ} {w : ℝ}

noncomputable def threshold (n m : ℕ) (w g s : ℝ) :=
  s + g + m * (2 * n * exp (-w) + 150*w*g)

/-- A single family of h modular functionals. All binary sums in
a fiber have the same value in every component. -/
def Heavy (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (q : ℕ) [NeZero q] (H s : ℝ) (A : Sample I) :=
  ¬BitSingular A ∧ ∃ v : I → D → ZMod q, Equations v 0 A ∧
    H < log (#(members (space v)):ℝ) ∧
    ∃ a, exp (-s) ≤ atom (walk v univ) a

theorem witness_rate (p : Budget (Fintype.card I) d (Fintype.card D) s g)
    (k : Fin (Fintype.card I+1)) (S U L : Finset I) :
    prob (Witness d q D s g k S U L) ≤ exp (-(Fintype.card I*g/16)) := by
  by_cases he : ∃ B, Witness d q D s g k S U L B
  · obtain ⟨_,hS,hU,hL,hk,_⟩ := he
    exact (prob_mono (fun _ h => h.2.2.2.2)).trans (fits_rate p hS hU hL
      ⟨Nat.cast_nonneg _,hk⟩)
  rw [prob_of_empty (fun x hx => he ⟨x,hx⟩)]
  exact (exp_pos _).le

theorem union_rate (n : ℕ) (hg : 1000 ≤ g) :
    ((n:ℝ)+1)*(2^n*(2^n*2^n)) * exp (-(n*g/16)) ≤ exp (-(n*g/32)) := by
  have h : (2:ℝ)^n ≤ exp n := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) n |>.trans_eq
        (exp_nat_mul 1 n).symm
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (add_one_le_exp n) (mul_le_mul h (mul_le_mul h h (by positivity)
      (exp_pos _).le) (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  repeat rw [← exp_add]
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

theorem quotient_tail (p : Budget (Fintype.card I) d (Fintype.card D) s g)
    (hm : Fintype.card I < 2^m) (hw : 1 ≤ w) :
    prob (Heavy I D q (threshold (Fintype.card I) m w g s) s) ≤
      exp (-(Fintype.card I*g/32)) := by
  classical
  let C := Fin (Fintype.card I + 1) × Finset I × Finset I × Finset I
  let E := fun a : C => Witness d q D s g a.1 a.2.1 a.2.2.1 a.2.2.2
  have hh := prob_union_le univ E _ (fun a _ =>
    witness_rate p a.1 a.2.1 a.2.2.1 a.2.2.2)
  refine le_trans (prob_mono ?_) (hh.trans ?_)
  · rintro A ⟨ha,v,he,hl,t,ht⟩
    have hs : 1 ≤ Z (space v) (1/8) * exp s := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos s)] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (full_atom v t) (exp_pos s).le)
    have hg := gap hm ha hw (by linarith only [p.loss] : 1 ≤ g)
      (freq_annihilated he) hs hl
    obtain ⟨k,S,U,L,h⟩ := find_witness p he hs hg
    exact ⟨(k,S,U,L),mem_univ _,h⟩
  · simp only [C,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact union_rate _ p.loss

end Bernoulli.Spectrum
