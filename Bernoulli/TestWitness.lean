module

public import Bernoulli.TestRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a block certificate from one large coset probability
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

variable {D : Type} [Fintype D] [DecidableEq D]
variable [DecidableEq I] {d : ℕ} [NeZero d]
variable {g s t : ℝ} {S U L : Finset I}

variable {v : I → D → ZMod q} {A : Sample I}

omit [DecidableEq I] in
theorem Z_bound (v : I → D → ZMod q) (ht : 0 ≤ t) : Z (space v) t ≤ 1 := by
  rw [Z_mean]
  exact (mean_mono (fun _ => exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht (cost_nonneg _))))).trans_eq (mean_const _)

theorem locate_bin {z : ℝ} {n : ℕ} (hz : 0 < z) (hz' : z ≤ 1)
    (hs : 1 ≤ z * exp s) (hn : s ≤ n) :
    ∃ k : Fin (n+1), (k.val:ℝ) ≤ s ∧ exp (-(k.val+1:ℝ)) ≤ z ∧ z ≤ exp (-(k.val:ℝ)) := by
  have hl : 0 ≤ -log z := neg_nonneg.mpr (log_nonpos hz.le hz')
  have hu : -log z ≤ s := by
    rw [← exp_le_exp,exp_neg,exp_log hz,inv_le_iff_one_le_mul₀ hz]
    rwa [mul_comm]
  let k := ⌊-log z⌋₊
  have hk : (k:ℝ) ≤ -log z := Nat.floor_le hl
  have hk' : -log z < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : k ≤ n := by exact_mod_cast hk.trans (hu.trans hn)
  refine ⟨⟨k,by omega⟩,hk.trans hu,?_,?_⟩
  · change exp (-((k:ℝ)+1)) ≤ z
    rw [← le_log_iff_exp_le hz]
    linarith
  · change z ≤ exp (-(k:ℝ))
    rw [← log_le_iff_le_exp hz]
    linarith

omit [NeZero q] [Fintype D] [DecidableEq D] in
theorem tested_of {z : ℝ} (h : ∀ a, atom (walk v S) a ≤ 5*z)
    (hz : z ≤ exp (-t)) : Tested v S (testBound t) := by
  intro a
  refine le_min (prob_le_one _) ((h a).trans ?_)
  rw [sub_eq_add_neg,exp_add]
  exact mul_le_mul (by linarith only [add_one_le_exp 4]) hz
    (le_trans (prob_nonneg _) (h a) |> fun he => by linarith only [he]) (exp_pos _).le

def Witness (d q : ℕ) [NeZero d] (D : Type) (s g : ℝ)
    (k : Fin (Fintype.card I + 1)) (S U L : Finset I) (A : Sample I) :=
  (#S:ℝ) ≤ 16*d*s ∧ 4*d* #U ≤ 5*Fintype.card I ∧ 8* #L ≤ 5*Fintype.card I ∧
    (k.val:ℝ) ≤ s ∧ Fits S U L (testBound k.val) (testBound (k.val+g))
      (exp (-(k.val+1:ℝ))) (8*d) q D A

theorem find_witness (p : Budget (Fintype.card I) d (Fintype.card D) s g)
    (he : Equations v 0 A) (hs : 1 ≤ Z (space v) (1/8) * exp s)
    (hg : Z (space v) (1/8) ≤ Z (space v) (1/16) * exp (-g)) :
    ∃ k S U L, Witness d q D s g k S U L A := by
  have hd := p.slow
  have hn : s ≤ Fintype.card I := by
    by_cases hx : s ≤ 0
    · exact hx.trans (Nat.cast_nonneg _)
    have ht : (16:ℝ) ≤ d := by exact_mod_cast hd
    linarith only [p.width,mul_le_mul_of_nonneg_right ht (not_le.mp hx).le,(not_le.mp hx).le]
  have h1 : 1 / (4*(d:ℝ)) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 16 ≤ 4*d by omega))
  have h2 := Z_anti (space v) h1
  have h3 := Z_anti (space v) (by norm_num : (1:ℝ)/16 ≤ 1/8)
  have h4 := hs.trans (mul_le_mul_of_nonneg_right (h3.trans h2) (exp_pos _).le)
  obtain ⟨k,hk,hz,hu⟩ := locate_bin (Z_pos _ _) (Z_bound v (by positivity)) h4 hn
  have hf : 2 / ((↑(8*d:ℕ)):ℝ) = 1/(4*d) := by push_cast; ring
  rw [← hf] at h4 hz
  obtain ⟨S,ht,hS⟩ := choose_slow (by omega : 4 ≤ 8*d) v h4
  obtain ⟨U,L,hU,hL,hU',hL'⟩ := two_tests v hd
  refine ⟨k,S,U,L,?_,hU,hL,hk,v,hz.trans (chance_lower (by omega) _ _),hS,
    tested_of hU' hu,tested_of hL' ?_,he⟩
  · push_cast at ht
    linarith only [ht]
  · rw [neg_add,exp_add]
    exact hg.trans (mul_le_mul_of_nonneg_right (h2.trans hu) (exp_pos _).le)

end Bernoulli.Spectrum
