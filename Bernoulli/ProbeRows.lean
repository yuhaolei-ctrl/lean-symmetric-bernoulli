module

public import Bernoulli.Stamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a Fourier screen to a row probability bound
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

variable {J : Finset (Fin n)} {k : ℕ} {A : Sample (Fin n)}

theorem walk_transform (J : Finset (Fin n)) (v : Fin n → ZMod q) :
    cmean (fun b => stdAddChar (walk v J b)) = fan J v := by
  let f := fun i (b : Bool) => if i ∈ J then stdAddChar (pick (v i) b) else 1
  have he (b : Fin n → Bool) : stdAddChar (walk v J b) = ∏ i, f i (b i) := by
    unfold f
    rw [← prod_filter,walk,char_sum]
    simp
  simp_rw [he]
  rw [cmean_pi f,fan,← prod_subset (subset_univ J)]
  · refine prod_congr rfl fun i hi => ?_
    simp [f,hi,cmean,half,add_comm]
  · intro i _ hi
    norm_num [f,hi,cmean]

def shifted (Y : Fin k → Fin n → ZMod q) (J : Finset (Fin n)) (z : Fin k → ZMod q)
    (b : Fin n → Bool) (i : Fin k) := z i + walk (Y i) J b

omit [NeZero q] in
theorem shifted_mix (Y : Fin k → Fin n → ZMod q) (J : Finset (Fin n)) (z : Fin k → ZMod q)
    (b : Fin n → Bool) (t : Fin k → ℤ) :
    ∑ d, t d • shifted Y J z b d = (∑ d, t d • z d) + walk (mix univ Y t) J b := by
  simp only [shifted,smul_add,sum_add_distrib]
  congr 1
  simp only [walk,smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases b i <;> simp [mix]

theorem probe_gram {Y : Fin k → Fin n → ZMod q} (h : Screen U l u J Y)
    (z : Fin k → ZMod q) {a b : Stamp l k} (hab : a ≠ b) :
    ‖cmean (fun x => stdAddChar (probe a (shifted Y J z x) - probe b (shifted Y J z x)))‖ ≤
      exp (-grain n u) := by
  simp only [probe_sub,shifted_mix,AddChar.map_add_eq_mul]
  rw [cmean_mul,walk_transform,norm_mul,char_norm,one_mul]
  exact h.2 _ (diff_mem a b) (diff_ne hab)

theorem row_prob (w : Scale n l u) {Y : Fin (slots n l u) → Fin n → ZMod q}
    (h : Screen U l u J Y) (z : Fin (slots n l u) → ZMod q) :
    prob (fun b => ∀ d, gap (shifted Y J z b d) ≤ width n l) ≤
      8 / (Freq l:ℝ)^(slots n l u) := by
  let f := fun (a : Stamp l (slots n l u)) b => probe a (shifted Y J z b)
  have he : ∀ a b, a ≠ b → ‖cmean (fun x => stdAddChar (f a x - f b x))‖ ≤
      1/(Fintype.card (Stamp l (slots n l u)):ℝ) := by
    intro a b hab
    refine (probe_gram h z hab).trans ?_
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr Fintype.card_pos) w.stamp_cost
  have ht := phase_prob f he
  rw [stamp_card,Nat.cast_pow] at ht
  refine le_trans (prob_mono ?_) ht
  exact fun b hb a => w.probe_near a _ hb

end Bernoulli.Cube
