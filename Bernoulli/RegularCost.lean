module

public import Bernoulli.Traceable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errors on invertible cores and their immediate principal minors
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}

theorem reject_all (q : ℕ) [NeZero q] (w : Window n l u) (hm : m ≤ n) (hm' : n ≤ 2*m) :
    prob (fun A : Sample (Fin m) => ∃ t ∈ Icc start (root l), Reject q n l u t A) ≤
      exp (-9*(n:ℝ)) := by
  have ht (t : ℕ) (hi : t ∈ Icc start (root l)) :=
    reject_cost q (show Band n l u t from ⟨w,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩) hm hm'
  have hs : root l ≤ n := Nat.le_trans
    (Nat.le_self_pow (by decide : (19:ℕ) ≠ 0) _) (by exact_mod_cast Size.root_low w)
  refine (prob_union_le _ _ _ ht).trans ?_
  rw [Nat.card_Icc]
  have hu : ((root l + 1 - start:ℕ):ℝ) ≤ exp n := by
    refine le_trans ?_ (add_one_le_exp _)
    exact_mod_cast (show root l + 1 - start ≤ n + 1 by omega)
  refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) n]


theorem regular_cost (q : ℕ) [NeZero q] (w : Range n l u) (hm : m ≤ n) (hn : 99*n ≤ 100*m) :
    prob (fun A : Sample (Fin m) => ¬BitSingular A ∧ ¬Regular q n l u A) ≤ exp (-8*n) := by
  have h1 := reject_all q w.window hm (by omega)
  have h2 := Cube.cube_tail (w.scales m hm (by omega)).1 q
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · rintro A ⟨ha,hh⟩
    by_cases he : ∃ t ∈ Icc start (root l), Reject q n l u t A
    · exact Or.inl he
    exact Or.inr ⟨ha,fun hd => hh ⟨⟨ha,fun t ht h => he ⟨t,ht,h⟩⟩,hd⟩⟩
  have hn' : 99*(n:ℝ) ≤ 100*m := by exact_mod_cast hn
  have he : exp (-10*(m:ℝ)) ≤ exp (-9*(n:ℝ)) :=
    exp_le_exp.mpr (by linarith only [hn',Nat.cast_nonneg (α := ℝ) n])
  have ht := add_one_le_exp (n:ℝ)
  have hs := Size.npos w.window
  rw [show -8*(n:ℝ) = n + -9*(n:ℝ) by ring,exp_add]
  linarith only [he,mul_le_mul_of_nonneg_right (show 2 ≤ exp (n:ℝ) by linarith only [ht,hs])
    (exp_pos (-9*(n:ℝ))).le]

def Unready (q : ℕ) [NeZero q] (n l u j : ℕ) (C : Sample (Fin (m+1))) :=
  Tracked (j+1) C ∧ (j = 0 → ¬BitSingular C) ∧ ¬Prepared q n l u j C

theorem unready_cost (q : ℕ) [NeZero q] (w : Range n l u) (hm : m+1 ≤ n)
    (hn : 99*n ≤ 100*m) (j : ℕ) :
    prob (Unready (m := m) q n l u j) ≤ exp (-7*n) := by
  let P := fun A : Sample (Fin m) => ¬BitSingular A ∧ ¬Regular q n l u A
  have h1 := regular_cost q w hm (by omega)
  have h2 := prob_union_le univ (fun i C => P (minorAt i C)) _
    (fun i _ => (minor_prob i P).le.trans (regular_cost q w (Nat.le_of_succ_le hm) hn))
  rw [card_univ,Fintype.card_fin] at h2
  refine le_trans (prob_mono ?_) ((prob_or_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · rintro C ⟨ht,hj,h⟩
    by_contra hs
    rw [not_or] at hs
    refine h (tracked_regular w hm hn ht hj ?_ ?_)
    · exact fun he => Classical.byContradiction fun hh => hs.1 ⟨he,hh⟩
    exact fun i he => Classical.byContradiction fun hh => hs.2 ⟨i,mem_univ _,he,hh⟩
  rw [← one_add_mul,show -7*(n:ℝ) = n + -8*(n:ℝ) by ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact le_trans (by rw [add_comm]; exact add_le_add_left (Nat.cast_le.mpr hm) _) (add_one_le_exp _)

end Edge

end Bernoulli.Profile
