module

public import Bernoulli.SlowSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling simultaneous representations from the selected coordinates
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D : Type} [Fintype D] [DecidableEq D]
variable [DecidableEq I] {d : ℕ} [NeZero d]

def tags (S : Finset I) (b : I → I → Coin d) (i : I) (j : S) : ℤ :=
  if i ∈ S then (if j.val = i then 1 else 0) else signStep (b i j.val)

def Represents {J : Type} [Fintype J] (X : I → J → ℤ) (v : I → D → ZMod q) :=
  ∃ a : J → D → ZMod q, ∀ i, evalVec a (X i) = v i

def SmallTags {J : Type} (X : I → J → ℤ) := ∀ i j, |X i j| ≤ 1

omit [Fintype I] in
theorem tags_small (S : Finset I) (b : I → I → Coin d) : SmallTags (tags S b) := by
  intro i j
  unfold tags
  split_ifs
  · simp
  · simp
  · exact sign_bound _

omit [NeZero q] [DecidableEq D] [Fintype D] in
theorem tags_eval (S : Finset I) (b : I → I → Coin d) (v : I → D → ZMod q) (i : I)
    (hi : i ∉ S → evalVec v (word S (b i)) = v i) :
    evalVec (record S v) (tags S b i) = v i := by
  by_cases h : i ∈ S
  · rw [evalVec,sum_eq_single (⟨i,h⟩ : S)]
    · simp [record,tags,h]
    · intro j _ hj
      have hn : j.val ≠ i := fun he => hj (Subtype.ext he)
      simp [tags,h,hn]
    · simp
  rw [← hi h]
  simp only [evalVec,word,tags,h,ite_false,record]
  rw [← sum_subtype S (fun _ => Iff.rfl) (fun j => signStep (b i j) • v j)]
  simp [ite_smul]

omit [NeZero q] [Fintype D] [DecidableEq D] in
theorem represent_chance (v : I → D → ZMod q) {S : Finset I} {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ chance d v S 0)
    (hh : ∀ i ∉ S, chance d v S 0 ≤ 2 * chance d v S (v i)) :
    (z/2)^Fintype.card I ≤
      prob (fun b : I → I → Coin d => Represents (tags S b) v) := by
  let P := fun (i : I) (p : I → Coin d) => i ∉ S → evalVec v (word S p) = v i
  have h (i : I) : z/2 ≤ prob (P i) := by
    by_cases hS : i ∈ S
    · have hp : z ≤ 1 := hz'.trans (prob_le_one _)
      have ht : prob (P i) = 1 := by simp [P,hS,prob_eq_mean,mean_const]
      linarith
    · have ht : prob (P i) = chance d v S (v i) := prob_congr fun _ => by simp [P,hS]
      linarith only [ht,hz',hh i hS]
  have hl := prod_le_prod₀ (s := univ) (fun _ _ => div_nonneg hz (by norm_num : (0:ℝ) ≤ 2))
    (fun i _ => h i)
  rw [prod_const,card_univ,← prob_pi P] at hl
  exact hl.trans (prob_mono fun b hb => ⟨record S v,fun i => tags_eval S b v i (hb i)⟩)

theorem weighted_swap {Ω T : Type} [Fintype Ω] [Fintype T] [Nonempty T]
    {E : Ω → Prop} {P : T → Ω → Prop} {b c : ℝ}
    (hl : ∀ a, E a → b ≤ prob (fun t => P t a)) (hu : ∀ t, prob (P t) ≤ c) :
    b * prob E ≤ c := by
  rw [prob_eq_mean,← mean_const_mul]
  calc
    _ ≤ mean (fun a => mean (fun t => ind (P t a))) := mean_mono fun a => by
      rw [← prob_eq_mean]
      by_cases he : E a
      · rw [ind_of_true he,mul_one]
        exact hl a he
      · rw [ind_of_false he,mul_zero]
        exact prob_nonneg _
    _ = mean (fun t => prob (P t)) := by
      simp_rw [prob_eq_mean]
      exact mean_comm _
    _ ≤ c := (mean_mono hu).trans_eq (mean_const _)

end Bernoulli.Spectrum
