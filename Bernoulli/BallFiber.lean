module

public import Bernoulli.OperatorTail
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting congruent integer vectors inside a translated ball
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]
open Parity

variable {q s : ℕ} {T : Type} [Fintype T]

omit [DecidableEq I] in
theorem ball_multiple (hq : 0 < q) {v : T → I → ℤ} (hi : Function.Injective v)
    (hd : ∀ t u i, (q:ℤ) ∣ v t i - v u i)
    (hc : ∀ t u, energy (realVec (v t) - realVec (v u)) ≤
      (q:ℝ)^2 * (10 * Fintype.card I)) :
    Nat.card T ≤ 4096^Fintype.card I := by
  classical
  cases isEmpty_or_nonempty T with
  | inl h => simp
  | inr h =>
    obtain ⟨a⟩ := h
    choose w hw using fun t i => hd t a i
    have he (t : T) : v t - v a = (q:ℤ) • w t := funext (hw t)
    refine balls (v := w) (fun t u htu => hi (sub_left_inj.mp (show v t - v a = v u - v a from ?_))) ?_
    · rw [he t,he u,htu]
    intro t
    have ht := hc t a
    rw [← realVec_sub,he,realVec_smul,energy_smul,Int.cast_natCast] at ht
    exact le_of_mul_le_mul_left ht (by positivity)

omit [DecidableEq I] in
theorem ball_count (hq : 0 < q) (hs : 0 < s) {v : T → I → ℤ} (hi : Function.Injective v)
    (hd : ∀ t u i, (q:ℤ) ∣ v t i - v u i)
    (hc : ∀ t u, energy (realVec (v t) - realVec (v u)) ≤
      ((q*s:ℕ):ℝ)^2 * (10 * Fintype.card I)) :
    Nat.card T ≤ (s*4096)^Fintype.card I := by
  classical
  cases isEmpty_or_nonempty T with
  | inl h => simp
  | inr h =>
    obtain ⟨a⟩ := h
    choose w hw using fun t i => hd t a i
    have : NeZero s := ⟨hs.ne'⟩
    let f : T → I → ZMod s := fun t i => (w t i : ZMod s)
    have he (x) : Nat.card { t // f t = x } ≤ 4096^Fintype.card I := by
      refine ball_multiple (Nat.mul_pos hq hs) (hi.comp Subtype.val_injective) ?_
        (fun t u => hc t.val u.val)
      intro t u i
      have hh : (w u.val i : ZMod s) = (w t.val i : ZMod s) :=
        congrFun (u.property.trans t.property.symm) i
      obtain ⟨b,hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hh
      refine ⟨b,?_⟩
      simp only [Function.comp_apply,Nat.cast_mul]
      linear_combination hw t.val i - hw u.val i + (q:ℤ) * hb
    rw [Nat.card_eq_fintype_card,← card_univ,card_eq_sum_card_fiberwise (f := f)
      (t := univ) (fun _ _ => mem_univ _)]
    calc
      _ ≤ ∑ _x : I → ZMod s, 4096^Fintype.card I := by
        apply sum_le_sum
        intro x _
        simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using he x
      _ = _ := by
        rw [sum_const,card_univ,Fintype.card_fun,ZMod.card,smul_eq_mul,mul_pow]

end Bernoulli.Arc
