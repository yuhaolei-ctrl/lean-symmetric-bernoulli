module

public import Bernoulli.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An atom bound from three fresh bits

Three independent nonzero real coefficients give an atom of mass at most
3/8. The estimate tensorizes over separate rows.
-/

@[expose] public section

namespace Bernoulli

open Finset

abbrev Triple := Bool × Bool × Bool

/-- One row equation, restricted to three positions. -/
def ThreeEq (a b c t : ℝ) (x : Triple) : Prop :=
  bit x.1 * a + bit x.2.1 * b + bit x.2.2 * c = t

private theorem no_all_four {a b c t : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (x y z w : Bool) (hx : bit x * a = t) (hy : bit y * a + b = t)
    (hz : bit z * a + c = t) (hw : bit w * a + b + c = t) : False := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp only [bit_true,bit_false,one_mul,zero_mul,zero_add] at hx hy hz hw <;>
    first | exact hb (by linarith) | exact hc (by linarith)

theorem card_three {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (t : ℝ) :
    Nat.card {x // ThreeEq a b c t x} ≤ 3 := by
  classical
  let f : {x // ThreeEq a b c t x} → Bool × Bool := fun x => x.val.2
  have hi : Function.Injective f := by
    rintro ⟨⟨u,x⟩,h⟩ ⟨⟨v,y⟩,g⟩ he
    change x = y at he
    subst y
    have huv : u = v := bit_injective (mul_right_cancel₀ ha
      (add_right_cancel (add_right_cancel (h.trans g.symm))))
    subst v
    rfl
  have hn : ¬ Function.Surjective f := by
    intro h
    have choose (p : Bool × Bool) : ∃ x : Bool, ThreeEq a b c t (x,p) := by
      obtain ⟨⟨⟨x,y⟩,hy⟩,he⟩ := h p
      change y = p at he
      subst y
      exact ⟨x,hy⟩
    obtain ⟨x,hx⟩ := choose (false,false)
    obtain ⟨y,hy⟩ := choose (true,false)
    obtain ⟨z,hz⟩ := choose (false,true)
    obtain ⟨w,hw⟩ := choose (true,true)
    simp only [ThreeEq,bit_false,bit_true,zero_mul,one_mul,add_zero] at hx hy hz hw
    exact no_all_four hb hc x y z w hx hy hz hw
  have h := Fintype.card_lt_of_injective_not_surjective f hi hn
  rw [Nat.card_eq_fintype_card]
  simpa using Nat.le_of_lt_succ (show Fintype.card {x // ThreeEq a b c t x} < 4 by simpa using h)

/-- Uniform probability on functions satisfying separate restrictions. -/
theorem prob_pi {ι Ω : Type} [Fintype ι] [Fintype Ω] (P : ι → Ω → Prop) :
    prob (fun x : ι → Ω => ∀ i, P i (x i)) = ∏ i, prob (P i) := by
  classical
  let e : {x : ι → Ω // ∀ i, P i (x i)} ≃ ((i : ι) → {y : Ω // P i y}) :=
    { toFun := fun x i => ⟨x.val i,x.property i⟩
      invFun := fun y => ⟨fun i => (y i).val,fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [prob, Nat.card_congr e, Nat.card_pi, Nat.cast_prod, prod_div_distrib]

theorem prob_three {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (t : ℝ) :
    prob (ThreeEq a b c t) ≤ 3/8 := by
  have h : (Nat.card {x // ThreeEq a b c t x} : ℝ) ≤ 3 := by exact_mod_cast card_three ha hb hc t
  have e : Nat.card Triple = 8 := by simp [Triple]
  rw [prob,e,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem prob_three_pi {ι : Type} [Fintype ι] {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (t : ι → ℝ) :
    prob (fun x : ι → Triple => ∀ i, ThreeEq a b c (t i) (x i)) ≤
      (3/8 : ℝ) ^ Fintype.card ι := by
  rw [prob_pi (fun i => ThreeEq a b c (t i))]
  simpa only [prod_const, card_univ] using prod_le_prod₀ (s := (univ : Finset ι))
    (fun i _ => prob_nonneg (ThreeEq a b c (t i))) (fun i _ => prob_three ha hb hc (t i))

/-- Randomly moving within a fibre by permutations preserves the uniform law. -/
theorem prob_randomize {Ω T : Type} [Fintype Ω] [Fintype T] [Nonempty T]
    (P : Ω → Prop) (e : T → Ω ≃ Ω) :
    prob P = mean (fun A => prob (fun t => P (e t A))) := by
  let f : Ω × T ≃ Ω × T :=
    { toFun := fun p => ((e p.2) p.1,p.2)
      invFun := fun p => ((e p.2).symm p.1,p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← prob_prod (fun A t => P (e t A))]
  symm
  exact (prob_equiv f (Q := fun p => P p.1) (fun _ => Iff.rfl)).trans (prob_fst P)

theorem prob_randomize_le {Ω T : Type} [Fintype Ω] [Fintype T] [Nonempty T] [Nonempty Ω]
    (P : Ω → Prop) (e : T → Ω ≃ Ω) (p : ℝ)
    (h : ∀ A, prob (fun t => P (e t A)) ≤ p) : prob P ≤ p := by
  rw [prob_randomize P e]
  exact (mean_mono h).trans_eq (mean_const p)

end Bernoulli
