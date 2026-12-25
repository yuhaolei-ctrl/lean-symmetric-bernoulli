module

public import Bernoulli.BothKernels
public import Bernoulli.Domination
import Mathlib.Tactic.Ring

/-!
# A rectangular block and its transpose

The two systems use exactly the same bits. We apply a single Fourier
comparison to the joint linear map and keep both kernel conditions.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Sum

variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]

def rectTest (x y : ι → ZMod q) (s : ι × ι → ZMod q) : ι ⊕ ι → ZMod q :=
  Sum.elim (fun i => ∑ j, s (i,j) * y j) (fun j => ∑ i, s (i,j) * x i)

def rectDual (x y : ι → ZMod q) (v : ι ⊕ ι → ZMod q) : ι × ι → ZMod q :=
  fun p => v (inl p.1) * y p.2 + v (inr p.2) * x p.1

omit [DecidableEq ι] [NeZero q] in
theorem rect_phase (x y : ι → ZMod q) (v : ι ⊕ ι → ZMod q) (s : ι × ι → ZMod q) :
    v ⬝ᵥ rectTest x y s = ∑ p, rectDual x y v p * s p := by
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [rectTest,Sum.elim_inl,Sum.elim_inr,rectDual,mul_sum,add_mul,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] [NeZero q] in
theorem rectTest_eq (x y : ι → ZMod q) (s : ι × ι → ZMod q) (a b : ι → ZMod q) :
    rectTest x y s = Sum.elim a b ↔
    (∀ i, ∑ j, s (i,j) * y j = a i) ∧ (∀ j, ∑ i, s (i,j) * x i = b j) := by
  constructor
  · intro he
    exact ⟨fun i => congrFun he (inl i),fun j => congrFun he (inr j)⟩
  · rintro ⟨h1,h2⟩
    funext i
    cases i with
    | inl l => exact h1 l
    | inr r => exact h2 r

omit [DecidableEq ι] in
theorem rect_zero (x y : ι → ZMod q) :
    prob (fun u : ι × ι → Coin 4 => rectTest x y (lazyColumn u) = 0) = bothCost x y := by
  apply prob_equiv (Equiv.curry ι ι (Coin 4))
  intro u
  have hz : (0 : ι ⊕ ι → ZMod q) = Sum.elim (0 : ι → ZMod q) (0 : ι → ZMod q) := by funext z; cases z <;> rfl
  rw [hz,rectTest_eq,funext_iff (f := lazyMatrix q _ *ᵥ y),
    funext_iff (f := (lazyMatrix q _)ᵀ *ᵥ x)]
  rfl

theorem rect_bound (x y a b : ι → ZMod q) :
    prob (fun s : ι × ι → Bool =>
      (∀ i, ∑ j, fieldBit (s (i,j)) * y j = a i) ∧
      (∀ j, ∑ i, fieldBit (s (i,j)) * x i = b j)) ≤ bothCost x y := by
  rw [← rect_zero]
  refine le_trans (le_of_eq (prob_congr ?_))
    (linear_domination (rectTest x y) (rectDual x y) (rect_phase x y) (Sum.elim a b))
  intro s
  exact (rectTest_eq x y (fieldBit ∘ s) a b).symm

omit [NeZero q] in
/-- A bit row times an integer coefficient, reduced modulo q. -/
theorem pick_mod (t : ℤ) (b : Bool) :
    ((pick t b : ℤ) : ZMod q) = fieldBit b * (t : ZMod q) := by
  cases b <;> simp [fieldBit]

theorem int_rect_bound (q : ℕ) [NeZero q] (x y a b : ι → ℤ) :
    prob (fun s : ι × ι → Bool =>
      (∀ i, ∑ j, pick (y j) (s (i,j)) = a i) ∧
      (∀ j, ∑ i, pick (x i) (s (i,j)) = b j)) ≤
      bothCost (fun i => (x i : ZMod q)) (fun i => (y i : ZMod q)) := by
  refine le_trans (prob_mono ?_) (rect_bound _ _ (fun i => (a i : ZMod q)) (fun i => (b i : ZMod q)))
  rintro s ⟨ha,hb⟩
  constructor
  · intro i
    simpa only [Int.cast_sum,pick_mod (q := q)] using congrArg (Int.cast : ℤ → ZMod q) (ha i)
  · intro j
    simpa only [Int.cast_sum,pick_mod (q := q)] using congrArg (Int.cast : ℤ → ZMod q) (hb j)

end Bernoulli
