module

public import Bernoulli.EdgePay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero padding a test vector through one singular intermediate minor
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}
variable {y : ℝ} {b : Bool} {k : ℕ}

open Sum

def pad (e : Unit ⊕ Fin m ≃ Fin (m+1)) : (Fin m → ZMod q) →+ (Fin (m+1) → ZMod q) where
  toFun v := Sum.elim (fun _ => 0) v ∘ e.symm
  map_zero' := by
    ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp
  map_add' x y := by
    ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i <;> simp

omit [NeZero q] in
theorem pad_in (e : Unit ⊕ Fin m ≃ Fin (m+1)) (v : Fin m → ZMod q) :
    pad e v ∘ e = Sum.elim (fun _ => 0) v := by
  change (Sum.elim (fun _ => (0:ZMod q)) v ∘ e.symm) ∘ e = _
  rw [Function.comp_assoc,e.symm_comp_self,Function.comp_id]

omit [NeZero q] in
theorem pad_order (e : Unit ⊕ Fin m ≃ Fin (m+1)) (v : Fin m → ZMod q) :
    addOrderOf (pad e v) = addOrderOf v := by
  apply addOrderOf_injective
  intro x y he
  have ht := congrArg (fun a => a ∘ e) he
  simp only [pad_in] at ht
  exact funext fun i => congrFun ht (inr i)

def down (e : Unit ⊕ Fin m ≃ Fin (m+1)) :
    (Fin (m+1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun x := (x (e (inl ())),cross (x ∘ e))
  invFun p := pack p.1 p.2 ∘ e.symm
  left_inv x := by
    change pack ((x ∘ e) (inl ())) (cross (x ∘ e)) ∘ e.symm = x
    rw [pack_cross,Function.comp_assoc,e.self_comp_symm,Function.comp_id]
  right_inv p := by simp [Function.comp_def,pack]; rfl

omit [NeZero q] in
theorem pad_walk (e : Unit ⊕ Fin m ≃ Fin (m+1)) (v : Fin m → ZMod q) (x : Fin (m+1) → Bool) :
    walk (pad e v) univ x = walk v univ (down e x).2 := by
  unfold walk
  rw [← Equiv.sum_comp e (fun i => pick (pad e v i) (x i)),Fintype.sum_sum_type,
    Fintype.sum_unique]
  have he (i) : pad e v (e i) = Sum.elim (fun _ => 0) v i := congrFun (pad_in e v) i
  simp only [he,Sum.elim_inl,Sum.elim_inr,show ∀ b, pick (0:ZMod q) b = 0 by simp [pick],zero_add]
  rfl

omit [NeZero q] in
theorem pad_cost (e : Unit ⊕ Fin m ≃ Fin (m+1)) (v : Fin m → ZMod q) (z : ℝ) :
    prob (BigHit (pad e v) z) = prob (BigHit v z) := by
  rw [← prob_snd (X := Bool) (BigHit v z)]
  apply prob_equiv (down e)
  intro x
  simp only [BigHit,Hit,pad_order,← map_nsmul,pad_walk]

omit [NeZero q] in
theorem Control.pad_row (h : Control n l u y v) (e : Unit ⊕ Fin m ≃ Fin (m+1)) :
    Control n l u y (pad e v) := by
  refine ⟨by rw [pad_order]; exact h.size,fun t ht => ?_,?_⟩
  · rw [pad_cost]
    exact h.ordinary t ht
  · rw [pad_cost]
    exact h.rare

end Edge

end Bernoulli.Profile
