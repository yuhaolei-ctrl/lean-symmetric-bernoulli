module

public import Bernoulli.RegularTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform cyclic sample projected onto a finite quotient
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

variable {X G : Type} [AddCommGroup X] [AddCommGroup G] [Fintype X] [Finite G]

theorem uniform_atom (f : X → G) (hf : ∀ x y, f (x+y) = f x + f y)
    (hs : Function.Surjective f) (z : G) :
    prob (fun x => f x = z) = 1 / (Nat.card G:ℝ) := by
  classical
  let := Fintype.ofFinite G
  have he (a : G) : prob (fun x => f x = z) = prob (fun x => f x = a) := by
    obtain ⟨y,hy⟩ := hs (a-z)
    apply prob_equiv (Equiv.addRight y)
    intro x
    change f x = z ↔ f (x+y) = a
    rw [hf,hy]
    exact ⟨fun h => by rw [h,add_sub_cancel],fun h => add_right_cancel
      (h.trans (add_sub_cancel z a).symm)⟩
  have hn : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [eq_div_iff hn.ne',mul_comm,← nsmul_eq_mul,Nat.card_eq_fintype_card,← card_univ,← sum_const]
  refine (sum_congr rfl (fun a _ => he a)).trans ?_
  exact atom_sum_eq_one f (fun _ => mem_univ _)

variable [NeZero q]

noncomputable def rep (x : I → ZMod q) : I → ℤ := fun i => (x i).val

omit [Fintype I] [DecidableEq I] in
@[simp] theorem reduce_rep (x : I → ZMod q) : reduceVec q (rep x) = x := by
  ext i
  simp [rep,reduceVec]

omit [Fintype I] [DecidableEq I] [NeZero q] in
theorem congruence {a b : I → ℤ} (he : reduceVec q a = reduceVec q b) :
    ∃ w : I → ℤ, a = b + (q:ℤ) • w := by
  obtain ⟨w,hw⟩ := (reduce_zero (q := q) (a-b)).mp (by rw [reduce_sub,he,sub_self])
  exact ⟨w,by rw [← hw,add_sub_cancel]⟩

noncomputable def Index (G : Parity.Grid I) := Nat.card ((I → ℤ) ⧸ G)

omit [Fintype I] [DecidableEq I] [NeZero q] in
theorem quotient_eq {G : Parity.Grid I} (hg : ∀ y, (q:ℤ) • y ∈ G)
    {x y : I → ℤ} (h : reduceVec q x = reduceVec q y) : G.mkQ x = G.mkQ y := by
  obtain ⟨v,rfl⟩ := congruence h
  rw [map_add,show G.mkQ ((q:ℤ) • v) = 0 from (Quotient.mk_eq_zero _).mpr (hg v),add_zero]

omit [DecidableEq I] in
theorem quotient_uniform {G : Parity.Grid I} (hg : ∀ y, (q:ℤ) • y ∈ G) (z : I → ℤ) :
    prob (fun x : I → ZMod q => rep x - z ∈ G) = 1 / (Index G:ℝ) := by
  classical
  let f := fun x : I → ZMod q => G.mkQ (rep x)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨v,rfl⟩ := G.mkQ_surjective y
    exact ⟨reduceVec q v,quotient_eq hg (reduce_rep _)⟩
  have : Finite ((I → ℤ) ⧸ G) := Finite.of_surjective f hf
  have ha (x y) : f (x+y) = f x + f y := by
    unfold f
    rw [← map_add]
    apply quotient_eq hg
    rw [reduce_rep]
    exact funext fun i => by simp [reduceVec,rep]
  refine (prob_congr (Q := fun x => f x = G.mkQ z) ?_).trans (uniform_atom f ha hf _)
  intro x
  rw [← sub_eq_zero,show f x = G.mkQ (rep x) from rfl,← map_sub]
  exact (Quotient.mk_eq_zero _).symm

end Bernoulli.Frame
