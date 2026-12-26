module

public import Bernoulli.PriceBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applying the probability estimate to a cyclic test
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real Parity

variable {n m l u t : ℕ}
variable {q : ℕ} [NeZero q]
open Spectrum Matrix
variable {I : Type} [Fintype I]

def singletonRow (v : I → ZMod q) : I → Unit → ZMod q := fun i _ => v i

omit [NeZero q] in
theorem singleton_walk (v : I → ZMod q) (x : I → Bool) :
    walk (singletonRow v) univ x = fun _ => walk v univ x := by
  funext j
  rw [walk,Finset.sum_apply,walk]
  apply sum_congr rfl
  intro i _
  cases x i <;> rfl

theorem order_bound (v : I → ZMod q) :
    addOrderOf v ≤ #(members (space (singletonRow v))) := by
  let V := space (singletonRow v)
  have hv : v ∈ V := by
    refine ⟨fun _ => 1,?_⟩
    ext i
    simp [singletonRow,dotProduct]
  have hu := addOrderOf_dvd_natCard (⟨v,hv⟩ : V)
  rw [← AddSubgroup.addOrderOf_coe] at hu
  let e : V ≃ members V :=
    ⟨fun x => ⟨x.val,mem_members.mpr x.property⟩,fun x => ⟨x.val,mem_members.mp x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := Nat.le_of_dvd Nat.card_pos hu
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h

variable [DecidableEq I]

theorem heavy_of_atom {z s : ℝ} {A : Sample I} (ha : ¬ BitSingular A)
    {v : I → ZMod q} (hv : v ∈ nullGroup q A) (hl : z < log (addOrderOf v))
    (hp : exp (-s) ≤ atom (walk v univ) 0) : Heavy I Unit q z s A := by
  refine ⟨ha,singletonRow v,?_,hl.trans_le (log_le_log
    (Nat.cast_pos.mpr (addOrderOf_pos _)) (Nat.cast_le.mpr (order_bound v))),0,?_⟩
  · intro i
    rw [singleton_walk,← binary_mulVec,mem_nullGroup.mp hv]
    rfl
  · exact hp.trans (prob_mono fun x hx => by rw [singleton_walk,hx]; rfl)

def Reject (q : ℕ) [NeZero q] (n l u t : ℕ) (A : Sample (Fin m)) :=
  ¬BitSingular A ∧ ∃ v ∈ nullGroup q A,
    (l:ℝ)*length n t ≤ 10^6 * log (addOrderOf v) ∧
    exp (-price n u t) ≤ atom (walk v univ) 0

theorem reject_cost (q : ℕ) [NeZero q] (h : Band n l u t) (hm : m ≤ n) (hm' : n ≤ 2*m) :
    prob (Reject (m := m) q n l u t) ≤ exp (-(10*(n:ℝ))) := by
  have hd : NeZero (depth t) := ⟨(lt_of_lt_of_le (by decide : 0 < 16) (depth_pos h.lo)).ne'⟩
  have p : Budget (Fintype.card (Fin m)) (depth t) (Fintype.card Unit) (price n u t)
      (slack n t) := by simpa using h.budget hm hm'
  have hh := quotient_tail (q := q) (I := Fin m) (D := Unit) p
    (by rw [Fintype.card_fin]; exact hm.trans_lt h.window.hi)
    (by linarith only [h.one] : 1 ≤ 1000 * (t:ℝ))
  rw [Fintype.card_fin] at hh
  refine le_trans (prob_mono ?_) (hh.trans (exp_le_exp.mpr ?_))
  · rintro A ⟨ha,v,hv,hl,hp⟩
    apply heavy_of_atom ha hv _ hp
    have he := mul_le_mul_of_nonneg_left h.long (Nat.cast_nonneg (α := ℝ) l)
    have hi := one_le_pow₀ (Size.positive h.window) (n := 2)
    linarith only [hl,h.threshold hm,he,hi]
  · have hc : (n:ℝ) ≤ 2*m := by exact_mod_cast hm'
    linarith only [hc,mul_le_mul_of_nonneg_left h.slack_big (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) m]

end Bernoulli.Profile
