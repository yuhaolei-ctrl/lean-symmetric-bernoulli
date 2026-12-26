module

public import Bernoulli.IndexQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common upper bound for all target residues
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

open Spectrum

theorem heavy_any {z s : ℝ} {A : Sample I} (ha : ¬ BitSingular A)
    {v : I → ZMod q} (hv : v ∈ nullGroup q A) (hl : z < log (addOrderOf v))
    {a : ZMod q} (hp : exp (-s) ≤ atom (walk v univ) a) : Heavy I Unit q z s A := by
  refine ⟨ha,singletonRow v,?_,hl.trans_le (log_le_log
    (Nat.cast_pos.mpr (addOrderOf_pos _)) (Nat.cast_le.mpr (order_bound v))),fun _ => a,?_⟩
  · intro i
    rw [singleton_walk,← binary_mulVec,mem_nullGroup.mp hv]
    rfl
  · exact hp.trans (prob_mono fun x hx => by rw [singleton_walk,hx])

def FailsShift (q : ℕ) [NeZero q] (n l u t : ℕ) (A : Sample (Fin m)) :=
  ¬BitSingular A ∧ ∃ v ∈ nullGroup q A,
    (l:ℝ)*length n t ≤ 10^6 * log (addOrderOf v) ∧
    ∃ a, exp (-price n u t) ≤ atom (walk v univ) a

theorem fails_shift (q : ℕ) [NeZero q] (h : Band n l u t) (hm : m ≤ n) (hm' : n ≤ 2*m) :
    prob (FailsShift (m := m) q n l u t) ≤ exp (-(10*(n:ℝ))) := by
  have hd : NeZero (Profile.depth t) := ⟨(lt_of_lt_of_le (by decide : 0 < 16) (depth_pos h.lo)).ne'⟩
  have p : Budget (Fintype.card (Fin m)) (Profile.depth t) (Fintype.card Unit) (price n u t)
      (slack n t) := by simpa using h.budget hm hm'
  have hh := quotient_tail (q := q) (I := Fin m) (D := Unit) p
    (by rw [Fintype.card_fin]; exact hm.trans_lt h.window.hi)
    (by linarith only [h.one] : 1 ≤ 1000 * (t:ℝ))
  rw [Fintype.card_fin] at hh
  refine le_trans (prob_mono ?_) (hh.trans (exp_le_exp.mpr ?_))
  · rintro A ⟨ha,v,hv,hl,a,hp⟩
    apply heavy_any ha hv _ hp
    have he := mul_le_mul_of_nonneg_left h.long (Nat.cast_nonneg (α := ℝ) l)
    have hi := one_le_pow₀ (Size.positive h.window) (n := 2)
    linarith only [hl,h.threshold hm,he,hi]
  · have hc : (n:ℝ) ≤ 2*m := by exact_mod_cast hm'
    linarith only [hc,mul_le_mul_of_nonneg_left h.slack_big (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) m]

end Bernoulli.Frame
