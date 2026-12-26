module

public import Bernoulli.ZeroCofactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two short solutions from the same extremal pair
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

open Matrix Sum

variable {D : Sample (Fin (m+2))}

abbrev Two (m : ℕ) := Unit ⊕ Unit ⊕ Fin m

noncomputable def witness (D : Sample (Fin (m+2))) (e : Two m ≃ Fin (m+2))
    (i : Unit ⊕ Fin m) := (bits D).adjugate (e (inr i)) (e (inl ()))

theorem witness_kernel (h : ¬HasMinor D) (e : Two m ≃ Fin (m+2)) :
    witness D e ∈ nullSpace (core (relabel e D)) := by
  rw [mem_nullSpace]
  funext i
  let f := fun j => bits D (e (inr i)) j * (bits D).adjugate j (e (inl ()))
  have hs : ∑ j, f j = 0 := by
    change (bits D * (bits D).adjugate) (e (inr i)) (e (inl ())) = 0
    rw [mul_adjugate,Matrix.smul_apply,Matrix.one_apply_ne (fun ht =>
      Sum.inr_ne_inl (e.injective ht)),smul_zero]
  rw [← Equiv.sum_comp e f,Fintype.sum_sum_type,Fintype.sum_unique,
    show f (e (inl ())) = 0 by unfold f; rw [diagonal_zero h,mul_zero],zero_add] at hs
  exact hs

theorem witness_one (hd : ¬ BitSingular D) (h : ¬HasMinor D)
    (e : Two m ≃ Fin (m+2)) (hp : Dominates D (e (inl ())) (e (inr (inl ())))) :
    corank (core (relabel e D)) = 1 := by
  let R := relabel e D
  let v := witness D e
  have hv : v ∈ nullSpace (core R) := witness_kernel h e
  have hx : v (inl ()) ≠ 0 := hp.1
  have hz := border_core R
  have hb : ¬BitSingular (border (core R) (row (inl ()) R)) := by
    rw [hz,← corank_pos,show corank R = corank D from corank_relabel e D,corank_pos]
    exact hd
  have hh : Bernoulli.Hit (core R) (row (inl ()) R) := by
    refine ⟨v,hv,fun he => hb ?_⟩
    exact exists_mulVec_eq_zero_iff.mp ⟨Bernoulli.pad v,
      fun h0 => hx (congrFun h0 (inr (inl ()))),Bernoulli.pad_mem.mpr ⟨hv,he⟩⟩
  have hn : ¬0 < corank (border (core R) (row (inl ()) R)) := mt corank_pos.mp hb
  have he := hh.corank_drop
  change corank (core R) = 1
  omega

theorem bounded_branch {A : Sample (Unit ⊕ Fin m)} (hc : corank A = 1)
    {z : Unit ⊕ Fin m → ℝ} (hz : z ∈ nullSpace A) (hn : z (inl ()) ≠ 0)
    (hm : ∀ i, |z (inr i)| ≤ |z (inl ())|) :
    Branch (core A) (cross (headRow A)) := by
  have hb := (core_invertible_iff hc hz (fun h => hn (congrFun h _))).mpr hn
  have ht := tail_eq_solve hb hz
  let y := solveCol (core A) (cross (headRow A))
  have hh (i) (_ : i ∈ univ) : y i ^ 2 ≤ 1 := by
    have h0 : |(-z (inl ())) * y i| ≤ |z (inl ())| := by
      rw [show (-z (inl ())) * y i = z (inr i) from (congrFun ht i).symm]
      exact hm i
    rw [abs_mul,abs_neg] at h0
    have hu := le_of_mul_le_mul_left (h0.trans_eq (mul_one _).symm) (abs_pos.mpr hn)
    nlinarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]
  refine ⟨hb,?_,?_⟩
  · have he : energy y ≤ m := by simpa [energy] using sum_le_sum hh
    left
    rw [Short,Fintype.card_fin]
    change 1 + energy y ≤ _
    linarith only [he,Nat.cast_nonneg (α := ℝ) m]
  have hs : BitSingular (border (core A) (headRow A)) := by
    rw [headRow,border_core,← corank_pos,hc]
    exact Nat.zero_lt_one
  rw [← (bit_border_singular hb).mp hs]
  cases headRow A (inl ()) <;> simp [Whole,bit]

end Edge

end Bernoulli.Profile
