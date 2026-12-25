module

public import Bernoulli.SmallSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting the incoming column

Take any sufficiently large contracted subspace of the smaller
matrix. A vector with large first coordinate and small image under
the bordered matrix forces a small projection onto that subspace.
-/

@[expose] public section

namespace Bernoulli.Bulk

open Module Matrix Sum

variable {I : Type} [Fintype I] {T a : ℝ} {m r : ℕ}
  {B : Sample I} {u : Unit ⊕ I → Bool} {V : Space I}

theorem cross_equiv (P : (I → Bool) → Prop) :
    prob (fun u => P (cross u)) = prob P := by
  let e : (Unit ⊕ I → Bool) ≃ (I → Bool) × Bool :=
    { toFun := fun u => (cross u,u (inl ()))
      invFun := fun p => pack p.2 p.1
      left_inv := fun u => pack_cross u
      right_inv := fun _ => rfl }
  exact (prob_equiv e (Q := fun p => P p.1) fun _ => Iff.rfl).trans (prob_fst P)

theorem image_dot {v : Unit ⊕ I → ℝ} (ht : 0 ≤ T)
    (hv : energy (bits (border B u) *ᵥ v) ≤ T * energy v)
    {z : I → ℝ} (hz : energy (bits B *ᵥ z) ≤ T * energy z) :
    (v (inl ()) * (colVec (cross u) ⬝ᵥ z))^2 ≤ 4*T * energy v * energy z := by
  let y := tailVec (bits (border B u) *ᵥ v)
  have he : v (inl ()) * (colVec (cross u) ⬝ᵥ z) = y ⬝ᵥ z - (bits B *ᵥ z) ⬝ᵥ tailVec v := by
    unfold y
    rw [tail_mul,add_dotProduct,smul_dotProduct,smul_eq_mul,
      dotProduct_comm (bits B *ᵥ tailVec v),dotProduct_mulVec,← mulVec_transpose,bits_symmetric,
      add_sub_cancel_right]
  have h1 := (dot_sq y z).trans (mul_le_mul_of_nonneg_right ((energy_tail _).trans hv)
    (energy_nonneg z))
  have h2 := (dot_sq (bits B *ᵥ z) (tailVec v)).trans
    (mul_le_mul hz (energy_tail v) (energy_nonneg _) (mul_nonneg ht (energy_nonneg _)))
  rw [he]
  linarith only [h1,h2,sq_nonneg ((y ⬝ᵥ z) + (bits B *ᵥ z) ⬝ᵥ tailVec v)]

theorem Distinguished.small (h : Distinguished T a r (border B u))
    (ht : 0 ≤ T) (ha : 0 < a) (hm : 4*T ≤ m*a*a) (hc : Contracts T B V) :
    Small V (m*a) (cross u) := by
  obtain ⟨_,v,hv,he,hi⟩ := h
  intro z hz
  have hh := image_dot ht hv (hc z hz)
  rw [mul_pow,he] at hh
  have hp := ha.trans_le hi
  have h1 : 4*T ≤ m*a*v (inl ()) := hm.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have h2 : (colVec (cross u) ⬝ᵥ z)^2 ≤ m*a * energy z := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [hh,mul_le_mul_of_nonneg_right h1 (mul_nonneg hp.le (energy_nonneg z))]
  by_contra! hf
  have h3 := pow_lt_pow_left₀ hf (show 0 ≤ m*a + energy z from
    add_nonneg (by positivity) (energy_nonneg _)) (by decide : (2:ℕ) ≠ 0)
  linarith only [h3,h2,sq_nonneg ((m:ℝ)*a - energy z)]

theorem distinguished_row (ht : 0 ≤ T) (ha : 0 < a) (hm : 4*T ≤ m*a*a)
    (hs : (Fintype.card I:ℝ) * a ≤ m) (hd : 20*m ≤ r) (B : Sample I) :
    prob (fun u => Distinguished T a r (border B u)) ≤
      (1/2:ℝ)^m * ind (ManySmall T r B) := by
  by_cases hh : ManySmall T r B
  · rw [ind_of_true hh,mul_one]
    obtain ⟨V,hr,hc⟩ := hh
    refine le_trans ?_ ((cross_equiv (Small V (m*a))).le.trans
      (projection_tail ha hs (hd.trans hr)))
    exact prob_mono fun _ h => h.small ht ha hm hc
  rw [ind_of_false hh,mul_zero,prob_of_empty (fun _ h => hh (ManySmall.delete h.1))]

end Bernoulli.Bulk
