module

public import Bernoulli.TailRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tails over prime fields with the natural geometric factor
-/

@[expose] public section

namespace Bernoulli

open Matrix

variable {q m k n a l : ℕ}

theorem transient_cost (hk : 2*k ≤ a) (hl : 4*a ≤ l) (r : ℕ) :
    (1/2:ℝ)^r * 2^a * (3/4:ℝ)^l ≤ (1/2:ℝ)^k := by
  refine (mul_le_mul (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 2^a)
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := r)))
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hl)
      (by positivity) (by positivity)).trans ?_
  rw [pow_mul,← mul_pow]
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem envelope_le (h : MixRange q m k a) (hl : 4*a ≤ l) (r : ℕ) :
    envelope q a k l r ≤ (1/((q:ℝ)-1))^r + (1+5*((a+l:ℕ):ℝ))*(1/2:ℝ)^k := by
  have ht := h.slack
  have hc := transient_cost (by omega : 2*k ≤ a) hl r
  unfold envelope
  refine (add_le_add (add_le_add le_rfl hc) le_rfl).trans ?_
  rw [Nat.cast_add]
  have hp : (0:ℝ) ≤ a*(1/2:ℝ)^k := by positivity
  linarith only [hp]

variable [Fact q.Prime]

theorem prime_tail (h : MixRange q m k (n/5))
    (T : Matrix (Fin n) (Fin n) (ZMod q)) (hs : Tᵀ = T) (r : ℕ) :
    prob (fun A => r ≤ defect (binary (ZMod q) A + T)) ≤
      (1/((q:ℝ)-1))^r + (1+5*(n:ℝ))*(1/2:ℝ)^k := by
  suffices ∀ a l : ℕ, MixRange q m k a → 4*a ≤ l →
      ∀ T : Matrix (Fin (a+l)) (Fin (a+l)) (ZMod q), Tᵀ = T →
      rankTail T r ≤ (1/((q:ℝ)-1))^r + (1+5*((a+l:ℕ):ℝ))*(1/2:ℝ)^k by
    have he := this (n/5) (n-n/5) h (by omega)
    rw [show n/5 + (n-n/5) = n by omega] at he
    exact he T hs
  intro a l ha hl D hd
  exact (rankTail_path ha D hd r).trans (envelope_le ha hl r)

theorem prime_singular (h : MixRange q m k (n/5))
    (T : Matrix (Fin n) (Fin n) (ZMod q)) (hs : Tᵀ = T) :
    prob (fun A => (binary (ZMod q) A + T).det = 0) ≤
      1/((q:ℝ)-1) + (1+5*(n:ℝ))*(1/2:ℝ)^k := by
  have he := prime_tail h T hs 1
  rw [pow_one] at he
  exact (prob_congr fun _ => defect_pos.symm).trans_le he

theorem prime_divides_det (h : MixRange q m k (n/5))
    (T : Matrix (Fin n) (Fin n) ℤ) (hs : Tᵀ = T) :
    prob (fun A => (q:ℤ) ∣ (intBits A + T).det) ≤
      1/((q:ℝ)-1) + (1+5*(n:ℝ))*(1/2:ℝ)^k := by
  let f := Int.castRingHom (ZMod q)
  have ht : (f.mapMatrix T)ᵀ = f.mapMatrix T := by
    change f.mapMatrix Tᵀ = _
    rw [hs]
  refine le_trans ?_ (prime_singular h _ ht)
  apply prob_mono
  intro A ha
  rw [← cast_binary,← map_add,← RingHom.map_det,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ha

end Bernoulli
