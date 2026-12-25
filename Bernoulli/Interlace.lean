module

public import Bernoulli.TorsionPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation of the maximizing threshold through a cyclic extension
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Real

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {K U : AddSubgroup G} {d e j : ℕ}
variable [Finite G]

theorem num_real (K : AddSubgroup G) (d : ℕ) : 0 < (num K d:ℝ) := Nat.cast_pos.mpr (num_pos _ _)

theorem log_link (hd : 0 < d) (he : 0 < e) :
    log (d.gcd e) + log (d.lcm e) = log d + log e := by
  have hg := Nat.gcd_pos_of_pos_left e hd
  have hl := Nat.lcm_pos hd he
  rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity),
    ← Nat.cast_mul,← Nat.cast_mul,Nat.gcd_mul_lcm]

theorem Peak.reduce (h : Peak K j e) (hd : 0 < d) :
    score K j d ≤ score K j (d.gcd e) := by
  have hl := h.above _ (Nat.lcm_pos hd h.pos)
  have hn := log_le_log (mul_pos (num_real K d) (num_real K e)) (show
    (num K d:ℝ) * num K e ≤ (num K (d.lcm e):ℝ) * num K (d.gcd e) by
    exact_mod_cast num_lcm K d e)
  rw [log_mul (num_real _ _).ne' (num_real _ _).ne',
    log_mul (num_real _ _).ne' (num_real _ _).ne'] at hn
  unfold score at *
  linarith only [hl,hn,congrArg (fun a => (j:ℝ) * a) (log_link hd h.pos)]

def Interlaces (K : AddSubgroup G) (M : AddSubgroup H) :=
  ∀ d e : ℕ, 0 < d → e ∣ d →
    num M d * num K e * e ≤ num M e * num K d * d

variable [Finite H] {M : AddSubgroup H}

theorem Interlaces.delta (h : Interlaces K M) (j : ℕ) (hd : 0 < d) (he : e ∣ d) :
    score M (j+1) d - score M (j+1) e ≤ score K j d - score K j e := by
  have hp := Nat.pos_of_dvd_of_pos he hd
  have hh := log_le_log (mul_pos (mul_pos (num_real M d) (num_real K e)) (Nat.cast_pos.mpr hp))
    (show (num M d:ℝ) * num K e * e ≤ (num M e:ℝ) * num K d * d by
      exact_mod_cast h _ _ hd he)
  rw [log_mul (mul_pos (num_real _ _) (num_real _ _)).ne' (by positivity),
    log_mul (num_real _ _).ne' (num_real _ _).ne',
    log_mul (mul_pos (num_real _ _) (num_real _ _)).ne' (by positivity),
    log_mul (num_real _ _).ne' (num_real _ _).ne'] at hh
  simp only [score,Nat.cast_add,Nat.cast_one]
  linarith only [hh]

theorem Interlaces.dvd (h : Interlaces K M) (j : ℕ) : pivot M (j+1) ∣ pivot K j := by
  let a := pivot M (j+1)
  let b := pivot K j
  have ha := pivot_best M (j+1)
  have hn : 0 < a := ha.pos
  have ht := h.delta j hn (Nat.gcd_dvd_left a b)
  have h1 := (pivot_best K j).reduce hn
  by_contra hf
  have hs : a.gcd b < a := lt_of_le_of_ne (Nat.gcd_le_left _ hn)
    (fun he => hf (he ▸ (Nat.gcd_dvd_right a b) : a ∣ b))
  have hu := ha.first _ (Nat.gcd_pos_of_pos_left b hn) hs
  unfold a b at *
  linarith only [ht,hu,h1]

theorem step_cost (K : AddSubgroup G) (M : AddSubgroup H) (j : ℕ)
    {k : ℕ} (hk : 0 < k)
    (he : num M (pivot M (j+1)) * pivot M (j+1) ≤ num K (pivot M (j+1)) * k^2) :
    W M (j+1) ≤ W K (j+2) + 2*log k := by
  have hd := (pivot_best M (j+1)).pos
  have hh := log_le_log (mul_pos (num_real M _) (Nat.cast_pos.mpr hd))
    (show (num M (pivot M (j+1)):ℝ) * pivot M (j+1) ≤
      (num K (pivot M (j+1)):ℝ) * (k:ℝ)^2 by exact_mod_cast he)
  rw [log_mul (num_real _ _).ne' (by positivity),log_mul (num_real _ _).ne' (by positivity),
    log_pow,Nat.cast_ofNat] at hh
  have hl := lower K (j+2) hd
  simp only [W,score,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hl ⊢
  linarith only [hl,hh]

end Bernoulli.Profile
