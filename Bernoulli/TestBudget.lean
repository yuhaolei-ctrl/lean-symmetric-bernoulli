module

public import Bernoulli.RecordPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Costs of untapped rows and the integer records
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

open Real

structure Budget (n d h : ℕ) (s g : ℝ) : Prop where
  slow : 16 ≤ d
  loss : 1000 ≤ g
  room : 1000*s ≤ d*g
  width : 256*d*s ≤ n
  overhead : 4096*d*s*s ≤ n*g
  labels : 64*(1+h*log (2*(n:ℝ)^2+1)) ≤ g

namespace Budget

variable {n d h k u l a f : ℕ} {s g t : ℝ} (p : Budget n d h s g)
include p

theorem k_small (hk : (k:ℝ) ≤ 16*d*s) : 16*k ≤ n := by
  have he := p.width
  have hu : 16*(k:ℝ) ≤ n := by linarith only [he,hk]
  exact_mod_cast hu

theorem record : recordCost n h ^ 2 ≤ exp (n*g/32) := by
  have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← log_le_iff_le_exp (by unfold recordCost; positivity),log_pow,recordCost,
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left p.labels (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

theorem large_part (hk : (k:ℝ) ≤ 16*d*s) (hu : 4*d*u ≤ 5*n)
    (hl : 8*l ≤ 5*n) (ha : n ≤ a+k+u+l) : n ≤ 8*a := by
  have h1 := p.k_small hk
  have h2 : 64*u ≤ 5*n :=
    (Nat.mul_le_mul_right u (Nat.mul_le_mul_left 4 p.slow)).trans hu
  omega

theorem unused (hk : (k:ℝ) ≤ 16*d*s) (hu : 4*d*u ≤ 5*n)
    (ht : t ∈ Set.Icc (0:ℝ) s) :
    ((u:ℝ)+2*k) * t ≤ n*g/64 := by
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h1 : 4*(d:ℝ)*u ≤ 5*n := by exact_mod_cast hu
  have h2 : (u:ℝ)*t ≤ n*g/800 := by
    have he : 0 < (d:ℝ) := Nat.cast_pos.mpr (by have := p.slow; omega)
    apply le_of_mul_le_mul_left _ he
    linarith only [mul_le_mul_of_nonneg_right h1 ht.1,
      mul_le_mul_of_nonneg_left p.room hn,mul_le_mul_of_nonneg_left ht.2 hn]
  have h3 : (k:ℝ)*t ≤ n*g/256 := by
    linarith only [mul_le_mul_of_nonneg_right hk (ht.1.trans ht.2),p.overhead,
      mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α := ℝ) k)]
  linarith only [h2,h3,mul_nonneg hn (show 0 ≤ g from by linarith only [p.loss])]

theorem rate (hk : (k:ℝ) ≤ 16*d*s) (hu : 4*d*u ≤ 5*n) (hl : 8*l ≤ 5*n)
    (ha : n ≤ a+k+u+l) (he : n ≤ a+f+2*k+u) (he' : a+f ≤ n)
    (ht : t ∈ Set.Icc (0:ℝ) s) :
    n*g/32 + a*(4-t-g) + f*(4-t) + n*(t+2) ≤ -(n*g/16) := by
  have h1 : (n:ℝ) ≤ 8*a := by exact_mod_cast p.large_part hk hu hl ha
  have h2 : (n:ℝ) ≤ (a:ℝ)+f+2*k+u := by exact_mod_cast he
  have h3 : (a:ℝ)+f ≤ n := by exact_mod_cast he'
  linarith only [mul_le_mul_of_nonneg_right h2 ht.1,h3,p.unused hk hu ht,
    mul_le_mul_of_nonneg_right h1 (by linarith only [p.loss] : 0 ≤ g),
    mul_le_mul_of_nonneg_left p.loss (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) n]

end Budget

end Bernoulli.Spectrum
