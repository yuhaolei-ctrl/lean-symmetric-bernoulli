module

public import Bernoulli.RmsNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entrywise consequences of uniform mass on dense subsets
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}
open Bulk

theorem mass_upper (h : ∀ j ∈ S, |x j| ≤ b) :
    mass S x ≤ b^2 * sizeR n := by
  have he (j : Pos n) (hj : j ∈ S) : x j ^ 2 ≤ b^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j hj) 2
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh
  rw [← card_pos_real]
  exact hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ S)) (sq_nonneg _))

theorem Family.propagate (H : Family A u K τ) (hk : Regular K u k) (hv : Local A k v)
    (hs : τ * sizeR n ≤ (#S:ℝ)) (hb : 0 ≤ b) (hh : ∀ j ∈ S, |v j| ≤ b) :
    rms v ≤ K*b := by
  have h1 := (H.mass_bound hk hv hs).trans (mass_upper hh)
  have hp := H.range.pos
  apply rms_bound (by positivity)
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)] at h1
  exact h1.trans_eq (by ring)

theorem Family.few_low (H : Family A u K τ) (hk : Regular K u k) (hv : Local A k v)
    (hne : v ≠ 0) (hl : ∀ j ∈ S, |v j| ≤ rms v / K^2) :
    (#S:ℝ) < τ * sizeR n := by
  have hp := H.range.pos
  have hm := rms_pos hne
  by_contra! he
  have ht := H.propagate hk hv he (by positivity) hl
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  have hh : K < K^2 := by nlinarith only [H.range.big]
  exact (mul_lt_mul_of_pos_left hh hm).not_ge (ht.trans_eq (mul_comm _ _))

theorem Range.few_high (hs : Range n K τ) (hne : x ≠ 0)
    (hh : ∀ i ∈ S, K * rms x ≤ |x i|) :
    (#S:ℝ) ≤ τ * sizeR n := by
  have hp := hs.pos
  have he (i) (hi : i ∈ S) : (K*rms x)^2 ≤ (x i)^2 :=
    (pow_le_pow_left₀ (mul_nonneg hp.le (rms_nn _)) (hh i hi) 2).trans_eq (sq_abs _)
  have hb := (sum_le_sum he).trans (mass_le _ _)
  rw [sum_const,nsmul_eq_mul,mul_pow,rms_energy x] at hb
  have hc : (#S:ℝ)*K^2 ≤ sizeR n :=
    le_of_mul_le_mul_right (by linarith only [hb]) (sq_pos_of_pos (rms_pos hne))
  refine le_trans ((le_div_iff₀ (by positivity)).mpr hc) ?_
  have hK := one_div_le_one_div_of_le hp (le_self_pow₀ hs.one (by decide : 2 ≠ 0))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hK.trans hs.low) (size_pos n).le)

end Bernoulli.Pole
