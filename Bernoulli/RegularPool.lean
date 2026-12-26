module

public import Bernoulli.PivotDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large pool of pivots with an upper and lower bound on their coordinates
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

theorem Data.pool_many (H : Data A u) (hk : u k ≠ 0)
    (hf : Diffuse ρ ε (shrink (solution A k) • solution A k))
    (he : 0 < ε) (hr : 0 < ρ) (hK : 0 < K) (hε : (1/K)^2 ≤ ε/2)
    (hρ : (1/K)^2 ≤ ρ/4) :
    ρ/4 * sizeR n ≤ (#(pool K u):ℝ) := by
  have hm := H.enough_many hk hf he hε
  have hl : (#(errors K u):ℝ) ≤ ρ/4 * sizeR n := by
    have he' := (error_cost hK.le u).trans_eq H.length
    have ha : (#(errors K u):ℝ) ≤ sizeR n / K^2 := (le_div_iff₀ (by positivity)).mpr he'
    refine ha.trans ?_
    rw [div_pow,one_pow] at hρ
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hρ (size_pos n).le)
  have hs : available K u ⊆ pool K u ∪ errors K u := by
    intro i hi
    by_cases hi' : |u i| ≤ K
    · exact mem_union_left _ (in_pool.mpr ⟨(mem_filter.mp hi).2,hi'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,not_le.mp hi'⟩)
  have hc : (#(available K u):ℝ) ≤ #(pool K u) + (#(errors K u):ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  rw [sizeR] at hl ⊢
  linarith only [hl,hm,hc,hr,mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)]

structure Range (n : ℕ) (K τ : ℝ) : Prop where
  big : 100 ≤ K
  tp : 0 < τ
  low : 1/K ≤ τ
  large : K^10 ≤ n

theorem Range.pos (hR : Range n K τ) : 0 < K := by linarith only [hR.big]
theorem Range.one (hR : Range n K τ) : 1 ≤ K := by linarith only [hR.big]

theorem Range.pow (hR : Range n K τ) {a b : ℕ} (h : a ≤ b) : K^a ≤ K^b :=
  pow_le_pow_right₀ hR.one h

theorem Range.k_le (hR : Range n K τ) : K ≤ n :=
  (le_self_pow₀ hR.one (by decide : 10 ≠ 0)).trans hR.large

theorem Range.n100 (hR : Range n K τ) : 100 ≤ (n:ℝ) := hR.big.trans hR.k_le

theorem Range.plenty (hR : Range n K τ) : 100 ≤ τ * sizeR n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hR.low (size_pos n).le)
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hR.pos,sizeR]
  have ht : K^2 ≤ (n:ℝ) := (hR.pow (by decide : 2 ≤ 10)).trans hR.large
  linarith only [ht,mul_le_mul_of_nonneg_right hR.big hR.pos.le]

structure Family (A : Sample (Pos n)) (u : Full n) (K τ : ℝ) : Prop extends Data A u where
  range : Range n K τ
  dense : 10000000 * τ * sizeR n ≤ (#(pool K u):ℝ)
  gaps : ∀ k, Regular K u k → NoGaps (τ/4) ((1/K)^2) (minor A k)

end Bernoulli.Pole
