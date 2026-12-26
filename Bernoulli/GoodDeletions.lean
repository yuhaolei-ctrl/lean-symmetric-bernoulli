module

public import Bernoulli.RegularPool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All regular deletions inherit no gaps outside the allowed exception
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

theorem Regular.weight (h : Regular K u i) (hk : 0 < K) : 1 ≤ K * |u i| := by
  rw [mul_comm]
  exact (div_le_iff₀ hk).mp h.1

theorem Regular.squared (h : Regular K u i) (hk : 0 < K) : 1 ≤ K^2 * (u i)^2 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (h.weight hk) 2
  rwa [one_pow,mul_pow,sq_abs] at he

theorem Data.regular_energy (H : Data A u) (hk : Regular K u k) (hK : 0 < K) :
    1 + energy (solution A k) ≤ K^2 * sizeR n := by
  rw [H.scale (hk.ne hK),← mul_assoc]
  exact le_mul_of_one_le_left (by linarith only [energy_nonneg (solution A k)]) (hk.squared hK)

theorem Data.regular_light (H : Data A u) (hs : Range n K τ) (hk : Regular K u k) :
    Transfer.Light (minor A k) (headRow (exposed A k)) := by
  refine H.light (hk.ne hs.pos) ?_
  have hn : K^2 ≤ (n:ℝ) := (hs.pow (by decide : 2 ≤ 10)).trans hs.large
  have he := (H.regular_energy hk hs.pos).trans (mul_le_mul_of_nonneg_right hn (size_pos n).le)
  rw [sizeR] at he
  linarith only [he,hs.n100]

theorem Data.family (H : Data A u) (hs : Range n K τ) (he : 0 < ε) (hr : 0 < ρ)
    (ht : 10000000 * τ ≤ ρ/4) (hε : (1/K)^2 ≤ ε/2) (hρ : (1/K)^2 ≤ ρ/4)
    (hβ : (1/K)^2 ≤ β)
    (hc : ¬Spoiled (fun B => ¬(Flat ρ ε B ∧ NoGaps (τ/4) β B)) A) :
    Family A u K τ := by
  refine ⟨H,hs,?_,?_⟩
  · obtain ⟨k,hk,hm⟩ := H.highest
    have hf := (safe_core hc (H.max_light hk hm)).1
    have ha := (H.fits hk).admissible
    have hL : Diffuse ρ ε (shrink (solution A k) • solution A k) :=
      hf _ ha (H.max_solution hk hm)
    exact (mul_le_mul_of_nonneg_right ht (size_pos n).le).trans
      (H.pool_many hk hL he hr hs.pos hε hρ)
  intro k hk v hv U hU
  exact (mul_le_mul_of_nonneg_right hβ (energy_nonneg _)).trans
    ((safe_core hc (H.regular_light hs hk)).2 v hv U hU)

end Bernoulli.Pole
