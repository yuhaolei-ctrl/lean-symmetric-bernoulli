module

public import Bernoulli.CloseRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Different signs on a common neighbor require a large entry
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
variable {H : Family A u K τ} {ht : Table A u K R}
set_option maxHeartbeats 500000
variable {θ σ φ ψ M : ℝ}
variable {G : Arena A u K τ R L b k}
variable {hi : Site A u K R L θ k i} {hj : Site A u K R L θ k j}

theorem opposite_gap (hσ : Phase σ) (hψ : Phase ψ) (hne : σ ≠ ψ) (x y z : ℝ) :
    2 * |z| ≤ |x-y| + |x-σ*z| + |y-ψ*z| := by
  have he : σ*z - ψ*z = 2 * (σ*z) := by rw [hσ.opposite hψ hne]; ring
  have hh := abs_sub ((x-y) + (y-ψ*z)) (x-σ*z)
  rw [show x-y + (y-ψ*z) - (x-σ*z) = σ*z - ψ*z by ring,he,abs_mul,abs_mul,
    hσ.abs,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith only [hh,abs_add_le (x-y) (y-ψ*z)]

theorem Site.opposite (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (hr : Site A u K R L θ k r)
    (hir : Failed A u K R L k i r) (hjr : Failed A u K R L k j r)
    (hne : tone A u θ k i r ≠ tone A u θ k j r) :
    √L < K^18 * |(ray A u k i - ray A u k j) r| := by
  have he := opposite_gap (tone_phase hi.phase A u k i r) (tone_phase hi.phase A u k j r)
    hne (ray A u k i r) (ray A u k j r) (aim A u θ k r)
  have h1 := hir.entry_coarse G hi hr rfl
  have h2 := hjr.entry_coarse G hj hr rfl
  have hR := G.fam.range
  have e₁ := (hR.ramp (by decide : 17 < 120) (abs_nonneg _)).trans h1
  have e₂ := (hR.ramp (by decide : 17 < 120) (abs_nonneg _)).trans h2
  have h3 := hR.climb (by decide : 17 ≤ 18) (abs_nonneg (ray A u k i r - ray A u k j r))
  rw [Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg G.hp.le 17),
    hr.aim_lower G,e₁,e₂,h3,sqrt_pos_of_pos G.pos]

theorem CloseRays.same (h : CloseRays A u K L k S) (G : Arena A u K τ R L b k)
    (hv : ∀ i ∈ S, Site A u K R L θ k i) (hi : i ∈ S) (hj : j ∈ S) :
    Mostly b S (fun r => Failed A u K R L k i r → Failed A u K R L k j r →
      tone A u θ k i r = tone A u θ k j r) := by
  by_cases he : i = j
  · subst j
    apply mostly_of_test
    intro T _ hn
    have ht : T = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => hn a ha fun _ _ => rfl
    simpa only [ht,card_empty,Nat.cast_zero] using G.bpos.le
  apply mostly_of_test
  intro T ht hn
  have hm := sub_ne_zero.mpr ((hv i hi).ray_ne (hv j hj) G he)
  refine le_trans (G.fam.range.few_high (S := T) hm ?_) G.budget
  intro r hr
  have hu := hn r hr
  push Not at hu
  apply le_of_mul_le_mul_left _ (pow_pos G.hp 18)
  exact (h.norm G hi hj).trans (((hv i hi).opposite (hv j hj) G (hv r (ht hr))
    hu.1 hu.2.1 hu.2.2).le)

end Bernoulli.Pole
