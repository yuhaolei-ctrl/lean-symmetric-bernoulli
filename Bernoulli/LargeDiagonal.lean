module

public import Bernoulli.ArmBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large diagonal values cannot be adjacent in the failure graph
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

theorem Failed.large_excluded (h : Failed A u K R L k i j) (G : Arena A u K τ R L b k)
    (hi : Stalk A u K R L k i) (hj : Stalk A u K R L k j)
    (hdi : K^12 * L < |edge A u k i|) (hdj : K^12 * L < |edge A u k j|) : False := by
  have hR := G.fam.range
  have hL := G.pos
  have hp := G.hp
  have hh := h.high
  have hm := hR.large_arm hL hi.comp.2 hj.comp.2 hdi hdj hh
  have hg := hh
  rw [h.sym G] at hg
  have hm' := hR.large_arm hL hj.comp.2 hi.comp.2 hdj hdi hg
  rw [mul_comm |edge A u k j|] at hm'
  have hs : 50 * |det2 A u k i j| ≤ |edge A u k i| * |edge A u k j| := by
    have hd := h.det G
    have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 200) hR.one)
      (abs_nonneg (det2 A u k i j))
    have he := mul_le_mul_of_nonneg_left (ht.trans hd) (by norm_num : (0:ℝ) ≤ 50)
    rw [one_mul,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 50)] at he
    exact he.trans (max_le hm hm')
  have hi' : 100 * |link A u k i j| ≤ |edge A u k i| := by
    linarith only [hh,hR.ramp (by decide : 9 < 12) hL.le,hdi]
  have hj' := (hh.trans (hR.climb (by decide : 9 ≤ 12) hL.le)).trans hdj.le
  have hx := mul_le_mul hi' hj' (abs_nonneg _) (abs_nonneg _)
  have h₀ : 0 < |edge A u k i| * |edge A u k j| :=
    mul_pos (lt_trans (by positivity) hdi) (lt_trans (by positivity) hdj)
  linarith only [h₀,hs,hx,det2_error A u k i j]

theorem Arena.small_diags (G : Arena A u K τ R L b k)
    (hv : ∀ i ∈ S, Stalk A u K R L k i) (hw : Web b S (Failed A u K R L k)) :
    Mostly b S (fun i => |edge A u k i| ≤ K^12 * L) := by
  apply mostly_of_test
  intro T ht hn
  by_contra! hl
  obtain ⟨i,hi⟩ := pick_mem (G.bpos.trans hl)
  obtain ⟨j,hj,hf⟩ := ((hw i (ht hi)).shrink ht).pick hl
  exact hf.large_excluded G (hv i (ht hi)) (hv j (ht hj))
    (lt_of_not_ge (hn i hi)) (lt_of_not_ge (hn j hj))

end Bernoulli.Pole
