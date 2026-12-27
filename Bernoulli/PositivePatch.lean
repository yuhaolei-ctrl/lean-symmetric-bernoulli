module

public import Bernoulli.SingleTone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluding the positive sign by contraction at a pair of maximal distance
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
variable {P : Patch A u K R L b θ σ k S}

theorem Patch.diameter (P : Patch A u K R L b θ σ k S) (G : Arena A u K τ R L b k) :
    ∃ i ∈ S, ∃ j ∈ S, 0 < rayDist A u 1 k i j ∧
      ∀ x ∈ S, ∀ y ∈ S, rayDist A u 1 k x y ≤ rayDist A u 1 k i j := by
  obtain ⟨i,hi,j,hj,hm⟩ := max_pair (rayDist A u 1 k)
    (show 0 < (#S:ℝ) by linarith only [P.large,G.bpos])
  obtain ⟨x,hx,y,hy,hne⟩ := P.pair G
  have hp : 0 < rayDist A u 1 k x y := by
    rw [rayDist_one]
    exact rms_pos (sub_ne_zero.mpr ((P.site x hx).ray_ne (P.site y hy) G hne))
  exact ⟨i,hi,j,hj,hp.trans_le (hm x hx y hy),hm⟩

theorem Patch.common (P : Patch A u K R L b θ σ k S)
    (hi : i ∈ S) (hj : j ∈ S) :
    ∃ T ⊆ S, b ≤ (#T:ℝ) ∧ ∀ r ∈ T, Tinted A u K R L θ σ k i r ∧
      Tinted A u K R L θ σ k j r := by
  obtain ⟨T,ht,hl,hh⟩ := ((P.web i hi).both (P.web j hj)).keep
  exact ⟨T,ht,by linarith only [hl,P.large,Nat.cast_nonneg (α := ℝ) (#S)],hh⟩

theorem Patch.positive_impossible (P : Patch A u K R L b θ 1 k S)
    (G : Arena A u K τ R L b k) : False := by
  obtain ⟨i,hi,j,hj,hpos,hm⟩ := P.diameter G
  obtain ⟨T,ht,hl,hh⟩ := P.common hi hj
  have he (r) (hr : r ∈ T) :
      K^150 * |ray A u k i r - 1 * ray A u k j r| ≤ 2 * rayDist A u 1 k i j := by
    obtain ⟨hir,hjr⟩ := hh r hr
    have hv := P.site r (ht hr)
    have h1 := (hir.entry G (P.site i hi) hv hir.sign).trans (hm i hi r (ht hr))
    have h2 := (hjr.entry G (P.site j hj) hv hjr.sign).trans (hm j hj r (ht hr))
    have hg := abs_sub (ray A u k i r - 1 * aim A u θ k r)
      (ray A u k j r - 1 * aim A u θ k r)
    rw [sub_sub_sub_cancel_right] at hg
    rw [one_mul]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hg (pow_nonneg G.hp.le 150)]
  have hc := (P.site i hi).propagate (P.site j hj) G hl 150 (by positivity) he
  have ha := G.fam.range.ramp (by decide : 1 < 150) hpos.le
  rw [pow_one] at ha
  linarith only [hc,ha,mul_pos G.hp hpos]

end Bernoulli.Pole
