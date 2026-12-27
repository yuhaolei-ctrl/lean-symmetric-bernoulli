module

public import Bernoulli.CoarseFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common relative sign on many shared neighbors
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

theorem signed_difference (hσ : Phase σ) (he : φ * ψ = σ) (hψ : Phase ψ)
    (x y t : ℝ) :
    |x - σ*y| ≤ |x - φ*t| + |y - ψ*t| := by
  have hh : σ * (ψ * t) = φ * t := by rw [←he,mul_assoc,hψ.mul_cancel]
  have hu := abs_sub (x - φ*t) (σ * (y - ψ*t))
  rw [abs_mul,hσ.abs,one_mul] at hu
  rw [mul_sub,hh,sub_sub_sub_cancel_right] at hu
  exact hu

theorem Site.shared_sign (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (G : Arena A u K τ R L b k) (hr : Site A u K R L θ k r)
    (hir : Failed A u K R L k i r) (hjr : Failed A u K R L k j r)
    (hσ : Phase σ) (he : tone A u θ k i r * tone A u θ k j r = σ) :
    K^120 * |ray A u k i r - σ * ray A u k j r| ≤ 2 * √L := by
  have hh := signed_difference hσ he (tone_phase hi.phase A u k j r)
    (ray A u k i r) (ray A u k j r) (aim A u θ k r)
  have h1 := hir.entry_coarse G hi hr rfl
  have h2 := hjr.entry_coarse G hj hr rfl
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K^120)]

theorem Arena.relative (G : Arena A u K τ R L b k) (hs : 120*b ≤ (#S:ℝ))
    (hv : ∀ i ∈ S, Site A u K R L θ k i) (hw : Web b S (Failed A u K R L k))
    (hi : i ∈ S) (hj : j ∈ S) :
    ∃ σ, Phase σ ∧ K^115 * rayDist A u σ k i j ≤ √L := by
  obtain ⟨T,ht,hl,hc⟩ := ((hw i hi).both (hw j hj)).keep
  have hp := G.hp
  have hθ := (hv i hi).phase
  obtain ⟨U,hu,hg,σ,hσ,he⟩ := same_phase (S := T)
    (D := fun r s => tone A u θ k i r * tone A u θ k j r = s)
    (fun r _ => ⟨_,(tone_phase hθ A u k i r).mul (tone_phase hθ A u k j r),rfl⟩)
  have hle : b ≤ (#U:ℝ) := by linarith only [hg,hl,hs,G.bpos]
  have hm := (hv i hi).propagate (hv j hj) G hle 120
    (by positivity : 0 ≤ 2 * √L) (σ := σ) fun r hr =>
      (hv i hi).shared_sign (hv j hj) G (hv r (ht (hu hr))) (hc r (hu hr)).1
        (hc r (hu hr)).2 hσ (he r hr)
  refine ⟨σ,hσ,?_⟩
  have ha := G.fam.range.ramp (by decide : 116 < 120) (rayDist_nn A u σ k i j)
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,hm,mul_nonneg hp.le (sqrt_nonneg L)]

end Bernoulli.Pole
