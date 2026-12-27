module

public import Bernoulli.RelativeSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A large class of mutually close normalized columns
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

theorem rayDist_one (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :
    rayDist A u 1 k i j = rms (ray A u k i - ray A u k j) := by
  rw [rayDist,one_smul]

theorem rayDist_triangle (A : Sample (Pos n)) (u : Full n) (σ : ℝ) (k i j r : Pos n) :
    rayDist A u 1 k i j ≤ rayDist A u σ k i r + rayDist A u σ k j r := by
  rw [rayDist_one]
  have h := rms_sub (ray A u k i - σ • ray A u k r) (ray A u k j - σ • ray A u k r)
  rw [sub_sub_sub_cancel_right] at h
  exact h

def CloseRays (A : Sample (Pos n)) (u : Full n) (K L : ℝ) (k : Pos n) (S : Finset (Pos n)) :=
  ∀ i ∈ S, ∀ j ∈ S, K^114 * rayDist A u 1 k i j ≤ √L

theorem Arena.close (G : Arena A u K τ R L b k) (hs : 120*b ≤ (#S:ℝ))
    (hv : ∀ i ∈ S, Site A u K R L θ k i) (hw : Web b S (Failed A u K R L k)) :
    ∃ T ⊆ S, 60*b ≤ (#T:ℝ) ∧ CloseRays A u K L k T := by
  obtain ⟨r,hr⟩ := pick_mem (show 0 < (#S:ℝ) by linarith only [hs,G.bpos])
  obtain ⟨T,ht,hl,σ,_,he⟩ := same_phase (S := S)
    (D := fun i s => K^115 * rayDist A u s k i r ≤ √L)
    (fun _ hi => G.relative hs hv hw hi hr)
  refine ⟨T,ht,by linarith only [hl,hs],?_⟩
  intro i hi j hj
  have hm := mul_le_mul_of_nonneg_left (rayDist_triangle A u σ k i j r)
    (pow_nonneg G.hp.le 115)
  have ha := G.fam.range.ramp (by decide : 114 < 115) (rayDist_nn A u 1 k i j)
  linarith only [ha,hm,he i hi,he j hj,sqrt_nonneg L]

theorem CloseRays.norm (h : CloseRays A u K L k S) (G : Arena A u K τ R L b k)
    (hi : i ∈ S) (hj : j ∈ S) :
    K^18 * (K * rms (ray A u k i - ray A u k j)) ≤ √L := by
  have hh := h i hi j hj
  rw [rayDist_one] at hh
  have hg := G.fam.range.climb (by decide : 19 ≤ 114)
    (rms_nn (ray A u k i - ray A u k j))
  linarith only [hh,hg]

end Bernoulli.Pole
