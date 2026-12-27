module

public import Bernoulli.ColumnRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A relative sign for each edge and factorization of the corner determinant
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

noncomputable def tone (A : Sample (Pos n)) (u : Full n) (θ : ℝ) (k i j : Pos n) : ℝ :=
  θ * if 0 ≤ link A u k i j then 1 else -1

noncomputable def misfit (A : Sample (Pos n)) (u : Full n) (θ σ : ℝ) (k i j : Pos n) :=
  link A u k i j - θ*σ*(rootD A u k i * rootD A u k j)

noncomputable def rayDist (A : Sample (Pos n)) (u : Full n) (σ : ℝ) (k i j : Pos n) :=
  rms (ray A u k i - σ • ray A u k j)

theorem tone_phase (hθ : Phase θ) (A : Sample (Pos n)) (u : Full n) (k i j : Pos n) :
    Phase (tone A u θ k i j) := by
  apply hθ.mul
  split
  · exact Or.inl rfl
  exact Or.inr rfl

theorem tone_eq (hθ : Phase θ) (hs : tone A u θ k i j = σ) :
    link A u k i j = θ*σ*|link A u k i j| := by
  rw [←hs,tone,hθ.mul_cancel]
  split
  next h => rw [abs_of_nonneg h,one_mul]
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem misfit_abs (hθ : Phase θ) (hs : tone A u θ k i j = σ) :
    |misfit A u θ σ k i j| = |rootD A u k i * rootD A u k j - (|link A u k i j|)| := by
  have hσ : Phase σ := hs ▸ tone_phase hθ A u k i j
  have he : misfit A u θ σ k i j =
      θ*σ*(|link A u k i j| - rootD A u k i * rootD A u k j) := by
    rw [misfit,mul_sub,←tone_eq hθ hs]
  rw [he,abs_mul,(hθ.mul hσ).abs,one_mul,abs_sub_comm]

theorem corner_factor (hi : Site A u K R L θ k i) (hj : Site A u K R L θ k j)
    (hs : tone A u θ k i j = σ) :
    |det2 A u k i j| = (rootD A u k i * rootD A u k j + |link A u k i j|) *
      |misfit A u θ σ k i j| := by
  have he : det2 A u k i j = (rootD A u k i * rootD A u k j + |link A u k i j|) *
      (rootD A u k i * rootD A u k j - |link A u k i j|) := by
    rw [det2,hi.diagonal,hj.diagonal,←sq_sub_sq,sq_abs,mul_pow]
    rw [show θ * rootD A u k i ^ 2 * (θ * rootD A u k j ^ 2) =
        θ^2 * (rootD A u k i ^ 2 * rootD A u k j ^ 2) by ring,hi.phase.square,one_mul]
  have hp := add_nonneg (mul_nonneg (rootD_nn A u k i) (rootD_nn A u k j))
    (abs_nonneg (link A u k i j))
  rw [he,abs_mul,abs_of_nonneg hp,misfit_abs hi.phase hs]

end Bernoulli.Pole
