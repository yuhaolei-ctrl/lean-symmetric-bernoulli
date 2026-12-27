module

public import Bernoulli.AreaFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many successful triples in every deterministic family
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
variable {F : Facet A u K R L θ σ k i j r}

theorem Family.score_lower (H : Family A u K τ) :
    (τ * sizeR n)^3 ≤ score (K^500) A := by
  by_contra! hc
  obtain ⟨R,L,b,k,θ,σ,S,G,hσ,P⟩ := H.patch hc
  rcases hσ with rfl|rfl
  · exact P.positive_impossible G
  exact P.negative_impossible G

open Filter

theorem count_property (hK : 100 ≤ K) (hτ : 0 < τ) : CountProperty K τ := by
  have h1 : 1 ≤ K := by linarith only [hK]
  have h2 : 64 ≤ K^500 :=
    le_trans (by linarith only [hK] : 64 ≤ K) (le_self_pow₀ h1 (by decide : 500 ≠ 0))
  refine ⟨K^500,τ^3,h2,by positivity,Eventually.of_forall ?_⟩
  intro n A u H
  rw [←mul_pow]
  exact H.score_lower

end Bernoulli.Pole
