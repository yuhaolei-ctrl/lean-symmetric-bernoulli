module

public import Bernoulli.AxisPattern
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The small image of an off-axis remainder determines a Boolean pattern
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}
variable {v w u : Fin n → ℝ} {E T₀ : Finset (Fin n)}
variable {z : I → ℤ} {X : I → Bool} {d₀ : ℤ} {x₀ : Fin n → Bool}

noncomputable def remainder (x : I → ℝ) (i : I) :=
  x - (x i) • (Pi.single i (1:ℝ))

theorem remainder_energy (x : I → ℝ) (i : I) :
    energy (remainder x i) = mass (univ.erase i) x := by
  have h : remainder x i = keep (univ.erase i) x := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [remainder,keep]
    simp [remainder,keep,hj]
  rw [h,keep_energy]

theorem off_image (hA : ¬BitSingular A) (X : I → Bool) (i j : I) :
    (mat A *ᵥ remainder (solveCol A X) i) j =
      (∑ k, remainder (solveCol A X) i k) -
        2*(bit (X j) - solveCol A X i * bit (oldCol A i j)) := by
  rw [signed_image,remainder,mulVec_sub,solveCol_eq hA,mulVec_smul,mulVec_single_one]
  rfl

theorem same_outside (hx : Admissible Fresh A X)
    (hj : j ∉ errors (1/2) (mat A *ᵥ remainder (solveCol A X) i))
    {k : I} (hk : k ∉ errors (1/2) (mat A *ᵥ remainder (solveCol A X) i))
    (he : oldCol A i j = oldCol A i k) : X j = X k := by
  have h1 := small_after hj
  have h2 := small_after hk
  rw [off_image hx.1,he,abs_le] at h1
  rw [off_image hx.1,abs_le] at h2
  generalize bit (oldCol A i k) = b₁ at h1 h2
  cases hj' : X j <;> cases hk' : X k
  · rfl
  · norm_num [hj',hk',bit] at h1 h2
    linarith only [h1,h2]
  · norm_num [hj',hk',bit] at h1 h2
    linarith only [h1,h2]
  rfl

theorem forced_pattern (hx : Admissible Fresh A X) (i : I) :
    ∃ f : Bool → Bool, ∀ j ∉ errors (1/2) (mat A *ᵥ remainder (solveCol A X) i),
      X j = f (oldCol A i j) := by
  classical
  let T := errors (1/2) (mat A *ᵥ remainder (solveCol A X) i)
  let Q := fun b j => j ∉ T ∧ oldCol A i j = b
  let f := fun b => if h : ∃ j, Q b j then X h.choose else false
  refine ⟨f,fun j hj => ?_⟩
  have he : ∃ k, Q (oldCol A i j) k := ⟨j,hj,rfl⟩
  unfold f
  rw [dite_eq_left he]
  exact same_outside hx hj he.choose_spec.1 he.choose_spec.2.symm

end Bernoulli.Gap
