module

public import Bernoulli.HardLimit
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Growth under doubling in elementary abelian groups

Measure how well a set projects to every linear quotient. An additive
error in log-cardinality absorbs the constant in the covering theorem.
The gain is uniform in the dimension.
-/

@[expose] public section

namespace Bernoulli

open scoped Pointwise

namespace Parity

abbrev F := ZMod 2

variable {V W : Type} [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Finite W]

noncomputable def sizeLog (A : Set V) : ℝ := Real.log (A.ncard:ℝ)

noncomputable def totalLog (V : Type) : ℝ := Real.log (Nat.card V:ℝ)

theorem totalLog_nonneg (V : Type) [Finite V] [Nonempty V] : 0 ≤ totalLog V :=
  Real.log_nonneg (by exact_mod_cast (Nat.card_pos : 0 < Nat.card V))

omit [AddCommGroup V] [Module F V] in
theorem sizeLog_mono {A B : Set V} (ha : A.Nonempty) (h : A ⊆ B) : sizeLog A ≤ sizeLog B := by
  have hA := (Set.ncard_pos (Set.toFinite A)).mpr ha
  exact Real.log_le_log (by positivity) (by exact_mod_cast Set.ncard_le_ncard h)

theorem quotient_log (H : Submodule F V) :
    totalLog V = totalLog (V ⧸ H) + sizeLog (H : Set V) := by
  have he : Nat.card V = Nat.card (V ⧸ H) * (H : Set V).ncard :=
    H.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
  have hh : 0 < (H : Set V).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨0,H.zero_mem⟩
  have : Finite (V ⧸ H) := Finite.of_surjective _ H.mkQ_surjective
  have hz : 0 < Nat.card (V ⧸ H) := Nat.card_pos
  rw [totalLog,he,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  rfl

/-- Log-cardinality at least a proportion of every quotient, up to s. -/
def Spread (A : Set V) (ρ s : ℝ) : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module F U] [Finite U]
    (f : V →ₗ[F] U), Function.Surjective f → ρ * totalLog U - s ≤ sizeLog (f '' A)

variable {ρ s : ℝ} {A : Set V}

theorem Spread.self (h : Spread A ρ s) : ρ * totalLog V - s ≤ sizeLog A := by
  have h' := h V (LinearMap.id : V →ₗ[F] V) Function.surjective_id
  simpa using h'

omit [Finite V] [Finite W] in
theorem Spread.project (h : Spread A ρ s) (f : V →ₗ[F] W) (hf : Function.Surjective f) :
    Spread (f '' A) ρ s := by
  intro U _ _ _ g hg
  rw [Set.image_image]
  exact h U (g.comp f) (hg.comp hf)

noncomputable def gain (ρ : ℝ) : ℝ := ρ + ρ*(1-ρ)/12

theorem gain_range (h : ρ ∈ Set.Icc (0:ℝ) 1) : gain ρ ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := h
  unfold gain
  constructor <;> nlinarith [sq_nonneg (1-ρ)]

theorem spread_arith {m x y z : ℝ} (hr : ρ ∈ Set.Icc (0:ℝ) 1) (hs : 1 ≤ s)
    (hx : ρ*m-s ≤ x) (hz : z ≤ x) (hy : ρ*(m-z)-s ≤ Real.log 2 + 12*(y-x)) :
    gain ρ*m-2*s ≤ y := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h2 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (hr.2.trans (by norm_num : (1:ℝ)≤12)))
  have h3 := mul_le_mul_of_nonneg_left hz hr.1
  have h4 := mul_nonneg hr.1 (by linarith : 0 ≤ s)
  unfold gain
  linarith only [h1,h2,h3,h4,hy,hs]

/-- One convenient way to control the approach of the gain to one. -/
theorem gain_odds {u : ℝ} (hr : ρ ∈ Set.Icc (0:ℝ) 1)
    (h : 1-ρ ≤ u*ρ) : 1-gain ρ ≤ (12/13)*u*gain ρ := by
  have ht : 1-ρ ≤ (12/13)*u*(1+(1-ρ)/12) * ρ + ρ*(1-ρ)/12 := by
    have he := mul_le_mul_of_nonneg_left h
      (show 0 ≤ (12/13)*(1+(1-ρ)/12) by nlinarith [hr.2])
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  unfold gain
  linarith

end Parity
end Bernoulli
