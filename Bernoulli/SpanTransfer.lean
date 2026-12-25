module

public import Bernoulli.IndependentParts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the possible spans of independent columns

An auxiliary random subspace can account for part of the target dimension.
Once we specify the indices used to complete it, the remaining columns
are independent tests for membership. The possible new spans at fixed
indices form disjoint events.
-/

@[expose] public section

namespace Bernoulli

open Finset Module

variable {K E Ω Γ ι : Type} [Field K] [AddCommGroup E] [Module K E]
  [Fintype Ω] [Fintype Γ]

/-- Probability that one column belongs to the subspace. -/
noncomputable def stepMass (f : Ω → E) (V : Submodule K E) : ℝ :=
  prob fun u => f u ∈ V

/-- The auxiliary space lies inside the target and supplies at least m dimensions. -/
def Ready (Y : Γ → Submodule K E) (m : ℕ) (V : Submodule K E) (y : Γ) : Prop :=
  Y y ≤ V ∧ m ≤ finrank K (Y y)

/-- Space obtained by sampling a list of columns. -/
def sampledSpan (K : Type) [Field K] {E Ω ι : Type} [AddCommGroup E] [Module K E]
    (f : Ω → E) (x : ι → Ω) := colSpace K (f ∘ x)

/-- Space spanned by the auxiliary space and a sublist of the columns. -/
def joined (f : Ω → E) (Y : Γ → Submodule K E) (J : Finset ι)
    (p : Γ × (ι → Ω)) : Submodule K E :=
  Y p.1 ⊔ sampledSpan K f (part J p.2)

variable [Fintype ι] [DecidableEq ι] [Nonempty Ω]

theorem joint_column_tests (f : Ω → E) (Y : Γ → Submodule K E)
    (V : Submodule K E) (J : Finset ι) :
    prob (fun p : Γ × (ι → Ω) => joined f Y J p = V ∧ ∀ i ∉ J, f (p.2 i) ∈ V) =
      atom (joined f Y J) V * stepMass f V ^ (Fintype.card ι - #J) :=
  independent_part_joint J (fun y x => Y y ⊔ sampledSpan K f x = V) (fun u => f u ∈ V)

variable [FiniteDimensional K E]

/-- A transfer bound for one target space, including the independent tests. -/
theorem span_cover (f : Ω → E) (Y : Γ → Submodule K E)
    (m : ℕ) (V : Submodule K E) :
    prob (Ready Y m V) * atom (sampledSpan K f (ι := ι)) V ≤
      ∑ J : Finset ι, atom (joined f Y J) V *
        stepMass f V ^ (Fintype.card ι + m - finrank K V) := by
  let R := fun (J : Finset ι) (p : Γ × (ι → Ω)) =>
    #J + m ≤ finrank K V ∧ joined f Y J p = V ∧ ∀ i ∉ J, f (p.2 i) ∈ V
  rw [atom,← prob_rectangle]
  refine le_trans ?_ ((prob_union_le_sum univ R).trans ?_)
  · apply prob_mono
    rintro ⟨y,x⟩ ⟨⟨hy,hm⟩,hx⟩
    change colSpace K (f ∘ x) = V at hx
    obtain ⟨J,hj,he⟩ := complete_by_columns (f ∘ x) (Y y) (hy.trans hx.ge)
    rw [hx] at hj he
    refine ⟨J,mem_univ _, (Nat.add_le_add_left hm _).trans hj,he,?_⟩
    intro i _
    exact hx.le (mem_colSpace (f ∘ x) i)
  apply sum_le_sum
  intro J _
  by_cases hj : #J + m ≤ finrank K V
  · have hh : prob (R J) ≤
        prob (fun p : Γ × (ι → Ω) => joined f Y J p = V ∧ ∀ i ∉ J, f (p.2 i) ∈ V) :=
      prob_mono fun _ h => h.2
    rw [joint_column_tests] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (prob_nonneg _) (prob_le_one _) (by omega)) (prob_nonneg _))
  · rw [prob_of_empty (P := R J) (fun _ h => hj h.1)]
    exact mul_nonneg (prob_nonneg _) (pow_nonneg (prob_nonneg _) _)

theorem span_transfer (f : Ω → E) (Y : Γ → Submodule K E)
    (m : ℕ) (V : Submodule K E) (w C : ℝ) (hw : 0 ≤ w)
    (hpos : 0 < prob (Ready Y m V))
    (h : w * stepMass f V ^ (Fintype.card ι + m - finrank K V) ≤ C * prob (Ready Y m V)) :
    w * atom (sampledSpan K f (ι := ι)) V ≤
      ∑ J : Finset ι, C * atom (joined f Y J) V := by
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_left_comm, mul_sum]
  refine (mul_le_mul_of_nonneg_left (span_cover f Y m V) hw).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro J _
  have hh : 0 ≤ atom (joined f Y J) V := prob_nonneg _
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right h hh

theorem sum_span_transfer [Nonempty Γ] (f : Ω → E) (Y : Γ → Submodule K E) (m : ℕ)
    (S : Finset (Submodule K E)) (w : Submodule K E → ℝ) (C : ℝ)
    (hw : ∀ V, 0 ≤ w V) (hc : 0 ≤ C)
    (hpos : ∀ V ∈ S, 0 < prob (Ready Y m V))
    (h : ∀ V ∈ S, w V * stepMass f V ^ (Fintype.card ι + m - finrank K V) ≤
       C * prob (Ready Y m V)) :
    ∑ V ∈ S, w V * atom (sampledSpan K f (ι := ι)) V ≤
      2^Fintype.card ι * C := by
  refine (sum_le_sum (s := S) (fun V hv =>
    span_transfer (ι := ι) f Y m V (w V) C (hw V) (hpos V hv) (h V hv))).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Finset ι, C := by
      apply sum_le_sum
      intro J _
      rw [← mul_sum]
      exact mul_le_of_le_one_right hc (atom_sum_le_one _ _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end Bernoulli
