module

public import Bernoulli.CoordinateSigns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate patterns of sets with short integral lifts
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule
open scoped Pointwise

variable {I V : Type} [AddCommGroup V] [Module F V] {K n : ℕ} {A : Set V}
  {f : V →ₗ[F] (I → F)} {U : Submodule ℝ (I → ℝ)}

/-- The points have integral representatives in a real subspace. -/
def Lifts (f : V →ₗ[F] (I → F)) (A : Set V) (U : Submodule ℝ (I → ℝ)) (K : ℕ) : Prop :=
  ∀ v ∈ A, ∃ x : I → ℤ, (∀ i, f v i = (x i:F)) ∧ (∀ i, |x i| ≤ (K:ℤ)) ∧ realVec x ∈ U

theorem Lifts.sums (h : Lifts f A U K) (m : ℕ) :
    Lifts f (Parity.sums A m) U (2^m*K) := by
  induction m with
  | zero => rw [pow_zero,one_mul]; exact h
  | succ m ih =>
    rintro _ ⟨v,hv,w,hw,rfl⟩
    obtain ⟨x,hx,h1,hu⟩ := ih v hv
    obtain ⟨y,hy,h2,hs⟩ := ih w hw
    refine ⟨x+y,?_,?_,?_⟩
    · intro i
      rw [map_add,Pi.add_apply,hx,hy,Pi.add_apply,Int.cast_add]
    · intro i
      rw [pow_succ',mul_assoc,Pi.add_apply]
      refine (abs_add_le _ _).trans ((add_le_add (h1 i) (h2 i)).trans_eq ?_)
      rw [Int.natCast_mul 2,show ((2:ℕ):ℤ) = 2 from rfl,two_mul]
    · have he : realVec (x+y) = realVec x + realVec y := by ext; simp [realVec]
      rw [he]
      exact U.add_mem hu hs

variable [Finite V] [Fintype I]

theorem lift_rank (h : Lifts f A U K) (hd : finrank ℝ U ≤ n) (m : ℕ) :
    (Set.range (coordinate f)).ncard * (sums A m).ncard ≤
      Nat.card V * (n+1)^(2*(2^m*K)) := by
  let T := (U ⊔ 1)^(2*(2^m*K))
  have ht : ∀ v ∈ sums A m, signs f v ∈ T := by
    intro v hv
    obtain ⟨x,hx,h1,h2⟩ := h.sums m _ hv
    exact parity_interpolate hx h1 h2
  refine (coordinate_bound f ht).trans (Nat.mul_le_mul_left _ ?_)
  exact (space_pow_dim _ _).trans
    (Nat.pow_le_pow_left ((space_sup_one_dim _).trans (Nat.add_le_add_right hd 1)) _)

noncomputable def liftCost (n K b : ℕ) : ℝ :=
  2^(20*b) + ((2*(2^(20*b)*K):ℕ):ℝ) * Real.log ((n:ℝ)+1)

theorem lift_count [Nonempty I] (h : Lifts f A U K) (hd : finrank ℝ U ≤ n)
    (ha : A.Nonempty) (b : ℕ) (hs : Spread A ((1/2:ℝ)^b) 1) :
    sizeLog (Set.range (coordinate f)) ≤ (1/2:ℝ)^b * totalLog V + liftCost n K b := by
  have hm := lift_rank h hd (20*b)
  let S := Set.range (coordinate f)
  let B := sums A (20*b)
  let d := 2*(2^(20*b)*K)
  have hx : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
  have hy : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).mpr (sums_nonempty ha _)
  have hv : 0 < Nat.card V := Nat.card_pos
  have he : (S.ncard:ℝ)*B.ncard ≤ (Nat.card V:ℝ)*((n:ℝ)+1)^d := by exact_mod_cast hm
  have hz := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hz
  have hh := fill ha b hs
  change (1-(1/2:ℝ)^b) * totalLog V - 2^(20*b) ≤ sizeLog B at hh
  change sizeLog S + sizeLog B ≤ totalLog V + (d:ℝ) * Real.log ((n:ℝ)+1) at hz
  change sizeLog S ≤ (1/2:ℝ)^b * totalLog V + (2^(20*b)+(d:ℝ)*Real.log ((n:ℝ)+1))
  linarith only [hz,hh]

end Bernoulli.Parity
