module

public import Bernoulli.GramCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An elementary count in the small Euclidean ball

Weight each integer coordinate z by 2^(-|z|). The integer points of
squared length at most d in dimension d have weight at least 2^(-d).
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Finset

theorem abs_weights (s : Finset ℤ) : ∑ z ∈ s, (1/2:ℝ)^z.natAbs ≤ 4 := by
  have ht (t : Finset ℤ) (hi : Set.InjOn Int.natAbs t) :
      ∑ z ∈ t, (1/2:ℝ)^z.natAbs ≤ 2 := by
    rw [← Finset.sum_image (f := fun k => (1/2:ℝ)^k) hi]
    exact (summable_geometric_two.sum_le_tsum _ (fun i _ => pow_nonneg (by norm_num) i)).trans_eq
      tsum_geometric_two
  have hp := ht (s.filter (fun z => 0 ≤ z)) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega)
  have hn := ht (s.filter (fun z => ¬ 0 ≤ z)) (by
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega)
  rw [← sum_filter_add_sum_filter_not s (fun z => 0 ≤ z)]
  linarith only [hp,hn]

variable {I D T : Type} [Fintype D] [Finite T]

theorem weighted_count (v : T → D → ℤ) (hi : Function.Injective v)
    (hv : ∀ t, ∑ i, (v t i).natAbs ≤ Fintype.card D) : Nat.card T ≤ 8^Fintype.card D := by
  classical
  let := Fintype.ofFinite T
  let s := (Set.finite_range (fun x : T × D => v x.1 x.2)).toFinset
  let f := fun z : ℤ => (1/2:ℝ)^z.natAbs
  let F := fun y : D → ℤ => ∏ j, f (y j)
  let W := Fintype.piFinset (fun _ : D => s)
  have hf (y : D → ℤ) : 0 ≤ F y := prod_nonneg (fun _ _ => by unfold f; positivity)
  have hh : univ.image v ⊆ W := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    apply Fintype.mem_piFinset.mpr
    intro i
    unfold s
    rw [Set.Finite.mem_toFinset]
    exact ⟨(t,i),rfl⟩
  have hm (t : T) : (1/2:ℝ)^Fintype.card D ≤ F (v t) := by
    unfold F f
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hv t)
  have he : (∑ x ∈ W, F x) = (∑ z ∈ s, f z)^Fintype.card D := by
    have h := prod_univ_sum (fun _ : D => s) (fun _ => f)
    rw [prod_const,card_univ] at h
    exact h.symm
  have hb : (Nat.card T:ℝ) * (1/2:ℝ)^Fintype.card D ≤ 4^Fintype.card D := by
    calc
      _ = ∑ _t : T, (1/2:ℝ)^Fintype.card D := by
        rw [sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,card_univ]
      _ ≤ ∑ t, F (v t) := sum_le_sum fun t _ => hm t
      _ = ∑ x ∈ univ.image v, F x := (sum_image hi.injOn).symm
      _ ≤ ∑ x ∈ W, F x := sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => hf _
      _ ≤ _ := by
        rw [he]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (abs_weights s) _
  have hu : (Nat.card T:ℝ) ≤ 8^Fintype.card D := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (1/2:ℝ)^Fintype.card D)
    rw [← mul_pow,show (8:ℝ)*(1/2) = 4 by norm_num]
    exact hb
  exact_mod_cast hu

end Bernoulli.Parity
