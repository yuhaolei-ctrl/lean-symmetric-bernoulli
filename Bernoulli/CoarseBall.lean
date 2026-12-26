module

public import Bernoulli.SignTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small integer balls and coordinatewise rounding
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

open Matrix Real Bulk

variable {I : Type} [Fintype I] [DecidableEq I]

open Parity

variable {s : ℕ}

variable {D T : Type} [Fintype D] [Finite T]

theorem weight10  (v : T → D → ℤ) (hi : Function.Injective v)
    (hv : ∀ t, ∑ i, (v t i).natAbs ≤ 10*Fintype.card D) : Nat.card T ≤ 4096^Fintype.card D := by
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
  have hm (t : T) : (1/2:ℝ)^(10*Fintype.card D) ≤ F (v t) := by
    unfold F f
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hv t)
  have he : (∑ x ∈ W, F x) = (∑ z ∈ s, f z)^Fintype.card D := by
    have h := prod_univ_sum (fun _ : D => s) (fun _ => f)
    rw [prod_const,card_univ] at h
    exact h.symm
  have hb : (Nat.card T:ℝ) * (1/2:ℝ)^(10*Fintype.card D) ≤ 4^Fintype.card D := by
    calc
      _ = ∑ _t : T, (1/2:ℝ)^(10*Fintype.card D) := by
        rw [sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,card_univ]
      _ ≤ ∑ t, F (v t) := sum_le_sum fun t _ => hm t
      _ = ∑ x ∈ univ.image v, F x := (sum_image hi.injOn).symm
      _ ≤ ∑ x ∈ W, F x := sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => hf _
      _ ≤ _ := by
        rw [he]
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (abs_weights s) _
  have hu : (Nat.card T:ℝ) ≤ 4096^Fintype.card D := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (1/2:ℝ)^(10*Fintype.card D))
    rw [pow_mul,← mul_pow,show (4096:ℝ)*(1/2)^10 = 4 by norm_num]
    rwa [← pow_mul]
  exact_mod_cast hu


noncomputable def floorVec (v : I → ℝ) : I → ℤ := fun i => ⌊v i⌋

omit [DecidableEq I] in
theorem floor_error (v : I → ℝ) : energy (v - realVec (floorVec v)) ≤ Fintype.card I := by
  have ht (i : I) : ((v - realVec (floorVec v)) i)^2 ≤ 1 := by
    change (v i - (⌊v i⌋:ℝ))^2 ≤ 1
    nlinarith [Int.floor_le (v i), Int.lt_floor_add_one (v i)]
  simpa only [energy,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun i _ => ht i)

omit [DecidableEq I] in
theorem floor_bound (v : I → ℝ) :
    energy (realVec (floorVec v)) ≤ 2*energy v + 2*Fintype.card I := by
  have h := energy_sub_bound v (v - realVec (floorVec v))
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (floor_error _) (by norm_num)))

omit [DecidableEq I] in
theorem balls {v : T → I → ℤ} (hi : Function.Injective v)
    (hv : ∀ t, energy (realVec (v t)) ≤ 10*Fintype.card I) :
    Nat.card T ≤ 4096^Fintype.card I := by
  refine weight10 v hi ?_
  intro t
  have ht : lengthSq (v t) ≤ ((10*Fintype.card I:ℕ):ℝ) := by
    rw [lengthSq,dot_self,Nat.cast_mul,Nat.cast_ofNat]
    exact hv _
  exact projected_weight _ (Function.Embedding.refl I) ht

end Bernoulli.Arc
