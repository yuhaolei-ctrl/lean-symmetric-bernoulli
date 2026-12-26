module

public import Bernoulli.ModifiedCluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A packing bound for integral corrected pairings
-/

@[expose] public section

namespace Bernoulli.Reverse

open Finset

open Matrix Bernoulli.Frame Parity Real Sum

variable {I J K : Type} [Fintype I] [DecidableEq I]
variable {A : Mat I} {v : I → ℤ} {d : ℤ}
variable {X Y : Unit ⊕ I → ℤ} {z : Unit ⊕ I → ℝ}
variable {g n l u m : ℕ}

open Module Submodule
variable {P Q : Matrix I I ℝ} {L : Parity.Grid I} {B : Sample (Fin n)}

open Bulk
variable {x : J → Fin n → Bool} {r : ℕ} {T : ℝ}

variable {R : Matrix (Fin n) (Fin n) ℝ}

variable [Finite J] [Nonempty J]

theorem packing (w : Window n l u) (hB : Cloud u l B)
    (hr : Correction R (bits B)⁻¹) (hi : Function.Injective x)
    (hx : ∀ i, energy (solveCol B (x i)) ≤ (n:ℝ)^2)
    (hm : ∀ i j k, Whole (patch R (x i) (x j) (x k)))
    (hc : ∀ i j k, |patch R (x i) (x j) (x k) - patch (bits B)⁻¹ (x i) (x j) (x k)| ≤ 1) :
    totalLog J * 2^u < 2 * n := by
  classical
  by_contra! h
  have hn : 0 < n := (Nat.two_pow_pos _).trans_le w.large
  obtain ⟨S,hS,hl,he⟩ := large_cluster hn hB.1
    (show ¬ManySmall (Bulk.cutoff u) (21 * Bulk.width l u) B from hB.2.1) (cutoff_le w) hx
  let _ : Fintype S := Fintype.ofFinite S
  let a : S := hS.to_subtype.some
  let z := fun i : S => intCol (x i) - intCol (x a)
  choose M hM using fun i j : S => hm i j a
  have hs : (n:ℝ) ≤ totalLog S * 2^u := by
    change (n:ℝ) ≤ sizeLog S * 2^u
    linarith only [cluster_cost w,h,mul_le_mul_of_nonneg_right hl (show 0 ≤ (2:ℝ)^u by positivity)]
  apply hB.2.2
  refine ⟨hB.1,S,inferInstance,⟨a⟩,z,Matrix.of M,cap n u,R,hr,?_,?_,?_,?_,cap_le n u,hs⟩
  · intro i j
    unfold z
    rw [realVec_sub,realVec_sub,real_intCol,real_intCol,real_intCol]
    exact hM i j
  · intro i j he
    exact Subtype.ext (hi (intCol_inj (sub_left_inj.mp he)))
  · exact fun i t => intCol_sub (x i) (x a) t
  · intro i j
    have hh := hc i j a
    rw [← hM,patch_base] at hh
    exact mod_cap w hh (he j j.property a a.property)

theorem packing_cost {K : Type} [Fintype K] {e : J → K}
    (w : Window n l u) (hB : Cloud u l B) (hr : Correction R (bits B)⁻¹)
    (hi : Function.Injective x) (hx : ∀ i, energy (solveCol B (x i)) ≤ (n:ℝ)^2)
    (hm : ∀ i j k, e i = e j → e i = e k → Whole (patch R (x i) (x j) (x k)))
    (hc : ∀ i j k, e i = e j → e i = e k →
      |patch R (x i) (x j) (x k) - patch (bits B)⁻¹ (x i) (x j) (x k)| ≤ 1) :
    totalLog J ≤ 2 * band n u 1 + log (Fintype.card K) := by
  obtain ⟨S,hS,he,hl⟩ := log_fiber e
  have : Nonempty S := hS.to_subtype
  have ht := packing (x := fun i : S => x i) w hB hr (hi.comp Subtype.val_injective)
    (fun i => hx i) (fun i j k => hm i j k (he _ i.property _ j.property)
      (he _ i.property _ k.property)) (fun i j k => hc i j k
        (he _ i.property _ j.property) (he _ i.property _ k.property))
  refine hl.trans (add_le_add ?_ ?_)
  · rw [band,one_mul,Profile.floorCost,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact ht.le
  · have hh := sizeLog_mono (Set.range_nonempty e) (Set.subset_univ _)
    rwa [sizeLog, sizeLog,Set.ncard_univ,Nat.card_eq_fintype_card] at hh

end Bernoulli.Reverse
