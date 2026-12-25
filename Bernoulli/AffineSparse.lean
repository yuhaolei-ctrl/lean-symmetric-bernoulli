module

public import Bernoulli.AffineRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlling sparse solutions of shifted systems
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem block_off {S T : Finset ι} (A : Sample ι) (t : T → WordPair ι) {i j : ι}
    (hi : i ∉ T) (hj : j ∉ T) : flipBlock T S ∅ t A s(i,j) = A s(i,j) := by
  rw [flipBlock,mask_apply]
  simp [blockMask,hi,hj]

theorem reroll_support {S T : Finset ι} (hT : Disjoint T S) (v z : ι → K) (A : Sample ι)
    {b : ℝ} (h : ∀ t, atom (walk v S) t ≤ b) :
    prob (fun t => Equations v z (flipBlock T S ∅ t A)) ≤ b^#T := by
  let target := fun i : T => z i.val - walk v (univ \ S) (row i.val A)
  let P := fun (i : T) (p : WordPair ι) => walk v S p.1 = target i
  calc
    _ ≤ prob (fun t => ∀ i, P i (shiftRows T A t i)) := by
      apply prob_mono
      intro t ht i
      have he := ht i.val
      have hT' : Disjoint T (S ∪ ∅) := by simpa using hT
      rw [flipBlock_walk (disjoint_empty_right S) hT' v A t i,union_empty,
        show walk v ∅ (shiftRows T A t i).2 = 0 by simp [walk],add_zero] at he
      exact eq_sub_of_add_eq' he
    _ = prob (fun p : T → WordPair ι => ∀ i, P i (p i)) :=
      prob_equiv (shiftRows T A) (fun _ => Iff.rfl)
    _ ≤ _ := by
      rw [prob_pi P]
      have hp (i : T) : prob (P i) ≤ b :=
        (prob_fst (Ω' := ι → Bool) (fun x => walk v S x = target i)).le.trans (h _)
      simpa only [prod_const,card_univ,Fintype.card_coe] using
        prod_le_prod₀ (s := (univ : Finset T)) (fun i _ => prob_nonneg (P i))
          (fun i _ => hp i)

theorem affine_witness_bound (T : Matrix ι ι K) (z : ι → K) (s J : Finset ι)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ v : ι → K, active v = s → ∀ t, atom (walk v s) t ≤ b) :
    prob (AffineWitness s J T z) ≤ b^#((s ∪ J)ᶜ) := by
  let D := (s ∪ J)ᶜ
  have hd : Disjoint D s := disjoint_compl_left.mono_right subset_union_left
  apply prob_randomize_le _ (flipBlock D s ∅)
  intro A
  by_cases hw : ∃ t, AffineWitness s J T z (flipBlock D s ∅ t A)
  · obtain ⟨w,_,v,hv,he⟩ := hw
    refine le_trans ?_ (reroll_support hd v (z - T *ᵥ v) A (h v he))
    apply prob_mono
    intro t ht
    refine affine_iff.mp (affine_transfer ht.1 ?_ hv he)
    intro i hi j hj
    have hi' : i ∉ D := by simp [D,hi]
    have hj' : j ∉ D := by simp [D,hj]
    rw [block_off A t hi' hj',block_off A w hi' hj']
  · rw [prob_of_empty (not_exists.mp hw)]
    positivity

/-- Existence of a sparse solution with a specified lower support bound. -/
def SparseAffine (a m : ℕ) (T : Matrix ι ι K) (z : ι → K) (A : Sample ι) : Prop :=
  ∃ v : ι → K, (binary K A + T) *ᵥ v = z ∧ a < #(active v) ∧ #(active v) ≤ m

theorem affine_sparse_bound (a m : ℕ) (T : Matrix ι ι K) (z : ι → K)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : ∀ v : ι → K, a < #(active v) → ∀ t, atom (walk v (active v)) t ≤ b) :
    prob (SparseAffine a m T z) ≤
      ((16:ℝ)^m * (17/16:ℝ)^Fintype.card ι)^2 * b^(Fintype.card ι-2*m) := by
  let C := smallSets ι m
  let P (s J : Finset ι) (A : Sample ι) := a < #s ∧ AffineWitness s J T z A
  have he : prob (SparseAffine a m T z) ≤ prob (fun A => ∃ s ∈ C, ∃ J ∈ C, P s J A) := by
    apply prob_mono
    rintro A ⟨v,hv,ha,hs⟩
    obtain ⟨J,hJ,hd⟩ := determining_affine rfl hv
    exact ⟨active v,mem_smallSets.mpr hs,J,mem_smallSets.mpr (hJ.trans hs),
      ha,hd,v,hv,rfl⟩
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_smallSets _ (ι := ι)) 2) (by positivity)))
  rw [sq,mul_assoc]
  refine prob_union_le C (fun s A => ∃ J ∈ C, P s J A) _ ?_
  intro s hs
  refine prob_union_le C (P s) _ ?_
  intro J hJ
  by_cases ha : a < #s
  · have hcard : Fintype.card ι - 2*m ≤ #((s ∪ J)ᶜ) := by
      rw [card_compl]
      have h0 := card_union_le s J
      have h1 := mem_smallSets.mp hs
      have h2 := mem_smallSets.mp hJ
      omega
    refine (prob_mono fun _ h => h.2).trans ((affine_witness_bound T z s J hb ?_).trans
      (pow_le_pow_of_le_one hb hb' hcard))
    rintro v rfl
    exact h v ha
  · rw [prob_of_empty (P := P s J) (fun _ h => ha h.1)]
    positivity

theorem affine_sparse_three (h2 : (2:K) ≠ 0) (T : Matrix ι ι K) (z : ι → K) :
    prob (SparseAffine 2 (Fintype.card ι / 128) T z) ≤ (9/20:ℝ)^Fintype.card ι := by
  exact (affine_sparse_bound _ _ T z (b := 3/8) (by norm_num) (by norm_num)
    (fun v hv => walk_atom_three h2 hv (fun _ hi => mem_active.mp hi))).trans
      (sparse_arithmetic (by omega))

theorem affine_sparse_all (T : Matrix ι ι K) (z : ι → K) :
    prob (SparseAffine 0 (Fintype.card ι / 128) T z) ≤ (3/5:ℝ)^Fintype.card ι := by
  let n := Fintype.card ι
  let m := n/128
  have ha (v : ι → K) (hv : 0 < #(active v)) (t : K) :
      atom (walk v (active v)) t ≤ 1/2 := by
    obtain ⟨i,hi⟩ := card_pos.mp hv
    exact walk_atom_half hi (mem_active.mp hi) t
  refine (affine_sparse_bound 0 m T z (by norm_num) (by norm_num) ha).trans ?_
  have hl : (1/2:ℝ) = 3/8 * (4/3) := by norm_num
  rw [hl,mul_pow (3/8:ℝ),← mul_assoc]
  refine (mul_le_mul (sparse_arithmetic (by unfold m n; omega))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) (Nat.sub_le _ _))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

end Bernoulli
