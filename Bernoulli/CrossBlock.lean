module

public import Bernoulli.Selection
import Mathlib.Tactic.Positivity

/-!
# An atom estimate using only independent cross-block entries

Condition on a pair of disjoint index sets. Each outside row has two free
sums, one on each set. The individual row cost is at most the larger of
the two collision probabilities. Symmetry only copies the reassigned bits
into rows that are not tested here.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- Equation with a prescribed right hand side over an additive group. -/
def Equations (v z : ι → G) (B : Sample ι) : Prop :=
  ∀ i, walk v univ (row i B) = z i

/-- Common upper bound for one row of a cross block. -/
noncomputable def rowBound (v : ι → G) (I J : Finset ι) : ℝ :=
  max (collision (walk v I)) (collision (walk v J))

theorem rowBound_nonneg (v : ι → G) (I J : Finset ι) : 0 ≤ rowBound v I J :=
  (collision_nonneg _).trans (le_max_left _ _)

theorem walk_sum_atom (v : ι → G) (I J : Finset ι) (t : G) :
    prob (fun p : (ι → Bool) × (ι → Bool) => walk v I p.1 + walk v J p.2 = t) ≤
      rowBound v I J := by
  let g := fun y => t - walk v J y
  have hg : collision g = collision (walk v J) := by
    apply prob_congr
    intro p
    simp [g]
  rw [rowBound,← hg]
  refine le_trans ?_ (agree_le (walk v I) g)
  apply le_of_eq
  apply prob_congr
  intro p
  exact eq_sub_iff_add_eq.symm

abbrev WordPair (ι : Type) := (ι → Bool) × (ι → Bool)

def xorWord (a : ι → Bool) : (ι → Bool) ≃ (ι → Bool) :=
  let f := fun x i => x i ^^ a i
  have h : Function.Involutive f := by
    intro x
    funext i
    simp [f]
  ⟨f,f,h,h⟩

/-- Read back the words after toggling the bits in each row. -/
def shiftRows (T : Finset ι) (A : Sample ι) : (T → WordPair ι) ≃ (T → WordPair ι) :=
  Equiv.piCongrRight fun i =>
    Equiv.prodCongr (xorWord (row i.val A)) (xorWord (row i.val A))

def blockMask (T I J : Finset ι) (t : T → WordPair ι) (i j : ι) : Bool :=
  if hi : i ∈ T then
    if j ∈ I then (t ⟨i,hi⟩).1 j else if j ∈ J then (t ⟨i,hi⟩).2 j else false
  else false

/-- Resample two disjoint cross blocks while respecting symmetry. -/
def flipBlock (T I J : Finset ι) (t : T → WordPair ι) : Sample ι ≃ Sample ι :=
  maskEquiv (blockMask T I J t)

variable {T I J : Finset ι}

omit [Fintype ι] in
theorem flipBlock_eq (hT : Disjoint T (I ∪ J))
    (A : Sample ι) (t : T → WordPair ι) (i : T) (j : ι) :
    flipBlock T I J t A s(i.val,j) =
      if j ∈ I then (shiftRows T A t i).1 j else
      if j ∈ J then (shiftRows T A t i).2 j else A s(i.val,j) := by
  have hx := disjoint_left.mp hT i.property
  simp only [mem_union,not_or] at hx
  rw [flipBlock,mask_apply]
  have he : blockMask T I J t j i.val = false := by
    by_cases hj : j ∈ T <;> simp [blockMask, hj,hx.1,hx.2]
  rw [he,Bool.xor_false,blockMask,dite_eq_left i.property]
  by_cases hj : j ∈ I
  · rw [ite_eq_left hj,ite_eq_left hj]
    rfl
  by_cases hk : j ∈ J
  · rw [ite_eq_right hj,ite_eq_left hk,ite_eq_right hj,ite_eq_left hk]
    rfl
  simp [hj,hk]

theorem flipBlock_walk (h : Disjoint I J) (hT : Disjoint T (I ∪ J))
    (v : ι → G) (A : Sample ι) (t : T → WordPair ι) (i : T) :
    walk v univ (row i.val (flipBlock T I J t A)) =
      walk v (univ \ (I ∪ J)) (row i.val A) +
        (walk v I (shiftRows T A t i).1 + walk v J (shiftRows T A t i).2) := by
  unfold walk
  rw [← sum_sdiff (subset_univ (I ∪ J)), sum_union h]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_))
  · intro j hj
    have hx := (mem_sdiff.mp hj).2
    simp only [mem_union,not_or] at hx
    simp only [row,flipBlock_eq hT,ite_eq_right hx.1,ite_eq_right hx.2]
  · intro j hj
    simp only [row,flipBlock_eq hT,ite_eq_left hj]
  · intro j hj
    simp only [row,flipBlock_eq hT,ite_eq_right (disjoint_right.mp h hj),ite_eq_left hj]

theorem prob_equations_rows (v z : ι → G) (h : Disjoint I J) (hT : Disjoint T (I ∪ J)) :
    prob (Equations v z) ≤ rowBound v I J ^ #T := by
  apply prob_randomize_le _ (flipBlock T I J)
  intro A
  let target := fun i : T => z i.val - walk v (univ \ (I ∪ J)) (row i.val A)
  let P := fun (i : T) (p : WordPair ι) => walk v I p.1 + walk v J p.2 = target i
  calc
    _ ≤ prob (fun t => ∀ i, P i (shiftRows T A t i)) := by
      apply prob_mono
      intro t ht i
      have he := ht i.val
      rw [flipBlock_walk h hT v A t i] at he
      exact eq_sub_of_add_eq' he
    _ = prob (fun p : T → WordPair ι => ∀ i, P i (p i)) :=
      prob_equiv (shiftRows T A) (fun _ => Iff.rfl)
    _ ≤ _ := by
      rw [prob_pi P]
      simpa only [prod_const,card_univ,Fintype.card_coe] using
        prod_le_prod₀ (s := (univ : Finset T)) (fun i _ => prob_nonneg (P i))
          (fun i _ => walk_sum_atom v I J (target i))

theorem prob_equations (v z : ι → G) (h : Disjoint I J) :
    prob (Equations v z) ≤ rowBound v I J ^ (#((I ∪ J)ᶜ)) :=
  prob_equations_rows v z h disjoint_compl_left

end Bernoulli
