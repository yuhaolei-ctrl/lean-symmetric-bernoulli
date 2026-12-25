module

public import Bernoulli.Rectangle

/-!
# Independent tests outside and inside a pair of selected sets

We use two separate randomizations of the same symmetric sample.
The second changes only the entries indexed by one point from each
selected set, preserving all the outside equations.
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {ι : Type} [DecidableEq ι] {I J : Finset ι}

/-- Directed mask on the chosen square cross block. -/
def insideMask (e : I ≃ J) (t : I × I → Bool) (a b : ι) : Bool :=
  if ha : a ∈ I then
    if hb : b ∈ J then t (⟨a,ha⟩,e.symm ⟨b,hb⟩) else false
  else false

def insideFlip (e : I ≃ J) (t : I × I → Bool) : Sample ι ≃ Sample ι :=
  maskEquiv (insideMask e t)

def insideRead (e : I ≃ J) (A : Sample ι) : (I × I → Bool) ≃ (I × I → Bool) :=
  xorWord fun p => A s(p.1.val,(e p.2).val)

theorem inside_flip_apply (e : I ≃ J) (hd : Disjoint I J) (A : Sample ι) (t : I × I → Bool)
    (i j : I) :
    insideFlip e t A s(i.val,(e j).val) = insideRead e A t (i,j) := by
  have hn := disjoint_right.mp hd (e j).property
  simp only [insideFlip,mask_apply,insideMask,dite_eq_left i.property,
    dite_eq_left (e j).property,dite_eq_right hn,Subtype.coe_eta,Equiv.symm_apply_apply,
    Bool.xor_false]
  rfl

theorem inside_flip_fixed (e : I ≃ J) (A : Sample ι) (t : I × I → Bool) {i j : ι}
    (h : i ∉ I ∨ j ∉ J) (h' : j ∉ I ∨ i ∉ J) :
    insideFlip e t A s(i,j) = A s(i,j) := by
  rw [insideFlip,mask_apply]
  have hmask (a b : ι) (ha : a ∉ I ∨ b ∉ J) : insideMask e t a b = false := by
    rcases ha with ha|ha
    · simp [insideMask,ha]
    · simp [insideMask,ha]
  rw [hmask _ _ h,hmask _ _ h']
  simp

variable [Fintype ι] {G : Type} [AddCommGroup G] {T : Finset ι}

/-- Equations in just the indicated rows. -/
def RowsAt (T : Finset ι) (v z : ι → G) (A : Sample ι) : Prop :=
  ∀ i ∈ T, walk v univ (row i A) = z i

theorem prob_rows_at (v z : ι → G) (h : Disjoint I J) (hT : Disjoint T (I ∪ J)) :
    prob (RowsAt T v z) ≤ rowBound v I J ^ #T := by
  apply prob_randomize_le _ (flipBlock T I J)
  intro A
  let target := fun i : T => z i.val - walk v (univ \ (I ∪ J)) (row i.val A)
  let P := fun (i : T) (p : WordPair ι) => walk v I p.1 + walk v J p.2 = target i
  calc
    _ ≤ prob (fun t => ∀ i, P i (shiftRows T A t i)) := by
      apply prob_mono
      intro t ht i
      have he := ht i.val i.property
      rw [flipBlock_walk h hT v A t i] at he
      exact eq_sub_of_add_eq' he
    _ = prob (fun p : T → WordPair ι => ∀ i, P i (p i)) :=
      prob_equiv (shiftRows T A) (fun _ => Iff.rfl)
    _ ≤ _ := by
      rw [prob_pi P]
      simpa only [prod_const,card_univ,Fintype.card_coe] using
        prod_le_prod₀ (s := (univ : Finset T)) (fun i _ => prob_nonneg (P i))
          (fun i _ => walk_sum_atom v I J (target i))

theorem outside_rows (e : I ≃ J) (v z : ι → G) (A : Sample ι) (t : I × I → Bool)
    (h : Equations v z (insideFlip e t A)) : RowsAt (I ∪ J)ᶜ v z A := by
  intro i hi
  simp only [mem_compl,mem_union,not_or] at hi
  have he : row i (insideFlip e t A) = row i A := by
    funext j
    exact inside_flip_fixed e A t (Or.inl hi.1) (Or.inr hi.2)
  exact he ▸ h i

/-- Recover the contribution from a subset of the row when all other
bits are kept fixed. -/
theorem walk_residual (v : ι → G) (x y : ι → Bool) (S : Finset ι)
    (hy : ∀ i ∉ S, y i = x i) {z : G} (hz : walk v univ y = z) :
    ∑ i : S, pick (v i.val) (y i.val) = z - walk v (univ \ S) x := by
  have he : walk v (univ \ S) y = walk v (univ \ S) x := by
    apply sum_congr rfl
    intro i hi
    rw [hy i (mem_sdiff.mp hi).2]
  rw [← hz,← sum_subtype S (fun _ => Iff.rfl) (fun i => pick (v i) (y i))]
  rw [← he,walk,walk,← sum_sdiff (subset_univ S),add_sub_cancel_left]

theorem inside_equations (e : I ≃ J) (hd : Disjoint I J) (v z : ι → ℤ) (A : Sample ι)
    (t : I × I → Bool) (h : Equations v z (insideFlip e t A)) :
    (∀ i : I, ∑ j : I, pick (v (e j).val) (insideRead e A t (i,j)) =
        z i.val - walk v (univ \ J) (row i.val A)) ∧
    (∀ j : I, ∑ i : I, pick (v i.val) (insideRead e A t (i,j)) =
        z (e j).val - walk v (univ \ I) (row (e j).val A)) := by
  constructor
  · intro i
    have hn := disjoint_left.mp hd i.property
    refine Eq.trans ?_ (walk_residual v (row i.val A) _ J (fun j hj =>
      inside_flip_fixed e A t (Or.inr hj) (Or.inr hn)) (h i.val))
    apply Fintype.sum_equiv e
    intro j
    exact congrArg (pick _) (inside_flip_apply e hd A t i j).symm
  · intro j
    have hn := disjoint_right.mp hd (e j).property
    refine Eq.trans ?_ (walk_residual v (row (e j).val A) _ I (fun i hi =>
      inside_flip_fixed e A t (Or.inl hn) (Or.inl hi)) (h (e j).val))
    apply sum_congr rfl
    intro i _
    exact congrArg (pick _) ((inside_flip_apply e hd A t i j).symm.trans
      (congrArg (insideFlip e t A) Sym2.eq_swap))

end Bernoulli
