module

public import Bernoulli.IsotropicGrid
import Mathlib.Tactic.Linarith

/-!
# Many bounded integral pairings force a low-height isotropic lattice

All parameters are explicit. The first selection makes the differences
mutually orthogonal for Q. The next selects a lattice with controlled
squared covolume without destroying the orthogonality.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
  {x : J → I → ℤ} {Q : Matrix I I ℝ} {M : Matrix J J ℤ} {K H m : ℕ}

def Generated (L : Grid I) (K : ℕ) : Prop :=
  L ≤ span ℤ {v | v ∈ L ∧ ∀ i, |v i| ≤ (K:ℤ)}

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem lattice_generated (hx : ∀ j i, |x j i| ≤ (K:ℤ)) (S : Set J) :
    Generated (lattice x S) (2*K) := by
  apply span_le.mpr
  intro v hv
  refine subset_span ⟨subset_span hv,?_⟩
  obtain ⟨j,hj,k,hk,rfl⟩ := hv
  intro i
  rw [Pi.sub_apply,abs_le]
  have := abs_le.mp (hx j i)
  have := abs_le.mp (hx k i)
  omega

noncomputable def selectionLoss (n K H a b : ℕ) : ℝ :=
  ((Nat.log 2 (4*H) + 1 : ℕ) : ℝ) * stepCost n (4*H) a +
    (1/2:ℝ)^b * budget n (n*(2*K))

theorem many_pairings (a b : ℕ) (h : Pairs x Q M) (hi : Function.Injective x)
    (hx : ∀ j i, |x j i| ≤ (K:ℤ)) (hp : ∀ i j, |M i j| ≤ (H:ℤ))
    (hm : Fintype.card I ≤ 2^m)
    (hl : selectionLoss (Fintype.card I) K H a b < totalLog J) :
    ∃ L : Grid I, Isotropic Q L ∧ Generated L (2*K) ∧ 0 < finrank ℤ L ∧
      totalLog J ≤ finrank ℤ L * Real.log (2*(K:ℝ)+1) + selectionLoss (Fintype.card I) K H a b ∧
      logSq L ≤ heightCost (Fintype.card I) (finrank ℤ L) K b m := by
  classical
  obtain ⟨T,ht,he,hz⟩ := zero_block a M hp h.rank
  have : Nonempty T := ht.to_subtype
  let y := x ∘ (Subtype.val : T → J)
  have hy : ∀ j i, |y j i| ≤ (K:ℤ) := fun j i => hx j i
  obtain ⟨S,⟨j,hj⟩,hd,hs⟩ := packed_slice y hy b
  let L := lattice y S
  have h1 : Pairs y Q (M.submatrix Subtype.val Subtype.val) := fun u v => h u v
  have h2 : ZeroOn (M.submatrix (Subtype.val : T → J) Subtype.val) S := by
    intro i _ j _ k _ l _
    exact hz _ i.property _ j.property _ k.property _ l.property
  have h3 := box_log_rank hy (hi.comp Subtype.val_injective) (a := (⟨j,hj⟩ : S))
  have h4 : totalLog J ≤ finrank ℤ L * Real.log (2*(K:ℝ)+1) +
      selectionLoss (Fintype.card I) K H a b := by
    change sizeLog T ≤ _ at hd
    unfold stride at hd
    unfold L selectionLoss
    linarith only [he,hd,h3]
  have hr : 0 < finrank ℤ L := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,Nat.cast_zero,zero_mul,zero_add] at h4
    exact hl.not_ge h4
  exact ⟨L,h1.isotropic h2,lattice_generated hy S,hr,h4,packed_height hy hs hr hm⟩

end Bernoulli.Parity
