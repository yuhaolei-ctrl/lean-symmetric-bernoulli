module

public import Bernoulli.ParityChoose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A large principal block with even mixed differences

The matrix may be nonsymmetric. Use one spread slice of its columns
modulo two, then keep indices with identical coordinate functions on
the direction space of this slice. The row and column indices are
restricted to the same subset throughout.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Matrix Submodule

variable {I : Type} [Fintype I] {n K : ℕ}

def mixed {R : Type} [AddCommGroup R] (M : Matrix I I R) (i j k l : I) : R :=
  M i j - M i l - (M k j - M k l)

noncomputable def rankOverReal (M : Matrix I I ℤ) :=
  (M.map (Int.castRingHom ℝ)).rank

noncomputable def stepCost (n K b : ℕ) : ℝ :=
  2 * ((1/2:ℝ)^b * n) + liftCost n (2*K) b

def parCol (M : Matrix I I ℤ) (j : I) : I → F := fun i => (M i j : F)

theorem parCol_rank (M : Matrix I I ℤ) (h : rankOverReal M ≤ n) :
    finrank F (span F (Set.range (parCol M))) ≤ n := by
  classical
  have hh := (rank_mod_le 2 M).trans h
  rw [rank_eq_finrank_span_cols] at hh
  exact hh

omit [Fintype I] in
theorem slice_lifts (M : Matrix I I ℤ) (hm : ∀ i j, |M i j| ≤ (K:ℤ))
    {S : Set I} (a : S) :
    Lifts (directions (parCol M) S).subtype (Set.range (shift (parCol M) a))
      (span ℝ (Set.range (M.map (Int.castRingHom ℝ)).col)) (2*K) := by
  rintro _ ⟨i,rfl⟩
  refine ⟨M.col i - M.col a,?_,?_,?_⟩
  · intro j
    change (M j i:F) - (M j a:F) = ((M j i - M j a:ℤ):F)
    rw [Int.cast_sub]
  · intro j
    refine (abs_sub _ _).trans ((add_le_add (hm j i) (hm j a)).trans_eq ?_)
    rw [Int.natCast_mul 2,show ((2:ℕ):ℤ) = 2 from rfl,two_mul]
  · let L := M.map (Int.castRingHom ℝ)
    have he : realVec (M.col i - M.col a) = L.col i - L.col a := by
      ext j
      exact Int.cast_sub _ _
    rw [he]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.val,rfl⟩)
      (Submodule.subset_span ⟨a.val,rfl⟩)

omit [Fintype I] in
theorem mixed_even (M : Matrix I I ℤ) {S : Set I} {i k j l : I}
    (hj : j ∈ S) (hl : l ∈ S)
    (he : coordinate (directions (parCol M) S).subtype i =
      coordinate (directions (parCol M) S).subtype k) : (2:ℤ) ∣ mixed M i j k l := by
  have hh := congrFun he (shift (parCol M) ⟨l,hl⟩ ⟨j,hj⟩)
  change (M i j:F) - (M i l:F) = (M k j:F) - (M k l:F) at hh
  have hz : ((mixed M i j k l:ℤ) : ZMod 2) = 0 := by
    simp only [mixed,Int.cast_sub,sub_eq_zero]
    exact hh
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

theorem even_block [Nonempty I] (M : Matrix I I ℤ) (hm : ∀ i j, |M i j| ≤ (K:ℤ))
    (hr : rankOverReal M ≤ n) (b : ℕ) :
    ∃ T : Set I, T.Nonempty ∧ totalLog I ≤ sizeLog T + stepCost n K b ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, (2:ℤ) ∣ mixed M i j k l := by
  classical
  have hp : 0 ≤ (1/2:ℝ)^b := by positivity
  obtain ⟨S,a,hs,hs'⟩ := spread_slice (parCol M) hp
  have : Nonempty S := ⟨a⟩
  let W := directions (parCol M) S
  have he := parCol_rank M hr
  have h1 := mul_le_mul_of_nonneg_left (directions_log (parCol M) Set.univ he) hp
  have h2 := mul_le_mul_of_nonneg_left (directions_log (parCol M) S he) hp
  have hd : finrank ℝ (span ℝ (Set.range (M.map (Int.castRingHom ℝ)).col)) ≤ n := by
    rw [← rank_eq_finrank_span_cols]
    exact hr
  have h3 := lift_count (slice_lifts M hm a) hd (Set.range_nonempty _) b hs'
  let f : S → W → F := fun i => coordinate W.subtype i.val
  obtain ⟨U,hu,hh,h4⟩ := log_fiber f
  have h5 : sizeLog (Set.range f) ≤ sizeLog (Set.range (coordinate W.subtype)) :=
    sizeLog_mono (Set.range_nonempty _) (Set.range_comp_subset_range Subtype.val (coordinate W.subtype))
  refine ⟨Subtype.val '' U,hu.image _,?_,?_⟩
  · have hi : sizeLog (Subtype.val '' U : Set I) = sizeLog U := by
      rw [sizeLog,Set.ncard_image_of_injective U Subtype.val_injective,sizeLog]
    rw [hi,stepCost]
    change sizeLog S ≤ _ at h4
    unfold W at h5
    linarith only [hs,h1,h2,h3,h4,h5]
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,_,rfl⟩ _ ⟨k,hk,rfl⟩ _ ⟨l,_,rfl⟩
  exact mixed_even M j.property l.property (hh i hi k hk)

end Bernoulli.Parity
