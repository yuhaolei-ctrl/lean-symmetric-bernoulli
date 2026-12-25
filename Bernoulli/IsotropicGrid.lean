module

public import Bernoulli.GridRank
import Mathlib.Tactic.Ring

/-!
# From zero mixed differences to a totally isotropic lattice

The two variables of the pairing are kept separate. Symmetry and
nonsingularity of the form are not needed for this implication.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I J : Type} [Fintype I] {x : J → I → ℤ} {S : Set J}
  {Q : Matrix I I ℝ} {M : Matrix J J ℤ}

def Pairs (x : J → I → ℤ) (Q : Matrix I I ℝ) (M : Matrix J J ℤ) : Prop :=
  ∀ i j, (M i j:ℝ) = realVec (x i) ⬝ᵥ Q *ᵥ realVec (x j)

def Isotropic (Q : Matrix I I ℝ) (L : Grid I) : Prop :=
  ∀ v ∈ L, ∀ w ∈ L, realVec v ⬝ᵥ Q *ᵥ realVec w = 0

theorem Pairs.rank [Fintype J] (h : Pairs x Q M) :
    rankOverReal M ≤ Fintype.card I := by
  let X := Matrix.of (fun i => realVec (x i))
  have he : M.map (Int.castRingHom ℝ) = X * (Q * Xᵀ) := by
    ext i j
    exact h i j
  rw [rankOverReal,he]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem Pairs.vanish (h : Pairs x Q M) (hz : ZeroOn M S)
    {i j k l : J} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) :
    realVec (x i - x k) ⬝ᵥ Q *ᵥ realVec (x j - x l) = 0 := by
  have h0 := congrArg (fun t : ℤ => (t:ℝ)) (hz i hi j hj k hk l hl)
  unfold Pairs at h
  simp only [mixed,Int.cast_sub,Int.cast_zero,h] at h0
  rw [realVec_sub,realVec_sub,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  exact h0

omit [Fintype I] in
theorem realVec_zero : realVec (0 : I → ℤ) = 0 := by funext i; simp [realVec]

omit [Fintype I] in
theorem realVec_add (v w : I → ℤ) : realVec (v+w) = realVec v + realVec w := by
  funext i
  simp [realVec]

theorem Pairs.right_zero (h : Pairs x Q M) (hz : ZeroOn M S)
    {i k : J} (hi : i ∈ S) (hk : k ∈ S) {w : I → ℤ} (hw : w ∈ lattice x S) :
    realVec (x i - x k) ⬝ᵥ Q *ᵥ realVec w = 0 := by
  unfold lattice at hw
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,hj,l,hl,rfl⟩ := hv
    exact h.vanish hz hi hj hk hl
  | zero => rw [realVec_zero,mulVec_zero,dotProduct_zero]
  | add v w _ _ hv hw => rw [realVec_add,mulVec_add,dotProduct_add,hv,hw,add_zero]
  | smul a v _ hv => rw [realVec_smul,mulVec_smul,dotProduct_smul,hv,smul_zero]

theorem Pairs.isotropic (h : Pairs x Q M) (hz : ZeroOn M S) :
    Isotropic Q (lattice x S) := by
  intro v hv w hw
  unfold lattice at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,k,hk,rfl⟩ := hv
    exact h.right_zero hz hi hk hw
  | zero => rw [realVec_zero,zero_dotProduct]
  | add v w _ _ hv hw => rw [realVec_add,add_dotProduct,hv,hw,add_zero]
  | smul a v _ hv => rw [realVec_smul,smul_dotProduct,hv,smul_zero]

end Bernoulli.Parity
