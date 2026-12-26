module

public import Bernoulli.MinorImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized inverse columns extended by zero at the deleted position
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}

def insertAt (k : Pos n) (x : Fin (n+2) → ℝ) : Full n :=
  pad x ∘ (moveFirst k).symm

theorem insert_zero (k : Pos n) (x : Fin (n+2) → ℝ) : insertAt k x k = 0 := by
  have he : (moveFirst k).symm k = inl () :=
    (moveFirst k).symm_apply_eq.mpr (moveFirst_inl _).symm
  rw [insertAt,Function.comp_apply,he,pad_head]

theorem omit_insert (k : Pos n) (x : Fin (n+2) → ℝ) : omitAt k (insertAt k x) = x := by
  rw [omitAt,insertAt,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,tail_pad]

noncomputable def spike (u : Full n) (i : Pos n) : Full n := Pi.single i (u i)⁻¹

noncomputable def col (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :=
  insertAt k ((bits (minor A k))⁻¹ *ᵥ omitAt k (spike u i - spike u k))

theorem col_zero (A : Sample (Pos n)) (u : Full n) (k i : Pos n) :
    col A u k i k = 0 := insert_zero _ _

theorem col_same (A : Sample (Pos n)) (u : Full n) (k : Pos n) :
    col A u k k = 0 := by
  rw [col,sub_self,show omitAt k 0 = 0 from rfl,mulVec_zero]
  ext i
  rw [insertAt,Function.comp_apply]
  rcases (moveFirst k).symm i with ⟨⟨⟩⟩|i <;> rfl

theorem dot_spike (u v : Full n) (i : Pos n) :
    v ⬝ᵥ spike u i = v i / u i := by
  rw [spike,dotProduct_single,div_eq_mul_inv]

theorem Data.image (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) :
    bits A *ᵥ col A u k i = spike u i - spike u k := by
  refine omit_inj hk (null_dot H.kernel _) ?_ ?_
  · rw [dotProduct_sub,dot_spike,dot_spike,div_self hi,div_self hk,sub_self]
  rw [omit_image _ (col_zero _ _ _ _),col,omit_insert,mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (H.invertible hk)),one_mulVec]

theorem Data.col_unique (H : Data A u) (hk : u k ≠ 0) (hv : v k = 0) (hw : w k = 0)
    (he : bits A *ᵥ v = bits A *ᵥ w) : v = w := by
  have hx : v-w ∈ nullSpace A := by rw [mem_nullSpace,mulVec_sub,he,sub_self]
  obtain ⟨a,ha⟩ := kernel_multiple H.one H.kernel H.ne hx
  have ht : a = 0 := by
    have h0 := congrFun ha k
    rw [Pi.sub_apply,hv,hw,sub_self,Pi.smul_apply,smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hk
  rw [ht,zero_smul] at ha
  exact sub_eq_zero.mp ha.symm

end Bernoulli.Pole
