module

public import Bernoulli.LargestPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive density of kernel coordinates bounded below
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

def Enough (K : ℝ) (u : Full n) (i : Pos n) := 1/K ≤ |u i|

def Regular (K : ℝ) (u : Full n) (i : Pos n) := Enough K u i ∧ |u i| ≤ K

noncomputable def pool (K : ℝ) (u : Full n) := univ.filter (Regular K u)
noncomputable def available (K : ℝ) (u : Full n) := univ.filter (Enough K u)

theorem in_pool : i ∈ pool K u ↔ Regular K u i := by simp [pool]

theorem Regular.ne (hi : Regular K u i) (hk : 0 < K) : u i ≠ 0 :=
  abs_pos.mp ((one_div_pos.mpr hk).trans_le hi.1)

theorem Data.enough_many (H : Data A u) (hk : u k ≠ 0)
    (hf : Diffuse ρ ε (shrink (solution A k) • solution A k))
    (he : 0 < ε) (hε : (1/K)^2 ≤ ε/2) :
    ρ*((n:ℝ)+2) < (#(available K u):ℝ) := by
  let T := univ.filter fun i : Fin (n+2) => Enough K u (k.succAbove i)
  have ht : #T ≤ #(available K u) := by
    refine card_le_card_of_injOn k.succAbove ?_ (fun _ _ _ _ h => Fin.succAbove_right_injective h)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr ht)
  by_contra! h
  have hT : T ∈ thin (Fin (n+2)) ρ := by simpa [thin_mem] using h
  let x := shrink (solution A k) • solution A k
  have hx (i : Fin (n+2)) (hi : i ∈ Tᶜ) : sizeR n * (x i)^2 ≤ ε/2 := by
    have hi' : |u (k.succAbove i)| < 1/K :=
      not_le.mp fun he' => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,he'⟩)
    rw [show sizeR n * (x i)^2 = _ from H.normalized_tail hk i,← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hi'.le 2).trans hε
  have hb := sum_le_sum hx
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hb
  have hl : (#Tᶜ:ℝ) ≤ sizeR n := by
    have ha : (#Tᶜ:ℝ) ≤ ((n+2:ℕ):ℝ) := by
      exact_mod_cast (card_le_univ Tᶜ).trans_eq (Fintype.card_fin _)
    rw [sizeR]; push_cast at ha; linarith only [ha]
  have hg := mul_le_mul_of_nonneg_left (hf T hT) (size_pos n).le
  change sizeR n * ε ≤ sizeR n * ∑ i ∈ Tᶜ, (x i)^2 at hg
  linarith only [hg,hb,mul_le_mul_of_nonneg_right hl (half_pos he).le,mul_pos (size_pos n) he]

end Bernoulli.Pole
