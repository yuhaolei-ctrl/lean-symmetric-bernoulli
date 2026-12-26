module

public import Bernoulli.NormalizedNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Legitimate choices of the deleted coordinate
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

def Highest (u : Full n) (k : Pos n) := ∀ i, |u i| ≤ |u k|

theorem Data.highest (H : Data A u) : ∃ k, u k ≠ 0 ∧ Highest u k := by
  obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset (Pos n)) (fun i => |u i|) univ_nonempty
  have h : Highest u k := fun i => hk i (mem_univ _)
  refine ⟨k,?_,h⟩
  intro he
  apply H.ne
  ext i
  simpa [he] using h i

theorem Data.max_solution (H : Data A u) (hk : u k ≠ 0) (hm : Highest u k) :
    ∀ i, |solution A k i| ≤ 1 := by
  intro i
  have ha := hm (k.succAbove i)
  rw [H.position hk i,abs_mul,abs_neg] at ha
  exact le_of_mul_le_mul_left (ha.trans_eq (mul_one _).symm) (abs_pos.mpr hk)

theorem Data.light (H : Data A u) (hk : u k ≠ 0)
    (he : energy (solution A k) ≤ ((n:ℝ)+2)^2) :
    Transfer.Light (minor A k) (headRow (exposed A k)) := by
  refine ⟨H.fits hk,?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat]
  exact he

theorem Data.max_light (H : Data A u) (hk : u k ≠ 0) (hm : Highest u k) :
    Transfer.Light (minor A k) (headRow (exposed A k)) := by
  apply H.light hk
  have he (i : Fin (n+2)) (_ : i ∈ univ) : solution A k i ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (H.max_solution hk hm i)
  have h : energy (solution A k) ≤ (n:ℝ)+2 := by simpa [energy] using sum_le_sum he
  exact h.trans (le_self_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by decide))

theorem Data.normalized_tail (H : Data A u) (hk : u k ≠ 0) (i : Fin (n+2)) :
    sizeR n * ((shrink (solution A k) • solution A k) i)^2 = (u (k.succAbove i))^2 := by
  have he : 0 < 1+energy (solution A k) := by linarith only [energy_nonneg (solution A k)]
  rw [H.position hk,Pi.smul_apply,smul_eq_mul,mul_pow,shrink_sq,H.scale hk,mul_pow,neg_sq]
  field_simp

theorem safe_core {P : Sample (Fin (n+2)) → Prop} (h : ¬Spoiled (fun B => ¬P B) A)
    (hl : Transfer.Light (minor A k) (headRow (exposed A k))) : P (minor A k) :=
  Classical.byContradiction fun hp => h ⟨k,hp,hl⟩

end Bernoulli.Pole
