module

public import Bernoulli.CornerCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common admissible event for all replacement targets
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open ZoneBounds
variable {i j : ℕ}
set_option exponentiation.threshold 3000
variable [Fintype J] [DecidableEq J] {L : Set (I → ℝ)} {C : Mat I} {p P M : ℕ}
variable {Λ : Type} [Fintype Λ] {X : Ω → Mat I} {Y : Λ → Mat J}
variable {F G : ℝ} {R : Ω → Prop}
variable {v' l' t' u' : ℕ}

def Outside (H : Columns n) (w : Base (Fin n)) := ¬H w.1 w.2.1 w.2.2

def Terminal (u : ℕ) (H : Columns n) :=
  ∀ f g : Bool, ∀ a : ℤ, |a| ≤ (Reverse.radius n:ℤ) →
    Cap (limit (n+1) u) (exp (-band (n+1) u 36)) (8*(144*exp 17)) (corner f a g) (Outside H)

omit [DecidableEq I] in
theorem cap_shrink {Q : Ω → Prop} {γ : ℝ}
    (h : Cap P δ F X R) (hq : ∀ ω, Q ω → R ω) (hr : prob (fun ω => ¬Q ω) ≤ γ) :
    Cap P γ F X Q := by
  refine ⟨fun ω h' => h.finite _ (hq ω h'),?_,hr⟩
  intro p hp hle
  refine le_trans (mean_mono ?_) (h.weight p hp hle)
  intro ω
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg p _)
  by_cases h : Q ω
  · rw [ind_of_true h,ind_of_true (hq ω h)]
  rw [ind_of_false h]
  exact ind_nonneg _

theorem terminal_exists (hz : Zone (n+1) l u) :
    ∃ H : Columns n, Terminal u H ∧ cost H ≤ exp (-band (n+1) u 36) := by
  choose R hR using fun f g a => corner_cap hz f a g
  let J (x : Stuff (n+1)) (w : Base (Fin n)) := R x.1 x.2.1 x.2.2.1.val w
  let H : Columns n := fun D r s => ∃ x, ¬J x (D,r,s)
  have hh : cost H ≤ exp (-band (n+1) u 36) := by
    refine (cost_exists (fun x D r s => ¬ J x (D,r,s)) (δ := 8 * exp (-band (n+1) u 34))
      (fun x => by rw [cost_base]; exact (hR _ _ _).rare)).trans ?_
    have he : 8 * exp (-band (n+1) u 34) ≤ exp (-band (n+1) u 35) := by
      linarith only [hz.absorb_const (i := 34) (by decide),exp_pos (-band (n+1) u 34)]
    refine (mul_le_mul (stuff_card hz) he (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hz.band_step 35,band_pos (n+1) u 36]
  refine ⟨H,?_,hh⟩
  intro f g a ha
  refine cap_shrink (hR f g a) ?_ ?_
  · have hle : Reverse.radius n ≤ Reverse.radius (n+1) := Nat.pow_le_pow_left (by omega) _
    have hmem := within_bins (ha.trans (Int.ofNat_le.mpr hle))
    let b : bins (Reverse.radius (n+1)) := ⟨a,hmem⟩
    exact fun w hw => not_not.mp (fun h => hw ⟨(f,g,b,b,b),h⟩)
  rw [cost_base] at hh
  simpa only [Outside,not_not] using hh

end Bernoulli.Exchange
