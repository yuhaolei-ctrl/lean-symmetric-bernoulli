module

public import Bernoulli.PlaneRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Writing the residual pairing as a sum of two rank-one forms
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}
variable {Z W' : Vec n} {i' j' : Idx n}
variable {U V' : MapR n}

noncomputable def gap (X : Scene n) (E G P : Point n) :=
  Reverse.diff (retained X E) (note X E G) (record X E G P)

noncomputable def lastPivot (X : Scene n) (E G : Point n) :=
  pivot (retained X E) (note X E G) (pick 1 G.b)

structure Regular (X : Scene n) (E G : Point n) : Prop where
  sound : Sound X
  west : Valid X E
  east : Valid X G
  first : remnant X E E ≠ 0
  second : (table X E G).det ≠ 0

namespace Regular
variable (h : Regular X E G)
include h

theorem retained_inv : (retained X E).det ≠ 0 :=
  h.west.kept h.sound h.first

theorem pivot_inv : lastPivot X E G ≠ 0 :=
  pivot_ne h.retained_inv h.second

theorem split (hp : Valid X P) (hq : Valid X Q) :
    remnant X P Q = remnant X E P * remnant X E Q / remnant X E E +
      gap X E G P * gap X E G Q / lastPivot X E G := by
  have he := h.sound.pair_record h.west h.east hp hq h.second
  have hs : (retained X E)ᵀ = retained X E := aug_symm (intBits_symmetric _) _ _
  have ht := schur hs h.retained_inv (v := note X E G) (d := pick 1 G.b) h.second
    (record X E G P) (record X E G Q)
  change pair (table X E G) _ _ = pair (retained X E) (note X E P) (note X E Q) +
    gap X E G P * gap X E G Q / lastPivot X E G at ht
  rw [he,h.sound.first_pair h.west hp hq h.retained_inv] at ht
  rw [remnant,ht,add_assoc,add_sub_cancel_left]

end Regular

def Factor (X : Scene n) (a b : Point n → ℝ) (s t : ℝ) :=
  ∀ P Q : Point n, Valid X P → Valid X Q →
    remnant X P Q = s * (a P * a Q) + t * (b P * b Q)

theorem scalar_factor (x : ℝ) :
    ∃ s c : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ a b : ℝ, a*b/x = s * ((a*c) * (b*c)) := by
  refine ⟨if 0 ≤ x⁻¹ then 1 else -1,√|x⁻¹|,by split <;> simp,fun a b => ?_⟩
  rw [mul_mul_mul_comm,← sq (√_),sq_sqrt (abs_nonneg _),div_eq_mul_inv]
  split
  · next h => rw [abs_of_nonneg h,one_mul]
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem Regular.factor (h : Regular X E G) :
    ∃ (a b : Point n → ℝ) (s t : ℝ), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      Factor X a b s t := by
  obtain ⟨s,c,hs,hc⟩ := scalar_factor (remnant X E E)
  obtain ⟨t,d,ht,hd⟩ := scalar_factor (lastPivot X E G)
  refine ⟨fun P => remnant X E P * c,fun P => gap X E G P * d,s,t,hs,ht,?_⟩
  intro P Q hp hq
  rw [h.split hp hq,hc,hd]

end Bernoulli.Plane
