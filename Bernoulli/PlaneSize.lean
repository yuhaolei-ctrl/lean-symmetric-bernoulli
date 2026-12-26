module

public import Bernoulli.FrameExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform size bound on all families at the original units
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

def Narrow (A : Sample (Idx n)) (r : Col n) :=
  ∃ a b : ℤ, a ∈ bins (Reverse.radius n) ∧ b ∈ bins (Reverse.radius n) ∧
    SecondChoice (baseData A).1 (lowerBlock (baseData A).1 (baseData A).2.1 (pick 1 (selfL A)))
      (intBits A) a b r

theorem narrow_prob (ha : Pass H l u v A) (hz : Zone n l u) :
    prob (Narrow A) ≤ Fintype.card (Stuff n) * (expense n u / 2^n) := by
  let G := fun w : Stuff n =>
    SecondChoice (baseData A).1 (lowerBlock (baseData A).1 (baseData A).2.1 (pick 1 (selfL A)))
      (intBits A) w.2.2.1.val w.2.2.2.1.val
  refine union_total _ G ?_ ?_
  · rintro r ⟨a,b,ha,hb,hr⟩
    exact ⟨(false,false,⟨a,ha⟩,⟨b,hb⟩,⟨a,ha⟩),hr⟩
  intro w
  have hh := ha.prepare (selfL A)
  exact second_price hz hh.1 rfl hh.2 (base_corner A) (int_det_ne ha.inv) _ _

theorem narrow_count (ha : Pass H l u v A) (hz : Zone n l u) :
    (Nat.card {r // Narrow A r}:ℝ) ≤ exp (4*band n u 1) := by
  have he := narrow_prob ha hz
  rw [prob,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc] at he
  refine ((div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^n)).mp he).trans ?_
  refine (mul_le_mul_of_nonneg_right (stuff_card hz) (show 0 ≤ expense n u from
    (exp_pos _).le)).trans ?_
  rw [expense,← exp_add,exp_le_exp]
  linarith only [band_anti (n := n) (u := u) (by decide : 2 ≤ 36),hz.band_step 1,
    band_pos n u 2]

namespace Start
variable (h : Start A L K S F)
include h

theorem narrow (hp : P ∈ F) : Narrow A P.x := by
  have hi : (table (original A L) (first A) (lastPoint A)).det ≠ 0 := by
    rw [unchanged]
    exact h.sound.inv
  have hh := h.full_choice h.sound h.budget h.first h.second hp hi
  rw [unchanged] at hh
  exact ⟨_,_,within_bins (h.label_bound h.sound h.budget h.first hp),
    within_bins (h.label_bound h.sound h.budget h.second hp),hh⟩

theorem size (ha : Pass H l u v A) (hz : Zone n l u) :
    (#F:ℝ) ≤ exp (4*band n u 1) := by
  let f : F → {r // Narrow A r} := fun x => ⟨x.val.x,h.narrow x.property⟩
  have hi : Function.Injective f := fun x y he => Subtype.ext
    (h.unique ha x.property y.property (congrArg (fun z : {r // Narrow A r} => z.val) he))
  have he := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := F),Fintype.card_coe] at he
  exact (Nat.cast_le.mpr he).trans (narrow_count ha hz)

end Start

end Bernoulli.Plane
