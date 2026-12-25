module

public import Bernoulli.MaskMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thinning the set of coordinates while retaining a joint atom bound
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D : Type} [Fintype D] [DecidableEq D]

variable [DecidableEq I] {d : ℕ} [NeZero d]

def chosen (p : I → Fin d) : Finset I := univ.filter fun i => p i = 0

theorem marked_mean (a : ℝ) :
    mean (fun p : Fin d => if p = 0 then a else 1) = 1 - 1/d * (1-a) := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h (p : Fin d) : (if p = 0 then a else 1) = 1 - (if p = 0 then (1-a) else 0) := by
    split <;> ring
  simp_rw [h]
  simp [mean,sum_sub_distrib]
  field_simp

theorem chosen_mean (v : I → D → ZMod q) :
    mean (fun p : I → Fin d => factor (chosen p) v) ≤ Z (space v) (1/(4*d)) := by
  unfold factor
  rw [mean_comm (fun (p : I → Fin d) (u : D → ZMod q) =>
    ∏ i, fast (mask (chosen p) (freq v u) i)), Z_mean]
  apply mean_mono
  intro u
  let y := freq v u
  let f := fun i (p : Fin d) => if p = 0 then fast (y i) else 1
  have h (p : I → Fin d) (i : I) : fast (mask (chosen p) y i) = f i (p i) := by
    by_cases hp : p i = 0
    · simp [f,mask,chosen,hp]
    · simp [f,mask,chosen,hp,fast,multiplier]
  change mean (fun p : I → Fin d => ∏ i, fast (mask (chosen p) y i)) ≤ _
  simp_rw [h]
  rw [mean_pi_mul f,cost,mul_sum,← sum_neg_distrib,Real.exp_sum]
  have h0 (i : I) (p : Fin d) : 0 ≤ f i p := by
    unfold f
    split
    · exact (fast_range _).1
    · norm_num
  apply prod_le_prod₀ (fun i _ => mean_nonneg (h0 i))
  intro i _
  unfold f
  rw [marked_mean]
  have he : 1 - 1/(d:ℝ) * (1 - fast (y i)) = multiplier (1/(4*d)) (y i) := by
    have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    unfold fast multiplier
    field_simp
    ring
  rw [he]
  exact multiplier_exp _

theorem chosen_size :
    mean (fun p : I → Fin d => (#(chosen p):ℝ)) = Fintype.card I / (d:ℝ) := by
  let f := fun i (p : I → Fin d) => ind (p i = 0)
  have h1 (p : I → Fin d) : (#(chosen p):ℝ) = ∑ i, f i p := by
    exact (ind_filter univ (fun i => p i = 0)).symm
  have h2 (i : I) : mean (f i) = 1/(d:ℝ) := by
    let z := fun j (p : Fin d) => if j = i then ind (p = 0) else 1
    have he (p : I → Fin d) : f i p = ∏ j, z j (p j) := by simp [f,z]
    rw [show f i = fun p => ∏ j, z j (p j) from funext he]
    rw [mean_pi_mul z, prod_eq_single i]
    · have hx : (∑ p : Fin d, ind (p = 0)) = 1 := by
        rw [sum_eq_single 0] <;> simp
        exact fun _ h => ind_of_false h
      simp [z,mean,hx]
    · intro j _ hj
      simp [z,hj,mean_const]
    · simp
  simp_rw [h1]
  rw [mean_sum f]
  simp_rw [h2]
  simp [div_eq_mul_inv]

end Bernoulli.Spectrum
