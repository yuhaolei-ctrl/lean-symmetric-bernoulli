module

public import Bernoulli.DualScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint concentration for a selected block of coordinates
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

variable {D : Type} [Fintype D] [DecidableEq D]

variable [DecidableEq I]

def mask (S : Finset I) (y : I → ZMod q) : I → ZMod q :=
  fun i => if i ∈ S then y i else 0

noncomputable def factor (S : Finset I) (v : I → D → ZMod q) :=
  mean (fun u => ∏ i, fast (mask S (freq v u) i))

theorem factor_nonneg (S : Finset I) (v : I → D → ZMod q) :
    0 ≤ factor S v := mean_nonneg (fun _ => prod_nonneg (fun _ _ => (fast_range _).1))

theorem masked_atom (v : I → D → ZMod q) (S : Finset I) (a : D → ZMod q) :
    atom (walk v S) a ≤ factor S v := by
  let f := fun (b : I → Bool) u => (stdAddChar (u ⬝ᵥ (walk v S b - a))).re
  have hf (b : I → Bool) : ind (walk v S b = a) = mean (f b) := by
    unfold f
    rw [vector_char_mean_re,sub_eq_zero]
  rw [atom,prob_eq_mean]
  simp_rw [hf]
  rw [mean_comm f]
  apply mean_mono
  intro u
  let y := mask S (freq v u)
  let c := stdAddChar (-(u ⬝ᵥ a))
  let F := fun b : I → Bool => stdAddChar (∑ i, y i * fieldBit (b i))
  have hF (b : I → Bool) : f b u = (c * F b).re := by
    have hz : ∑ i, y i * fieldBit (b i) = u ⬝ᵥ walk v S b := by
      simp [y,mask,ite_mul,freq_walk]
    unfold f c F
    rw [hz,dotProduct_sub,sub_eq_add_neg,add_comm,AddChar.map_add_eq_mul]
  simp_rw [hF]
  rw [← cmean_re (fun b => c * F b),cmean_mul]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,show ‖c‖ = 1 from char_norm _,one_mul]
  exact bit_transform y

theorem multiplier_exp (y : ZMod q) {t : ℝ} :
    multiplier t y ≤ Real.exp (-(t * loss y)) := by
  unfold multiplier loss
  linarith only [Real.add_one_le_exp (-(t * (1 - (stdAddChar y).re)))]

theorem full_atom (v : I → D → ZMod q) (a : D → ZMod q) :
    atom (walk v univ) a ≤ Z (space v) (1/8) := by
  refine (masked_atom v _ a).trans ?_
  rw [Z_mean]
  apply mean_mono
  intro u
  rw [cost,mul_sum,← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (fast_range _).1)
  intro i _
  simp only [mask,mem_univ,ite_true]
  refine (multiplier_exp _ (t := 1/4)).trans (Real.exp_le_exp.mpr ?_)
  linarith only [loss_nonneg (freq v u i)]

end Bernoulli.Spectrum
