module

public import Bernoulli.ErrorRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choice of accuracy and preservation of distance from coordinate axes
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Parity
variable {M L D H : ℕ}
open Filter Transfer Bernoulli.Frame
variable {A : Sample I} {B : Sample (Fin n)} {R S : Finset (Fin n)}

structure Precision (δ h : ℝ) (M : ℕ) : Prop where
  pos : 0 < M
  half : 1/(M:ℝ) ≤ h/2
  budget : 40000 * (2/(M:ℝ)^2) ≤ δ/2 * (h/2)^2

theorem precision_for (hd : 0 < δ) (hh : 0 < h) : ∃ M, Precision δ h M := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := (ht.const_div_atTop 1).eventually (gt_mem_nhds (by positivity : (0:ℝ) < h/2))
  have h2 := (ht.const_div_atTop 80000).eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < δ/2 * (h/2)^2))
  obtain ⟨M,hM,hM',hm⟩ := ((h1.and h2).and (eventually_ge_atTop 1)).exists.imp
    (fun M h => And.intro h.1.1 (And.intro h.1.2 h.2))
  refine ⟨M,hm,hM.le,le_trans ?_ hM'.le⟩
  have ha : (1:ℝ) ≤ M := by exact_mod_cast hm
  rw [← mul_div_assoc,show (40000:ℝ)*2 = 80000 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_self_pow₀ ha (by decide))

omit [DecidableEq I] in
theorem mass_triangle (x y : I → ℝ) (T : Finset I) :
    mass T x ≤ 2*energy (x-y) + 2*mass T y := by
  have he : mass T x ≤ 2*mass T (x-y) + 2*mass T y := by
    rw [mass,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum ?_
    intro i _
    rw [Pi.sub_apply]
    nlinarith only [sq_nonneg (x i - 2*y i)]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (mass_le _ _) (by norm_num)) le_rfl)

theorem apart_close (hp : Precision δ h M) (hx : Apart x (2*h))
    (he : energy (x-y) ≤ 2/(M:ℝ)^2) : Apart y h := by
  have hm : 1/(M:ℝ)^2 ≤ (h/2)^2 := by
    rw [← one_pow 2,← div_pow]
    exact pow_le_pow_left₀ (by positivity) hp.half 2
  have hq : energy (x-y) ≤ h^2 := by
    rw [show (2:ℝ) / (M:ℝ)^2 = 2*(1 / (M:ℝ)^2) by ring] at he
    linarith only [hm,he,sq_nonneg h]
  constructor
  · have hz : energy x ≤ 2*energy (x-y) + 2*energy y := mass_triangle x y univ
    linarith only [hz,hq,hx.1,sq_nonneg h]
  intro i
  linarith only [mass_triangle x y (univ.erase i),hq,hx.2 i,sq_nonneg h]

end Bernoulli.Gap
