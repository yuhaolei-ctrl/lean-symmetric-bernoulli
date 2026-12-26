module

public import Bernoulli.ModerateSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A block of limited size which retains a constant amount of energy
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
variable {v w u : Fin n → ℝ} {E T₀ : Finset (Fin n)}

omit [Fintype I] [DecidableEq I] in
theorem subset_at_scale (ht : 2 ≤ t) (hu : t ≤ (#U:ℝ)) :
    ∃ V ⊆ U, t/2 ≤ (#V:ℝ) ∧ (#V:ℝ) ≤ t := by
  have hf := Nat.floor_le (by linarith : 0 ≤ t)
  have he := Nat.lt_floor_add_one t
  obtain ⟨V,hV,h⟩ := exists_subset_card_eq (Nat.cast_le.mp (hf.trans hu))
  exact ⟨V,hV,by rw [h]; linarith only [ht,he],by rw [h]; exact hf⟩

theorem moderate_block (hε : 0 < ε) (hn : 0 < n) (ht : 2 ≤ δ*n)
    (hm : δ*n ≤ (#(moderate ε h w):ℝ)) :
    ∃ U : Finset (Fin n), (#U:ℝ) ≤ δ*n ∧ (∀ i ∈ U, |w i| ≤ h) ∧ δ*ε/16 ≤ mass U w := by
  obtain ⟨U,hU,ha,hb⟩ := subset_at_scale ht hm
  refine ⟨U,hb,fun i hi => (mem_filter.mp (hU hi)).2.1,?_⟩
  have he (i : Fin n) (hi : i ∈ U) : ε/8 ≤ n*(w i)^2 :=
    (mem_filter.mp (hU hi)).2.2
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right ha hε.le]) hh

theorem free_block (hv : Diffuse ρ ε v) (hx : energy v ≤ 1)
    (he : energy (v-w) ≤ 2/(M:ℝ)^2)
    (hm : 2/(M:ℝ)^2 ≤ min 1 (ε/8)) (hh : 0 < h) (hε : 0 < ε)
    (hd : 0 < δ) (hr : δ ≤ ρ/2) (hn : 0 < n) (hn' : 4/h^2 ≤ ρ/2*n)
    (ht : 2 ≤ δ*n) :
    ∃ U : Finset (Fin n), (#U:ℝ) ≤ δ*n ∧ (∀ i ∈ U, |w i| ≤ h) ∧
      (√(δ*ε/16))^2 ≤ mass U w := by
  have he' := le_min_iff.mp (he.trans hm)
  have hw := approximation_energy hx he'.1
  have hf := moderate_many hv he'.2 hw hh hε hn hn'
  simp only [sq_sqrt (by positivity : 0 ≤ δ*ε/16)]
  exact moderate_block hε hn ht ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans hf.le)

end Bernoulli.Gap
