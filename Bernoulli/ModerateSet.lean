module

public import Bernoulli.UnitSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many usable coefficients in any sufficiently accurate approximation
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

def Diffuse (ρ ε : ℝ) (v : Fin n → ℝ) :=
  ∀ R ∈ thin (Fin n) ρ, ε ≤ mass Rᶜ v

noncomputable def moderate (ε h : ℝ) (v : Fin n → ℝ) :=
  univ.filter fun i => |v i| ≤ h ∧ ε/8 ≤ n*(v i)^2

theorem diffuse_near (hv : Diffuse ρ ε v) (he : energy (v-w) ≤ ε/8) :
    Diffuse ρ (ε/4) w := by
  intro R hR
  linarith only [mass_triangle v w Rᶜ,hv R hR,he,energy_nonneg (v-w)]

theorem approximation_energy (hv : energy v ≤ 1) (he : energy (v-w) ≤ 1) : energy w ≤ 4 := by
  have hl := energy_sub_bound v (v-w)
  rw [sub_sub_cancel] at hl
  linarith only [hv,he,hl]

theorem moderate_rest (w : Fin n → ℝ) (h : ℝ) (hε : 0 < ε) (hn : 0 < n) :
    mass (errors h w ∪ moderate ε h w)ᶜ w ≤ ε/8 := by
  let F := (errors h w ∪ moderate ε h w)ᶜ
  have hb (i : Fin n) (hi : i ∈ F) : (n:ℝ) * (w i)^2 ≤ ε/8 := by
    obtain ⟨hi',hj⟩ := not_or.mp (fun hu => (mem_compl.mp hi) (mem_union.mpr hu))
    exact le_of_not_ge fun h' => hj (mem_filter.mpr ⟨mem_univ _,small_after hi',h'⟩)
  have ha : (#F:ℝ) ≤ n := by exact_mod_cast (card_le_univ F).trans_eq (Fintype.card_fin n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [mass,mul_sum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem moderate_many (hv : Diffuse ρ ε v) (he : energy (v-w) ≤ ε/8)
    (hw : energy w ≤ 4) (hh : 0 < h) (hε : 0 < ε) (hn : 0 < n)
    (hn' : 4/h^2 ≤ ρ/2*n) : ρ/2*n < (#(moderate ε h w):ℝ) := by
  have hc : (#(errors h w):ℝ) ≤ ρ/2*n :=
    ((le_div_iff₀ (by positivity)).mpr ((error_cost hh.le w).trans hw)).trans hn'
  by_contra! hf
  have hm : (#(errors h w ∪ moderate ε h w):ℝ) ≤ #(errors h w) + (#(moderate ε h w):ℝ) := by
    exact_mod_cast card_union_le _ _
  have ht : (errors h w ∪ moderate ε h w) ∈ thin (Fin n) ρ := by
    rw [thin_mem,Fintype.card_fin]
    linarith only [hc,hf,hm]
  linarith only [diffuse_near hv he _ ht,moderate_rest w h hε hn,hε]

end Bernoulli.Gap
