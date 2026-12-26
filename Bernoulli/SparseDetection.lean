module

public import Bernoulli.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turning a compressible vector with a two-valued image into a grid witness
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

def Twin (B : Sample (Fin n)) (v : Fin n → ℝ) :=
  ∃ (a b : ℝ) (E : Finset (Fin n)), |a| ≤ n+2 ∧ |b| ≤ n+2 ∧ #E ≤ 2 ∧
    ∀ i ∉ E, (mat B *ᵥ v) i = a ∨ (mat B *ᵥ v) i = b

def Robust (h ρ ε : ℝ) (B : Sample (Fin n)) :=
  ∀ v : Fin n → ℝ, energy v ≤ 1 → Apart v (2*h) → Twin B v →
    ∀ R ∈ thin (Fin n) ρ, ε ≤ mass Rᶜ v

theorem close_on (hp : Precision δ h M) (hv : energy v ≤ 1)
    (hR : mass Rᶜ v ≤ 1/(M:ℝ)^2) :
    ∃ w ∈ supported R M, energy (v-w) ≤ 2/(M:ℝ)^2 ∧
      40000*energy (v-w) ≤ δ/2 * (h/2)^2 := by
  obtain ⟨w,hw,he⟩ := supported_exists hp.pos hv R
  have ht : energy (v-w) ≤ 2/(M:ℝ)^2 := he.trans ((add_le_add le_rfl hR).trans_eq (by ring))
  exact ⟨w,hw,ht,(mul_le_mul_of_nonneg_left ht (by norm_num)).trans hp.budget⟩

theorem detect_twin (hp : Precision δ h M) (hb : Arc.Bounded B)
    (hh : 0 < h) (hn : 2 ≤ δ/2*n) (hr : ¬Robust h ρ (1/(M:ℝ)^2) B) :
    Detect ρ δ h M B := by
  unfold Robust at hr
  push Not at hr
  obtain ⟨v,hv,ha,⟨a,b,E,ha',hb',hE,hi⟩,R,hR,hq⟩ := hr
  obtain ⟨w,hw,he,he'⟩ := close_on hp hv hq.le
  obtain ⟨a₁,ha₁,ha₂⟩ := grid_exists hp.pos ha'
  obtain ⟨b₁,hb₁,hb₂⟩ := grid_exists hp.pos hb'
  let S := E ∪ errors (h/2) (mat B *ᵥ (v-w))
  have hs : S ∈ thin (Fin n) δ :=
    omit_errors hb hh he' ((show (#E:ℝ) ≤ 2 by exact_mod_cast hE).trans hn)
  refine ⟨R,hR,S,hs,w,hw,a₁,ha₁,b₁,hb₁,Or.inl (apart_close hp ha he),?_⟩
  intro i hii
  have hi' : i ∉ E ∧ i ∉ errors (h/2) (mat B *ᵥ (v-w)) :=
    not_or.mp (fun h => (mem_compl.mp hii) (mem_union_left _ (mem_union.mpr h)))
  rcases hi i hi'.1 with hh|hh
  · exact Or.inl (nearby_band (ha₂.trans hp.half) hh hi'.2)
  exact Or.inr (nearby_band (hb₂.trans hp.half) hh hi'.2)

end Bernoulli.Gap
