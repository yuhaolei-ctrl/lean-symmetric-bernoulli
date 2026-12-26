module

public import Bernoulli.BlockUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A vector with little mass on a large set signals a dense test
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
variable {X Y C : ℝ} {P : Finset (Fin n)}

theorem size_slack (hR : α*n ≤ (#R:ℝ)) (hs : S ∈ thin (Fin n) δ)
    (hP : (#P:ℝ) ≤ δ*n) (hd : δ ≤ α/4) :
    (#Rᶜ:ℝ) + α/2*n ≤ (#((S ∪ P)ᶜ):ℝ) := by
  have he (T : Finset (Fin n)) : (#Tᶜ:ℝ) + #T = n := by
    exact_mod_cast (card_compl_add_card T).trans (Fintype.card_fin n)
  have hu : (#(S ∪ P):ℝ) ≤ #S + (#P:ℝ) := by exact_mod_cast card_union_le S P
  linarith only [hR,thin_card hs,hP,he R,he (S ∪ P),hu,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]

theorem signal (hb : Budget α ε δ (√(δ*ε/16)) h M)
    (hd : 0 < δ) (he : 0 < ε) (hd' : δ ≤ α/4) (hr : δ ≤ ρ/2)
    (hn : 0 < n) (hn' : 4/h^2 ≤ ρ/2*n) (ht : 2 ≤ δ/2*n)
    (hA : Arc.Bounded B) (hB : Spread ρ ε B)
    (hv : energy v = 1) (hf : Few B v)
    (hR : α*n ≤ (#R:ℝ)) (hm : mass R v ≤ 1/(M:ℝ)^2) :
    Detected M α h (√(δ*ε/16)) B := by
  have htt : 2 ≤ δ*n := by linarith
  obtain ⟨w,hw,hc,hc'⟩ := close_on (R := Rᶜ) hb.precise hv.le (by rwa [compl_compl])
  obtain ⟨P,hP,h1,h2⟩ := free_block (hB _ hv hf) hv.le hc hb.close hb.pos he hd hr hn hn' htt
  obtain ⟨E,hE,hi⟩ := hf.constant
  obtain ⟨a,ha,ha'⟩ := grid_exists hb.precise.pos (sum_bound_fin hv.le)
  let S := E ∪ errors (h/2) (mat B *ᵥ (v-w))
  have hs : S ∈ thin (Fin n) δ :=
    omit_errors hA hb.pos hc' ((show (#E:ℝ) ≤ 2 by exact_mod_cast hE).trans ht)
  refine ⟨Rᶜ,(S ∪ P)ᶜ,P,size_slack hR hs hP hd',
    Disjoint.mono_right subset_union_right disjoint_compl_left,w,hw,h1,h2,a,ha,?_⟩
  intro i hii
  have hi' : i ∉ E ∧ i ∉ errors (h/2) (mat B *ᵥ (v-w)) :=
    not_or.mp (fun h => (mem_compl.mp hii) (mem_union_left _ (mem_union.mpr h)))
  exact nearby_band (ha'.trans hb.precise.half) (hi i hi'.1) hi'.2

omit [Fintype I] [DecidableEq I] in
theorem mass_smul (T : Finset I) (x : I → ℝ) (r : ℝ) :
    mass T (r • x) = r^2 * mass T x := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]

def NoGaps (α β : ℝ) (A : Sample I) :=
  ∀ x : I → ℝ, Few A x → ∀ U : Finset I,
    α*Fintype.card I ≤ (#U:ℝ) → β*energy x ≤ mass U x

end Bernoulli.Gap
