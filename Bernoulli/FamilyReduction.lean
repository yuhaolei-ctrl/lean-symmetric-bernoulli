module

public import Bernoulli.GoodDeletions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# It suffices to count qualified triples in a deterministic family
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {P : Sample (Fin (n+2)) → Prop}

open Filter
open scoped Topology

def CountProperty (K τ : ℝ) :=
  ∃ C c : ℝ, 64 ≤ C ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ (A : Sample (Pos n)) (u : Full n),
    Family A u K τ → c * sizeR n ^ 3 ≤ score C A

theorem select_scale (he : 0 < ε) (ht : 0 < τ) (hb : 0 < β) :
    ∃ K : ℝ, 100 ≤ K ∧ 1/K ≤ τ ∧ (1/K)^2 ≤ ε/2 ∧ (1/K)^2 ≤ β := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have h1 := h.eventually (gt_mem_nhds ht)
  have h2 := (h.pow 2).eventually (gt_mem_nhds (show (0:ℝ)^2 < ε/2 by
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity))
  have h3 := (h.pow 2).eventually (gt_mem_nhds (show (0:ℝ)^2 < β by simpa using hb))
  obtain ⟨k,⟨ha,hc⟩,hd,hk⟩ :=
    ((h1.and h2).and (h3.and (eventually_ge_atTop 100))).exists
  exact ⟨(k:ℝ),by exact_mod_cast hk,ha.le,hc.le,hd.le⟩

theorem main_of_families (hs : ∀ K τ : ℝ, 100 ≤ K → 0 < τ → 1/K ≤ τ → CountProperty K τ) :
    Tendsto (fun n => p n / scale n) atTop (𝓝 1) := by
  obtain ⟨ρ,ε,hr,_,he,hf⟩ := flat_typical
  let τ := ρ/40000000
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨β,hb,hg⟩ := gaps_typical (show 0 < τ/4 by positivity)
  obtain ⟨K,hK,hl,hε,hβ⟩ := select_scale he ht hb
  obtain ⟨C,c,hC,hc,h⟩ := hs K τ hK ht hl
  apply main_of_cover hC hc
  have hρ : (1/K)^2 ≤ ρ/4 := by
    have hk : 1 ≤ K := by linarith only [hK]
    have ha := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hk
    have hh : (1/K)^2 ≤ 1/K := by
      rw [sq]
      exact mul_le_of_le_one_right (by positivity) (by simpa using ha)
    unfold τ at hl
    linarith only [hh,hl,hr]
  filter_upwards [h,(tendsto_add_atTop_nat 2).eventually (hf.and hg).cut,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K^10))] with n hn hc' hn'
  refine ⟨_,hc',?_⟩
  intro A ha ho hp
  obtain ⟨u,hu⟩ := normalized ha ho
  exact hn A u (hu.family ⟨hK,ht,hl,hn'⟩ he hr (by unfold τ; linarith) hε hρ hβ hp)

end Bernoulli.Pole
