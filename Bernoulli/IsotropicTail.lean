module

public import Bernoulli.CodeRate
import Mathlib.Tactic.Positivity

/-!
# Probability of finding an isotropic lattice of low height

The lattice and the number of short vectors in the code can both
depend on the sample. Only the prices and the size limits are fixed.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Finset

variable {n t d a b H m k K c : ℕ}

def Eligible (a b H c t : ℕ) (L : Grid (Fin n)) : Prop :=
  Generated L H ∧ t ≤ finrank ℤ L ∧ 10000000 * (c+1) ≤ t ∧
  8 * logSq L ≤ (t:ℝ) * Real.log a ∧ charge a L ≤ (t:ℝ) * Real.log b

def LowIsotropic (a b H m k K c : ℕ) (A : Sample (Fin n)) : Prop :=
  ¬BitSingular A ∧ ∃ (L : Grid (Fin n)) (t : ℕ), Isotropic (bits A)⁻¹ L ∧
    Eligible a b H c t L ∧
    100000000 * overhead n b m k K ≤ (t:ℝ) ∧
    200000000 * (t:ℝ) * Real.log (2*(H:ℝ)+1) ≤ n

theorem isotropic_tail (ha : 0 < a) (hp : 0 < Real.log a) (h : Parameters n b H m k K)
    (hm : 4000000000 * (m:ℝ) * Real.log b ≤ (k:ℝ)+1) (c : ℕ) :
    prob (LowIsotropic (n := n) a b H m k K c) ≤ ((n:ℝ)+1)^2 * (1/2:ℝ)^(n*c) := by
  let E := fun u : ℕ × ℕ => fun A : Sample (Fin n) =>
    3*u.1 ≤ 2*n ∧ 10000000 * (c+1) ≤ u.1 ∧
    100000000 * overhead n b m k K ≤ (u.1:ℝ) ∧
    200000000 * (u.2:ℝ) * Real.log (2*(H:ℝ)+1) ≤ n ∧ Captured a b H u.2 u.1 A
  have hb : 0 < Real.log b := lt_of_lt_of_le zero_lt_one h.log_le
  have he (u : ℕ × ℕ) : prob (E u) ≤ (1/2:ℝ)^(n*c) := by
    by_cases hu : ∃ A, E u A
    · obtain ⟨A,hd,hc,ho,ht,_⟩ := hu
      refine le_trans ?_ ((captured_bound ha h u.1 u.2).trans
        (absorb_cost hd hc (cost_small hb ho hm ht)))
      exact prob_mono (P := E u) fun _ g => g.2.2.2.2
    rw [prob_of_empty (P := E u) (fun A hA => hu ⟨A,hA⟩)]
    positivity
  let S := range (n+1) ×ˢ range (n+1)
  have ht := prob_union_le S E ((1/2:ℝ)^(n*c)) fun u _ => he u
  have hs : (#S:ℝ) = (n+1:ℝ)^2 := by simp [S,sq]
  rw [hs] at ht
  refine le_trans (prob_mono ?_) ht
  rintro A ⟨hA,L,t,hl,⟨hg,hr,hc,hh,hb'⟩,ho,hw⟩
  obtain ⟨d,hd,hn,hE⟩ := capture hA ha hp hb.le hl hg hr hh hb'
  rw [Fintype.card_fin] at hn
  exact ⟨(d,t),mem_product.mpr ⟨mem_range.mpr (show d < n+1 by omega),
    mem_range.mpr (show t < n+1 by omega)⟩,hn,hc.trans hd,
    ho.trans (Nat.cast_le.mpr hd),hw,hE⟩

end Bernoulli.Parity
