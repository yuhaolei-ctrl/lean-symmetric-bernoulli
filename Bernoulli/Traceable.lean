module

public import Bernoulli.PaddedControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Following an invertible minor by one or two deletions
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}
variable {q : ℕ} [NeZero q] {A : Sample (Fin m)} {v : Fin m → ZMod q}

open Matrix Sum

variable {C : Sample (Fin (m+1))}

def OpenMinor (C : Sample (Fin (m+1))) := ∃ i, ¬BitSingular (minorAt i C)

def Tracked (j : ℕ) (C : Sample (Fin (m+1))) :=
  OpenMinor C ∨ (0 < j ∧ ¬ BitSingular C)

theorem open_of_one (hc : corank C = 1) : OpenMinor C := by
  obtain ⟨i,hi⟩ := exists_nonzero_cofactor hc
  rw [cofactor_det] at hi
  refine ⟨i,?_⟩
  rw [BitSingular,← cast_det]
  exact_mod_cast hi

theorem deletion_one (z : Unit ⊕ Fin m → Bool) (hb : ¬ BitSingular (border A z))
    (ha : BitSingular A) : corank A = 1 := by
  have hh : Bernoulli.Hit A z := by
    obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr ha
    refine ⟨v,he,fun hz => hb ?_⟩
    apply exists_mulVec_eq_zero_iff.mp
    refine ⟨Bernoulli.pad v,?_,Bernoulli.pad_mem.mpr ⟨he,hz⟩⟩
    intro h
    exact hv (funext fun i => congrFun h (inr i))
  have hn : ¬0 < corank (border A z) := mt corank_pos.mp hb
  have he := hh.corank_drop
  omega

theorem traced_minor {D : Sample (Fin (m+2))} (h : Tracked j D) :
    ∃ i, Tracked (j+1) (minorAt i D) ∧ (j = 0 → ¬ BitSingular (minorAt i D)) := by
  rcases h with ⟨i,hi⟩|⟨hj,hd⟩
  · exact ⟨i,Or.inr ⟨Nat.succ_pos _,hi⟩,fun _ => hi⟩
  let e := moveFirst (0 : Fin (m+2))
  let B := relabel e D
  refine ⟨0,?_,fun h0 => (hj.ne h0.symm).elim⟩
  by_cases hc : BitSingular (core B)
  · apply Or.inl
    apply open_of_one
    refine deletion_one (row (inl ()) B) ?_ hc
    change ¬ BitSingular (border (core B) (row (inl ()) B))
    rw [border_core,← corank_pos,show corank B = corank D from corank_relabel e D,corank_pos]
    exact hd
  exact Or.inr ⟨Nat.succ_pos _,hc⟩

theorem tracked_regular (w : Range n l u) (hm : m+1 ≤ n) (hn : 99*n ≤ 100*m)
    (ht : Tracked (j+1) C) (hj : j = 0 → ¬BitSingular C)
    (ha : ¬BitSingular C → Regular q n l u C)
    (he : ∀ i, ¬BitSingular (minorAt i C) → Regular q n l u (minorAt i C)) :
    Prepared q n l u j C := by
  by_cases hc : BitSingular C
  · obtain ⟨i,hi⟩ := ht.resolve_right fun h => h.2 hc
    cases j with
    | zero => exact (hj rfl hc).elim
    | succ j => exact pad_prepared w (by omega) hn (he i hi) _
  exact prepared w hm (by omega) (ha hc) j

theorem minor_prob (i : Fin (m+1)) (P : Sample (Fin m) → Prop) :
    prob (fun C => P (minorAt i C)) = prob P := by
  rw [← prob_fst (Ω' := Unit ⊕ Fin m → Bool) P]
  exact prob_equiv ((relabel (moveFirst i)).trans (borderEquiv _)) fun _ => Iff.rfl

end Edge

end Bernoulli.Profile
