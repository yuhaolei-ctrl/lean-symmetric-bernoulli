module

public import Bernoulli.SecondRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two disjoint coordinate sets with two rounds of selection
-/

@[expose] public section

namespace Bernoulli.Arc

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b m k n l u : ℕ}

abbrev Key (ι : Type) := Finset ι × Finset ι

def Allowed (b : ℕ) (v : ι → ℤ) (L : Key ι) (x : ℤ) :=
  Near (walk v L.1) x ∧ (collision (walk v L.1)/2^b < collision (walk v L.2) →
    Fine b v L.2 x)

def Pair (b : ℕ) (L R : Key ι) (v : ι → ℤ) :=
  ∀ i ∉ L.2 ∪ R.2, Allowed b v L (v i) ∧ Allowed b v R (v i)

def Fits (k : ℕ) (L : Key ι) := L.1 ⊆ L.2 ∧ #L.2 ≤ k

theorem choose_key (v : ι → ℤ) (U : Finset ι) (hc : rate^k < collision (walk v univ))
    (b : ℕ) :
    ∃ L : Key ι, L.2 ⊆ U ∧ Fits (k+4*4^b*b) L ∧
      ∀ i ∈ U, i ∉ L.2 → Allowed b v L (v i) := by
  obtain ⟨T,ht,hs,ha⟩ := select_one v U hc
  obtain ⟨L,hl,hT,hk,hf⟩ := refine_one b v U ht
  refine ⟨(T,L),hl,⟨hT,le_trans hk (Nat.add_le_add_right hs.le _)⟩,
    fun i hi he => ⟨ha i hi (fun h => he (hT h)),fun hn => ?_⟩⟩
  exact (hf.resolve_left hn.not_ge) i hi he

theorem keys (v : ι → ℤ) (hc : rate^k < collision (walk v univ)) (b : ℕ) :
    ∃ L R : Key ι, Fits (k+4*4^b*b) L ∧ Fits (k+4*4^b*b) R ∧
      Disjoint L.2 R.2 ∧ Pair b L R v := by
  obtain ⟨L,_,hl,ha⟩ := choose_key v univ hc b
  obtain ⟨R,hr,hR,hb⟩ := choose_key v (L.2ᶜ) hc b
  refine ⟨L,R,hl,hR,disjoint_left.mpr (fun _ h h' => mem_compl.mp (hr h') h),?_⟩
  intro i hi
  simp only [mem_union, not_or] at hi
  exact ⟨ha i (mem_univ _) hi.1,hb i (mem_compl.mpr hi.1) hi.2⟩

end Bernoulli.Arc
