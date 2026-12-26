module

public import Bernoulli.ColumnPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real kernel tests with two unconstrained output coordinates
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}

abbrev Twice (I : Type) := Unit ⊕ Unit ⊕ I

def ordinary (i : I) : Twice I := inr (inr i)
def left : Twice I := inr (inl ())
def right : Twice I := inl ()

def visible (A : Sample (Twice I)) (k : Twice I) (i : I) := A s(ordinary i,k)

def Distinct (A : Sample (Twice I)) :=
  (∀ k, visible A k ≠ fun _ => false) ∧ Function.Injective (visible A)

def Vanish (A : Sample (Twice I)) (v : Twice I → K) :=
  ∀ i, (binary K A *ᵥ v) (ordinary i) = 0

variable {A : Sample (Twice I)} {v : Twice I → K}

omit [DecidableEq I] in
theorem three (ht : Distinct A) (hv : Vanish A v) (hne : v ≠ 0) : 2 < #(active v) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨j,hj,hij⟩ : ∃ j, v j ≠ 0 ∧ i ≠ j := by
    by_contra! he
    have hs : active v ⊆ {i} := fun k hk =>
      mem_singleton.mpr (he k (mem_active.mp hk)).symm
    apply ht.1 i
    funext k
    have h := hv k
    rw [mulVec_active hs,sum_singleton,binary_apply] at h
    exact pick_injective (one_ne_zero : (1:K) ≠ 0) ((mul_eq_zero.mp h).resolve_right hi)
  by_contra h
  have hs : active v ⊆ {i,j} := by
    intro k hk
    by_cases hki : i = k
    · simp [hki]
    by_cases hkj : j = k
    · simp [hkj]
    exact (h (two_lt_card.mpr ⟨i,mem_active.mpr hi,j,mem_active.mpr hj,k,hk,hij,hki,hkj⟩)).elim
  apply hij
  apply ht.2
  funext k
  have he := hv k
  rw [mulVec_active hs,sum_pair hij,binary_apply,binary_apply] at he
  unfold visible
  cases e : A s(ordinary k,i) <;> cases f : A s(ordinary k,j) <;> simp_all only
    [pick_false,pick_true,zero_mul,one_mul,zero_add,add_zero]

theorem reduce_vanish [Fact q.Prime] {w : Twice I → ℝ} (hu : Vanish A w) (hne : w ≠ 0) :
    ∃ v : Twice I → ZMod q, v ≠ 0 ∧ collision (walk w univ) ≤ collision (walk v univ) ∧
      Vanish A v := by
  obtain ⟨v,hv,he⟩ := reduce_walk hne q
  refine ⟨v,hv,prob_mono (fun _ => he _ _),?_⟩
  intro i
  have hz := hu i
  rw [binary_mulVec] at hz
  have ha := he (row (ordinary i) A) (fun _ => false) (by simpa [walk] using hz)
  rw [binary_mulVec,ha]
  simp [walk]

end Bernoulli.Exchange
