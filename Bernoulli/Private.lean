module

public import Bernoulli.GiantDecay
import Mathlib.Tactic.Positivity

/-!
# When a large prime divides two coordinates of a primitive null vector

Deleting either coordinate gives a nonzero modular null vector with
a zero coordinate on an ordinary core. The simultaneous estimate from
the preceding modules is designed for precisely this situation.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {n Q q : ℕ} {A : Sample (Fin (n+1))} {i j : Fin (n+1)}
  {u : Fin (n+1) → ℤ}

def PrivateAt {ι : Type} (Q : ℕ) (u : ι → ℤ) (i : ι) : Prop :=
  ∃ q : ℕ, Q < q ∧ q.Prime ∧ (q:ℤ) ∣ u i ∧ ∀ j, j ≠ i → ¬(q:ℤ) ∣ u j

theorem private_distinct {ι : Type} {v : ι → ℤ} {I : Finset ι}
    (h : ∀ i ∈ I, PrivateAt Q v i) :
    ∃ f : I ↪ ℕ, ∀ i, Q < f i ∧ (f i).Prime ∧ (f i:ℤ) ∣ v i := by
  choose p hp hq hd hx using fun i : I => h i i.property
  refine ⟨⟨p,?_⟩,fun i => ⟨hp i,hq i,hd i⟩⟩
  intro i j he
  by_contra hne
  exact hx i j (fun h => hne (Subtype.ext h.symm)) (he.symm ▸ hd j)

theorem minor_null {K : Type} [Ring K] {v : Fin (n+1) → K}
    (hv : binary K A *ᵥ v = 0) (hi : v i = 0) :
    binary K (minorAt i A) *ᵥ (v ∘ i.succAbove) = 0 := by
  funext j
  have he := congrFun hv (i.succAbove j)
  rw [mulVec,dotProduct,Fin.sum_univ_succAbove _ i,hi,mul_zero,zero_add] at he
  simpa only [mulVec,dotProduct,minorAt,binary_apply,core_apply,relabel_apply,
    moveFirst_inr,Function.comp_apply,Pi.zero_apply] using he

theorem shared_giant_zero (hu : Generator A u) (hQ : Q < q) (hp : q.Prime)
    (hi : (q:ℤ) ∣ u i) (hj : (q:ℤ) ∣ u j) (hne : j ≠ i) :
    GiantZero Q (minorAt i A) := by
  have : Fact q.Prime := ⟨hp⟩
  let v := fun a => (u a:ZMod q)
  have hz : v i = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi
  have hn : v ∘ i.succAbove ≠ 0 := by
    intro h
    apply hu.nonzero_mod q
    funext a
    by_cases e : a = i
    · exact e.symm ▸ hz
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    exact congrFun h k
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hne
  exact ⟨j,q,hQ,hp,v ∘ i.succAbove,hn,minor_null hu.mod_null hz,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj⟩

/-- A core with many fresh columns and a large prime square. -/
def Crowded (B : Sample (Fin n)) : Prop :=
  LargePrime B ∧ (n+1)^3 < countCols Fresh B

/-- Cores whose contribution to the count is bounded by the two sieves. -/
def Screened (H : ℕ) (B : Sample (Fin n)) : Prop :=
  countCols Fresh B ≤ (n+1)^3 ∧
    (MediumSquare (n-1) H (intBits B).det ∨ GiantZero (primeLimit (n-1)) B)

theorem unusual_cases {H : ℕ} (hh : H+2 ≤ roughStart (n+1))
    (he : Exceptional A) (hc : corank A = 1) (hu : Generator A u) (hi : i ∈ unusual u) :
    PrivateAt (primeLimit (n-1)) u i ∨ Crowded (minorAt i A) ∨ Screened H (minorAt i A) := by
  have hf := (fitsAt_large A i).mp (unusual_large he hc hu hi)
  by_cases ht : (n+1)^3 < countCols Fresh (minorAt i A)
  · exact Or.inr (Or.inl ⟨hf.2,ht⟩)
  have hm := minor_square hu he.1 i
  have hx : (u i).natAbs ≤ (n+1).factorial := by
    have hl := Int.natAbs_le_of_dvd_ne_zero ((dvd_pow_self (u i) (by decide : 2 ≠ 0)).trans hm) hf.2.1
    exact hl.trans ((intBits_det_le _).trans (Nat.factorial_le (by omega)))
  obtain ⟨q,hq,hp,hd⟩ := unusual_prime (mem_unusual.mp hi) hx
  by_cases h : primeLimit (n-1) < q
  · by_cases hs : ∀ j, j ≠ i → ¬(q:ℤ) ∣ u j
    · exact Or.inl ⟨q,h,hp,hd,hs⟩
    push Not at hs
    obtain ⟨j,hj,hj'⟩ := hs
    exact Or.inr (Or.inr ⟨le_of_not_gt ht,Or.inr (shared_giant_zero hu h hp hd hj' hj)⟩)
  exact Or.inr (Or.inr ⟨le_of_not_gt ht,Or.inl ⟨q,hh.trans hq,le_of_not_gt h,hp,
    (pow_dvd_pow_of_dvd hd 2).trans hm⟩⟩)

end Bernoulli
