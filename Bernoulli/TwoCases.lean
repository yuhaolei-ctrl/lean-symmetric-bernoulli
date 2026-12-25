module

public import Bernoulli.Screen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Two remaining types of corank-one samples

Either linearly many coordinates of a primitive generator have a private
prime beyond the sieve, or linearly many deletions leave cores with more
than a cubic number of extensions and a large prime square divisor.
-/

@[expose] public section

namespace Bernoulli

open Finset Filter

variable {n : ℕ} {A : Sample (Fin (n+1))}

/-- Positions at which a prime divisor above the sieve range occurs
in no other coordinate of the generator. -/
noncomputable def privatePositions (u : Fin (n+1) → ℤ) : Finset (Fin (n+1)) := by
  classical
  exact univ.filter (PrivateAt (primeLimit (n-1)) u)

/-- Successful deletions with a condition on the remaining core. -/
noncomputable def positions (P : Sample (Fin n) → Prop) (A : Sample (Fin (n+1))) :
    Finset (Fin (n+1)) := by
  classical
  exact univ.filter (fun i => FitsAt (Marked P) i A)

/-- The generator has linearly many distinct private primes. -/
def ManyPrivate (A : Sample (Fin (n+1))) : Prop :=
  ∃ u : Fin (n+1) → ℤ, Generator A u ∧ n+1 ≤ 64 * #(privatePositions u)

def ManyCrowded (A : Sample (Fin (n+1))) : Prop :=
  n+1 ≤ 64 * #(positions Crowded A)

def ManyScreened (A : Sample (Fin (n+1))) : Prop :=
  n+1 ≤ 32 * #(positions (Screened (screenStart n)) A)

def HardSample (A : Sample (Fin (n+1))) : Prop :=
  (Exceptional A ∧ corank A = 1) ∧ (ManyPrivate A ∨ ManyCrowded A)

noncomputable def hardProb (n : ℕ) := prob (HardSample (n := n))

theorem private_prime_list (h : ManyPrivate A) :
    ∃ (u : Fin (n+1) → ℤ) (I : Finset (Fin (n+1))) (f : I ↪ ℕ),
      Generator A u ∧ n+1 ≤ 64 * #I ∧
      ∀ i, primeLimit (n-1) < f i ∧ (f i).Prime ∧ (f i:ℤ) ∣ u i := by
  classical
  obtain ⟨u,hu,hi⟩ := h
  have hh : ∀ i ∈ privatePositions u, PrivateAt (primeLimit (n-1)) u i :=
    fun _ h => (mem_filter.mp h).2
  obtain ⟨f,hf⟩ := private_distinct hh
  exact ⟨u,_,f,hu,hi,hf⟩

theorem two_cases (hh : 2 ≤ roughStart (n+1))
    (h : Exceptional A ∧ corank A = 1) :
    HardSample A ∨ MostlySmooth A ∨ ManyScreened A := by
  classical
  by_cases hs : MostlySmooth A
  · exact Or.inr (Or.inl hs)
  by_cases ht : ManyScreened A
  · exact Or.inr (Or.inr ht)
  left
  refine ⟨h,?_⟩
  obtain ⟨u,_,hu,_,_⟩ := integral_adjugate h.2
  have hw : n+1 < 16 * #(unusual u) :=
    lt_of_not_ge fun h' => hs ⟨h.1.2,u,hu,h'⟩
  let S := Screened (n := n) (screenStart n)
  have hle : #(unusual u) ≤ #(privatePositions u) + #(positions Crowded A) + #(positions S A) := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    intro i hi
    have hf := ((fitsAt_large _ _).mp (unusual_large h.1 h.2 hu hi)).1
    have hh' : screenStart n + 2 ≤ roughStart (n+1) := by unfold screenStart; omega
    rcases unusual_cases hh' h.1 h.2 hu hi with hp|hc|he
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,(fitsAt_marked _ _ _).mpr ⟨hf,hc⟩⟩))
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,(fitsAt_marked _ _ _).mpr ⟨hf,he⟩⟩)
  change ¬n+1 ≤ 32 * #(positions S A) at ht
  by_cases hc : ManyCrowded A
  · exact Or.inr hc
  unfold ManyCrowded at hc
  exact Or.inl ⟨u,hu,by omega⟩

theorem many_screened_le (n : ℕ) :
    prob (ManyScreened (n := n)) ≤ 32 * ((1/2:ℝ)^(n+1) * screenAvg n) := by
  classical
  let T := Marked (Screened (n := n) (screenStart n))
  have h : (((n:ℝ)+1)/32) * prob (ManyScreened (n := n)) ≤ ∑ i : Fin (n+1), prob (FitsAt T i) := by
    apply prob_mul_le_sum
    intro A he
    have he' : n+1 ≤ Nat.card {i // FitsAt T i A} * 32 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,mul_comm]
      exact he
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<32)]
    exact_mod_cast he'
  simp_rw [prob_fitsAt] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  change _ ≤ 32 * ((1/2:ℝ)^(n+1) * avgCols T)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  linarith only [h]

theorem simple_le_hard :
    ∀ᶠ n : ℕ in atTop, simpleProb (n+1) ≤ hardProb n +
      (2*(9/20:ℝ)^(n+1) + 32*((1/2:ℝ)^(n+1)*screenAvg n)) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually mostly_smooth_eventual,
    (tendsto_add_atTop_nat 1).eventually (roughStart_large 1)] with n hn hr
  have h1 : prob (MostlySmooth (n := n+1)) ≤ 2*(9/20:ℝ)^(n+1) := by
    rw [two_mul]
    exact hn.trans (add_le_add le_rfl (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
  unfold hardProb
  refine le_trans ?_ ((prob_or_le _ _).trans (add_le_add le_rfl
    ((prob_or_le _ _).trans (add_le_add h1 (many_screened_le n)))))
  exact prob_mono fun _ => two_cases (by omega)

end Bernoulli
