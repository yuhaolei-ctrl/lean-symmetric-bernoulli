module

public import Bernoulli.IndexDivisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating a bounded-prime component without factoring the discriminant
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

variable {m t h K P p : ℕ}

def Smooth (P h : ℕ) := ∀ p : ℕ, p.Prime → p ∣ h → p ≤ P

def Rough (P t : ℕ) := ∀ p : ℕ, p.Prime → p ≤ P → ¬p ∣ t

theorem split_primes (P : ℕ) (hm : 0 < m) :
    ∃ h t, m = h*t ∧ Smooth P h ∧ Rough P t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : Rough P m
    · exact ⟨1,m,(one_mul _).symm,fun p hp h => (hp.not_dvd_one h).elim,he⟩
    unfold Rough at he
    push Not at he
    obtain ⟨p,hp,hP,d,h⟩ := he
    subst m
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hl : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    obtain ⟨h,t,eq,hs,hr⟩ := ih d hl hd
    refine ⟨p*h,t,by rw [eq,mul_assoc],fun q hq hd => ?_,hr⟩
    rcases hq.dvd_mul.mp hd with h|h
    · exact (Nat.le_of_dvd hp.pos h).trans hP
    exact hs q hq h

theorem Rough.coprime (h : Rough P t) (hm : 0 < m) (hle : m ≤ P) :
    m.Coprime t := Nat.coprime_of_dvd (fun p hp hd =>
      h p hp ((Nat.le_of_dvd hm hd).trans hle))

theorem Rough.mul (h : Rough P m) (h' : Rough P t) : Rough P (m*t) := by
  intro p hp he hd
  exact (hp.dvd_mul.mp hd).elim (h p hp he) (h' p hp he)

theorem Smooth.crossing (hs : Smooth P m) (hm : 0 < m) (hk : 1 < K) (hle : K ≤ m) :
    ∃ d, d ∣ m ∧ K ≤ d ∧ d ≤ K*P := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd (ne_of_gt (hk.trans_le hle))
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have hl : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    by_cases hb : K ≤ d
    · obtain ⟨a,ha,hk,he⟩ := ih d hl (fun q hq h => hs q hq (h.trans (dvd_mul_left _ _))) hd hb
      exact ⟨a,ha.trans (dvd_mul_left _ _),hk,he⟩
    exact ⟨_,dvd_refl _,hle,by rw [mul_comm K]; exact Nat.mul_le_mul (hs p hp (dvd_mul_right _ _)) (not_le.mp hb).le⟩

end Bernoulli.Frame
