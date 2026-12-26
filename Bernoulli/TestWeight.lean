module

public import Bernoulli.WeightedSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fourier support of repeated binary tests
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

abbrev Checks (n l : ℕ) := Fin (tested n) × Fin (repeats l)

noncomputable def seedSum (U : Parity.Grid (Fin n)) (a : Finset (Checks n l)) :=
  ∑ i ∈ a, rows U i.1

theorem seed_in (h : Frame U (rows U)) (a : Finset (Checks n l)) : seedSum U a ∈ U :=
  Submodule.sum_mem _ fun _ _ => h.1 _

theorem seed_bound (h : Frame U (rows U)) (a : Finset (Checks n l)) (j : Fin n) :
    |seedSum U a j| ≤ (err n l:ℤ) := by
  have he : #a ≤ n * repeats l := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  rw [seedSum,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h.2.1 i.1 j)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right (radius n) he

theorem seed_allowed (h : Frame U (rows U)) (a b : Finset (Checks n l)) :
    Allowed U l (seedSum U a - seedSum U b) := by
  refine ⟨U.sub_mem (seed_in h a) (seed_in h b),fun j => ?_⟩
  rw [Pi.sub_apply,Nat.cast_mul,Nat.cast_ofNat,two_mul]
  exact (abs_sub _ _).trans (add_le_add (seed_bound h _ _) (seed_bound h _ _))

noncomputable def phase (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ)
    (x : ZMod q) (i : Checks n l) := x * pairing v (rows U i.1)

noncomputable def weight (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ)
    (x : ZMod q) : ℝ := ‖fan univ (phase v U l x)‖^2

theorem weight_nonneg (v : Fin n → ZMod q) (U : Parity.Grid (Fin n)) (l : ℕ) (x : ZMod q) :
    0 ≤ weight v U l x := sq_nonneg _

theorem coeff_vanish (h : Frame U (rows U)) {t : ZMod q}
    (ht : ∀ b, Allowed U l b → t ≠ pairing v b) : coeff (weight v U l) t = 0 := by
  unfold coeff weight
  simp_rw [mul_comm _ (stdAddChar (_ * t))]
  rw [cross_series (fun x => stdAddChar (x*t)) _ (phase v U l)]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  have he (x) : stdAddChar (x*t) * stdAddChar
      ((∑ i ∈ a, phase v U l x i) - ∑ i ∈ b, phase v U l x i) =
      stdAddChar (x*(t - pairing v (seedSum U b - seedSum U a))) := by
    simp only [← AddChar.map_add_eq_mul,phase,← mul_sum,map_sub,seedSum,map_sum]
    congr 1
    ring
  simp_rw [he]
  rw [char_mean,ind_of_false (sub_ne_zero.mpr (ht _ (seed_allowed h _ _))),Complex.ofReal_zero]

theorem weight_apart (h : Frame U (rows U)) {S : Finset (Fin n)} {p : ℤ}
    (hs : Apart v U l p S) (z : Fin n → ZMod q) :
    mean (fun x => weight v U l x * ‖fan S (fun i => p • (x * v i) + z i)‖^2) =
      mean (weight v U l) / 2^#S :=
  weighted_fan _ S v z p fun a ha b hb hab =>
    coeff_vanish h fun c hc he => hab (hs a ha b hb c hc he)

end Bernoulli.Cube
