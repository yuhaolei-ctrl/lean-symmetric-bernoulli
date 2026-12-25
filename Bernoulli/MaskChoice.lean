module

public import Bernoulli.ThinMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two blocks of independent row tests
-/

@[expose] public section

namespace Bernoulli.Spectrum

open Finset ZMod Matrix

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]

theorem min_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ p, f p ≤ mean f := by
  obtain ⟨p,_,hp⟩ := exists_min_image univ f univ_nonempty
  exact ⟨p, (mean_const (Ω := Ω) _).symm.le.trans (mean_mono (fun i => hp i (mem_univ _)))⟩

variable {D : Type} [Fintype D] [DecidableEq D]

variable [DecidableEq I] {d : ℕ}

theorem choose_mask (v : I → D → ZMod q) (hd : 0 < d) :
    ∃ S : Finset I, 4*d* #S ≤ 5*Fintype.card I ∧
      ∀ a, atom (walk v S) a ≤ 5 * Z (space v) (1/(4*d)) := by
  let : NeZero d := ⟨hd.ne'⟩
  by_cases hi : 0 < Fintype.card I
  · let n := (Fintype.card I:ℝ)
    let t := Z (space v) (1/(4*d))
    have hn : 0 < n := Nat.cast_pos.mpr hi
    have ht : 0 < t := Z_pos _ _
    obtain ⟨p,hp⟩ := min_mean (fun p : I → Fin d =>
      (#(chosen p):ℝ) * (4*d*t) + n * factor (chosen p) v)
    rw [mean_add,mean_mul_const,mean_const_mul,chosen_size] at hp
    have hd' := Nat.cast_pos (α := ℝ) |>.mpr hd
    have hu : Fintype.card I / (d:ℝ) * (4*d*t) = 4*n*t := by
      unfold n
      field_simp
    rw [hu] at hp
    have hc := mul_le_mul_of_nonneg_left (chosen_mean (d := d) v) hn.le
    change n * _ ≤ n * t at hc
    refine ⟨chosen p,?_,fun a => (masked_atom v _ a).trans ?_⟩
    · have he : 4*(d:ℝ)* #(chosen p) ≤ 5*n := by
        apply le_of_mul_le_mul_right _ ht
        linarith only [hp,hc,mul_nonneg hn.le (factor_nonneg (chosen p) v)]
      unfold n at he
      exact_mod_cast he
    · change factor (chosen p) v ≤ 5*t
      apply le_of_mul_le_mul_left _ hn
      linarith only [hp,hc,show 0 ≤ (#(chosen p):ℝ)*(4*d*t) by positivity]
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    refine ⟨univ,by simp,fun a => ?_⟩
    have he : Z (space v) (1/(4*d)) = 1 := by simp [Z_mean,cost,mean_const]
    rw [he]
    exact (prob_le_one _).trans (by norm_num)

def Tested (v : I → D → ZMod q) (S : Finset I) (b : ℝ) :=
  ∀ a, atom (walk v S) a ≤ b

theorem two_tests (v : I → D → ZMod q) (hd : 16 ≤ d) :
    ∃ U J : Finset I, 4*d* #U ≤ 5*Fintype.card I ∧ 8* #J ≤ 5*Fintype.card I ∧
      Tested v U (5 * Z (space v) (1/(4*d))) ∧ Tested v J (5 * Z (space v) (1/8)) := by
  obtain ⟨U,hU,hu⟩ := choose_mask v (d := d) (by omega)
  obtain ⟨J,hJ,hj⟩ := choose_mask v (d := 2) (by omega)
  exact ⟨U,J,hU,hJ,hu,by norm_num at hj; exact hj⟩

end Bernoulli.Spectrum
