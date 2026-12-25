module

public import Bernoulli.Orthogonality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fourier transform of a lazy signed column

A pair consisting of a uniform label and a bit gives a signed step
when the label is zero. The average character of an independent column
is the product of the individual multipliers.
-/

@[expose] public section

namespace Bernoulli

open ZMod Finset

variable {q d : ℕ} [NeZero q] [NeZero d] {ι : Type} [Fintype ι]

abbrev Coin (d : ℕ) := Fin d × Bool

def lazyStep (u : Coin d) : ZMod q :=
  if u.1 = 0 then (if u.2 then 1 else -1) else 0

def lazyColumn (u : ι → Coin d) : ι → ZMod q :=
  fun i => lazyStep (u i)

theorem char_neg_conj (x : ZMod q) :
    stdAddChar (-x) = starRingEnd ℂ (stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv]
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,char_norm,one_pow,Complex.ofReal_one]

theorem step_transform (x : ZMod q) :
    cmean (fun u : Coin d => stdAddChar (x * lazyStep u)) =
      (multiplier (1/(d:ℝ)) x : ℂ) := by
  let R : ℂ := ((stdAddChar x).re : ℂ)
  let f := fun i : Fin d => ∑ b : Bool, stdAddChar (x * lazyStep (i,b))
  have he (i : Fin d) : f i = 2 + if i = 0 then 2*R - 2 else 0 := by
    by_cases hi : i = 0
    · simp [f,lazyStep,hi,char_neg_conj,R,Complex.add_conj]
    · simp [f,lazyStep,hi,one_add_one_eq_two]
  have hsum : ∑ i, f i = (d:ℂ) * 2 + (2 * R - 2) := by
    simp_rw [he]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [cmean,Fintype.sum_prod_type,hsum]
  simp only [Coin,Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,multiplier,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,R]
  field_simp
  ring

variable [DecidableEq ι]

theorem column_transform (y : ι → ZMod q) :
    cmean (fun u : ι → Coin d => stdAddChar (∑ i, y i * lazyStep (u i))) =
      ((∏ i, multiplier (1/(d:ℝ)) (y i) : ℝ) : ℂ) := by
  simp_rw [char_sum]
  rw [cmean_pi (fun i u => stdAddChar (y i * lazyStep u))]
  simp only [step_transform,Complex.ofReal_prod]

variable [Fact q.Prime]

/-- Probability that the lazy column lies in a given subspace. -/
noncomputable def lazyProb (d : ℕ) [NeZero d] (V : Submodule (ZMod q) (ι → ZMod q)) : ℝ :=
  prob (fun u : ι → Coin d => lazyColumn u ∈ V)

theorem lazyProb_formula {k : ℕ} {V : Submodule (ZMod q) (ι → ZMod q)}
    (Q : QuotientChart V k) :
    lazyProb d V = mean (fun v => ∏ i, multiplier (1/(d:ℝ)) (Q.dual v i)) := by
  rw [lazyProb,prob_eq_mean]
  have he (u : ι → Coin d) :
      ind (lazyColumn u ∈ V) =
        mean (fun v => (stdAddChar (v ⬝ᵥ Q.form (lazyColumn u))).re) := by
    rw [Q.mem_iff,vector_char_mean_re]
  simp_rw [he]
  rw [mean_comm (fun u v => (stdAddChar (v ⬝ᵥ Q.form (lazyColumn u))).re)]
  congr 1
  funext v
  simp_rw [Q.dual_dot,lazyColumn]
  rw [← cmean_re (fun u : ι → Coin d => stdAddChar (∑ i, Q.dual v i * lazyStep (u i))),
    column_transform,Complex.ofReal_re]

theorem lazyProb_mono (V : Submodule (ZMod q) (ι → ZMod q)) : lazyProb 4 V ≤ lazyProb 64 V := by
  obtain ⟨Q⟩ := chart_exists V
  rw [lazyProb_formula Q,lazyProb_formula Q]
  norm_num
  exact mean_mono fun _ => prod_le_prod₀ (fun _ _ => (fast_range _).1) (fun _ _ => fast_le_slow _)

theorem lazyProb_compare {m : ℕ} (h : FieldRange q m)
    (V : Submodule (ZMod q) (ι → ZMod q)) :
    lazyProb 4 V ≤ (1000/1001:ℝ)^codim V * lazyProb 64 V + (1/2:ℝ)^(2*m*codim V) := by
  obtain ⟨Q⟩ := chart_exists V
  rw [lazyProb_formula Q,lazyProb_formula Q]
  simpa only [fast,slow,Nat.cast_ofNat] using
    mean_fourier_comparison (Fact.out : q.Prime) h Q.dual Q.dual_add Q.pos Q.dual_pos

end Bernoulli
