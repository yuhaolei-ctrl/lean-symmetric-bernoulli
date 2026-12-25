module

public import Bernoulli.GiantMiss
import Mathlib.Tactic.Positivity

/-!
# Dropping corank at every prime above a common threshold
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum

variable {ι : Type} [Fintype ι] {q k r n Q : ℕ}

noncomputable def primeDefect (hp : q.Prime) (A : Sample ι) : ℕ := by
  letI : Fact q.Prime := ⟨hp⟩
  exact defect (binary (ZMod q) A)

/-- Some prime larger than Q has corank strictly greater than r. -/
def GiantDefect (Q r : ℕ) (A : Sample ι) : Prop :=
  ∃ (q : ℕ) (hp : q.Prime), Q < q ∧ r < primeDefect hp A

theorem giant_relabel {κ : Type} [Fintype κ] (e : κ ≃ ι) (A : Sample ι) :
    GiantDefect Q r (relabel e A) ↔ GiantDefect Q r A := by
  unfold GiantDefect
  refine exists_congr fun p => exists_congr fun hp => and_congr_right fun _ => ?_
  have : Fact p.Prime := ⟨hp⟩
  change r < defect ((binary (ZMod p) A).submatrix e e) ↔ r < defect (binary (ZMod p) A)
  rw [defect_relabel]

omit [Fintype ι] in
theorem binary_border {K : Type} [Ring K] (B : Sample ι) (x : ι → Bool) (b : Bool) :
    binary K (border B (pack b x)) = augment (binary K B) (wordVec K x) (pick 1 b) := by
  ext i j
  rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;> rfl

variable [DecidableEq ι]

theorem giant_step_point {B : Sample ι} {x : ι → Bool} {b : Bool}
    (hr : 1 ≤ r) (h : GiantDefect Q r (border B (pack b x))) :
    GiantDefect Q (r+1) B ∨ GiantMiss Q B x := by
  obtain ⟨p,hp,hp',hd⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  let D := binary (ZMod p) B
  change r < defect (binary (ZMod p) (border B (pack b x))) at hd
  rw [binary_border] at hd
  have hu := defect_augment_le D (wordVec (ZMod p) x) (pick 1 b)
  change r < defect (augment D _ _) at hd
  by_cases he : r+1 < defect D
  · exact Or.inl ⟨p,hp,hp',he⟩
  have hl : 0 < defect D := by omega
  refine Or.inr ⟨p,hp',hp,defect_pos.mp hl,?_⟩
  intro v hv
  by_contra hn
  have hx := augment_drop (binary_transpose B) hv hn (pick 1 b)
  exact (not_lt_of_ge ((le_of_not_gt he).trans hd)) hx

theorem giant_miss_total (hQ : (n+1)^(4*k) ≤ Q) :
    prob (fun p : Sample (Fin n) × (Fin n → Bool) => GiantMiss Q p.1 p.2) ≤
      prob (BitSingular (ι := Fin n)) + (n:ℝ)^2 * (1/2:ℝ)^k := by
  rw [prob_prod (GiantMiss Q),prob_eq_mean,
    ← mean_const (Ω := Sample (Fin n)) ((n:ℝ)^2 * (1/2:ℝ)^k),← mean_add]
  exact mean_mono (giant_miss_bound hQ)

theorem prob_border (P : Sample (Unit ⊕ ι) → Prop) :
    prob P = mean fun b => prob fun p : Sample ι × (ι → Bool) => P (border p.1 (pack b p.2)) := by
  rw [← prob_prod (fun b (p : Sample ι × (ι → Bool)) => P (border p.1 (pack b p.2)))]
  apply prob_equiv (exposeBorder ι)
  intro A
  change P A ↔ P (border (core A) (pack (headRow A (inl ())) (cross (headRow A))))
  rw [pack_cross,headRow,border_core]

theorem giant_step (hQ : (n+1)^(4*k) ≤ Q) (hr : 1 ≤ r) :
    prob (GiantDefect Q r (ι := Fin (n+1))) ≤ prob (GiantDefect Q (r+1) (ι := Fin n)) +
      (prob (BitSingular (ι := Fin n)) + (n:ℝ)^2 * (1/2:ℝ)^k) := by
  have he : prob (GiantDefect Q r (ι := Fin (n+1))) =
      prob (GiantDefect Q r (ι := Unit ⊕ Fin n)) :=
    prob_equiv (relabel (firstEquiv n)) fun _ => (giant_relabel _ _).symm
  rw [he,prob_border]
  refine (mean_mono (g := fun _ => prob (GiantDefect Q (r+1) (ι := Fin n)) +
    (prob (BitSingular (ι := Fin n)) + (n:ℝ)^2 * (1/2:ℝ)^k)) ?_).trans (mean_const _).le
  intro b
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add (prob_fst (GiantDefect Q (r+1) (ι := Fin n))).le (giant_miss_total hQ)))
  exact prob_mono fun _ h => giant_step_point hr h

end Bernoulli
