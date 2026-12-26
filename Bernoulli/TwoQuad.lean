module

public import Bernoulli.TwoSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exclusion of fixed inverse quadratic coincidences on the special coordinates
-/

@[expose] public section

namespace Bernoulli.Exchange

open Finset

open Bernoulli.Frame Bernoulli.Reverse Matrix Sum Parity Real
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] {q m l n u : ℕ}
variable {A : Sample (Twice I)} {v : Twice I → K}
variable {w : Twice I → ℝ} {a b c d e : ℤ} {x y z : I → Bool} {B : Sample I}
variable {Ω : Type} [Fintype Ω]
variable {H H' : Columns n} {D : Sample (Fin n)} {r s t : Fin n → Bool} {δ : ℝ}
open Filter
set_option exponentiation.threshold 3000
variable {N : ℕ}

def QuadRate (N : ℕ) := ∀ y : Fin N → ℤ, y ≠ 0 → ∀ b : ℝ,
  prob (fun A => FixedQuad (realVec y) b (bits A)) ≤ (1/2:ℝ)^(N/4398046511104)

theorem quad_eventual : ∀ᶠ n : ℕ in atTop, QuadRate (n+2) :=
  (tendsto_add_atTop_nat 2).eventually fixed_quad_exp

theorem quad_fixed (h : QuadRate N) (e : Fin N ≃ I) (y : I → ℤ) (hy : y ≠ 0) (b : ℝ) :
    prob (fun A => FixedQuad (realVec y) b (bits A)) ≤ (1/2:ℝ)^(N/4398046511104) := by
  have hn : y ∘ e ≠ 0 := by
    intro he
    apply hy
    funext i
    simpa using congrFun he (e.symm i)
  refine le_trans ?_ (h _ hn b)
  apply le_of_eq
  refine prob_equiv (relabel e) fun A => ?_
  have he : realVec (y ∘ e) = realVec y ∘ e := rfl
  rw [FixedQuad,FixedQuad,he,bits_relabel,det_submatrix_equiv_self,inv_submatrix_equiv,
    submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    comp_equiv_dotProduct_comp_equiv]

def twiceEquiv (n : ℕ) : Twice (Fin n) ≃ Fin (n+2) :=
  (Equiv.sumCongr (Equiv.refl _) (firstEquiv n)).trans (firstEquiv (n+1))

def shock (z : ℤ × ℤ) : Twice I → ℤ := Reverse.attach z.1 (Reverse.attach z.2 0)

def Anomaly (n : ℕ) (A : Sample (Twice (Fin n))) :=
  ∃ a b c : ℤ, a ∈ bins (Reverse.radius n) ∧ b ∈ bins (Reverse.radius n) ∧
    c ∈ bins (Reverse.radius n) ∧ shock (I := Fin n) (a,b) ≠ 0 ∧
    FixedQuad (realVec (shock (a,b))) (c:ℝ) (bits A)

omit [DecidableEq I] in
theorem union_total (P : Ω → Prop) (G : I → Ω → Prop)
    (h : ∀ x, P x → ∃ i, G i x) (hg : ∀ i, prob (G i) ≤ δ) :
    prob P ≤ (Fintype.card I:ℝ)*δ := by
  rw [← card_univ]
  refine (prob_mono ?_).trans (prob_union_le univ G _ (fun i _ => hg i))
  intro x hx
  obtain ⟨i,hi⟩ := h x hx
  exact ⟨i,mem_univ _,hi⟩

theorem anomaly_price (h : QuadRate (n+2)) :
    prob (Anomaly n) ≤ Fintype.card (Stuff n) * (1/2:ℝ)^((n+2)/4398046511104) := by
  let E := fun w : Stuff n => shock (I := Fin n) (w.2.2.1.val,w.2.2.2.1.val)
  let G := fun (w : Stuff n) (A : Sample (Twice (Fin n))) =>
    E w ≠ 0 ∧ FixedQuad (realVec (E w)) (w.2.2.2.2.val:ℝ) (bits A)
  refine union_total _ G ?_ ?_
  · rintro A ⟨a,b,c,ha,hb,hc,he,hh⟩
    let w : Stuff n := (false,false,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩)
    exact ⟨w,he,hh⟩
  intro w
  by_cases hw : E w ≠ 0
  · exact (prob_mono fun _ he => he.2).trans
      (quad_fixed h (twiceEquiv n).symm (E w) hw _)
  rw [prob_of_empty (fun _ he => hw he.1)]
  positivity

end Bernoulli.Exchange
