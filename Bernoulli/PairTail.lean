module

public import Bernoulli.WindowLoss

/-!
# Uniform estimate for integral pairings under the random inverse

This bound applies simultaneously to all sets of ternary vectors,
including sets selected after observing the matrix.
-/

@[expose] public section

namespace Bernoulli.Parity

open Filter Matrix

variable {n l u : ℕ}

def PairFailure (u : ℕ) (A : Sample (Fin n)) : Prop :=
  ¬BitSingular A ∧ ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (x : J → Fin n → ℤ) (M : Matrix J J ℤ) (H : ℕ),
    Pairs x (bits A)⁻¹ M ∧ Function.Injective x ∧ (∀ j i, |x j i| ≤ ((1:ℕ):ℤ)) ∧
    (∀ i j, |M i j| ≤ (H:ℤ)) ∧ (H:ℝ) * ((2:ℝ)^u)^110 ≤ n ∧
    (n:ℝ) ≤ totalLog J * 2^u

theorem pair_tail (w : Window n l u) :
    prob (PairFailure (n := n) u) ≤ ((n:ℝ)+1)^2 * (1/2:ℝ)^(n*u) := by
  refine le_trans (prob_mono ?_) (isotropic_tail (Nat.two_pow_pos _)
    w.first_pos w.parameters w.digits_cost u)
  rintro A ⟨ha,J,hJ,hj,x,M,H,h,hi,hx,hp,hH,hj'⟩
  have hn : Fintype.card (Fin n) ≤ 2^l := (Fintype.card_fin _).le.trans w.hi.le
  have hs : selectionLoss (Fintype.card (Fin n)) 1 H (5*u) (5*u) < totalLog J := by
    rw [Fintype.card_fin]
    exact w.loss_lt hH hj'
  obtain ⟨L,hl,hg,_,hr,hh⟩ := many_pairings (5*u) (5*u) h hi hx hp hn hs
  rw [Fintype.card_fin] at hr hh
  obtain ⟨t,_,he,ho,ht⟩ := w.record hg (w.retained hH hj' hr) hh
  exact ⟨ha,L,t,hl.nearly t,he,ho,ht⟩

theorem pair_tail_eventually {D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let u := D * digits (digits n)
    prob (PairFailure (n := n) u) ≤ ((n:ℝ)+1)^2 * (1/2:ℝ)^(n*u) := by
  filter_upwards [window_eventual hD] with n hw
  exact pair_tail hw

end Bernoulli.Parity
