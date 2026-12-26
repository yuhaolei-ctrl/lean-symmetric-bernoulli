module

public import Bernoulli.PairDiameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From integral mixed differences to a subexponential count

The values of the mixed differences need not be bounded a priori.
The cluster argument supplies the required bound from shortness.
-/

@[expose] public section

namespace Bernoulli

open Matrix Parity

def Whole (t : ℝ) := ∃ k : ℤ, (k:ℝ) = t

def IntegralDifferences {I J : Type} [Fintype I] [DecidableEq I]
    (B : Sample I) (x : J → I → Bool) : Prop :=
  ∀ i j k, Whole ((colVec (x i) - colVec (x k)) ⬝ᵥ (solveCol B (x j) - solveCol B (x k)))

namespace Bulk

variable {n l u : ℕ} {J : Type} [Finite J] [Nonempty J] {x : J → Fin n → Bool}
  {B : Sample (Fin n)}

def GeometryFailure (l u : ℕ) {n : ℕ} (B : Sample (Fin n)) : Prop :=
  SpectralFailure l u B ∨ PairFailure u B

theorem geometry_tail (w : Window n l u) :
    prob (GeometryFailure (n := n) l u) ≤ (1+((n:ℝ)+1)^2) * (1/2:ℝ)^(n*u) := by
  rw [add_mul,one_mul]
  exact (prob_or_le _ _).trans (add_le_add (spectral_tail w) (pair_tail w))

theorem cluster_bound (w : Window n l u) (hB : ¬BitSingular B)
    (hg : ¬GeometryFailure l u B) (hi : Function.Injective x)
    (hx : ∀ i, Within B (x i)) (hm : IntegralDifferences B x) :
    totalLog J * 2^u < 2 * n := by
  classical
  by_contra! h
  have hn : 0 < n := (Nat.two_pow_pos _).trans_le w.large
  obtain ⟨S,hS,hl,hc⟩ := inverse_cluster hn hB
    (show ¬ManySmall (cutoff u) (21 * width l u) B from fun e => hg (.inl e)) (cutoff_le w) hx
  let _ : Fintype S := Fintype.ofFinite S
  let a : S := hS.to_subtype.some
  let z := fun i : S => intCol (x i) - intCol (x a)
  choose M hM using fun i j : S => hm i j a
  have hs : (n:ℝ) ≤ totalLog S * 2^u := by
    change (n:ℝ) ≤ sizeLog S * 2^u
    linarith only [cluster_cost w,h,mul_le_mul_of_nonneg_right hl (show 0 ≤ (2:ℝ)^u by positivity)]
  apply hg
  right
  refine ⟨hB,S,inferInstance,⟨a⟩,z,Matrix.of M,cap n u,?_,?_,?_,?_,cap_le n u,hs⟩
  · intro i j
    unfold z
    rw [realVec_sub,realVec_sub,real_intCol,real_intCol,real_intCol,mulVec_sub]
    exact hM i j
  · intro i j he
    exact Subtype.ext (hi (intCol_inj (sub_left_inj.mp he)))
  · exact fun i t => intCol_sub (x i) (x a) t
  · exact fun i j => pair_cap w (hM i j) (hc j j.property a a.property)

end Bulk

end Bernoulli
