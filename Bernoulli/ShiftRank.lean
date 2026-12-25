module

public import Bernoulli.FieldStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank of a shifted symmetric zero-one matrix

Begin at a core of order n, then expose l borders. Unless a bad step
occurs, the final corank is at most max(n-l,0). No conditioning on
the success of previous steps is needed.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset Filter

variable {q m k n l r : ℕ} [Fact q.Prime]

theorem defect_path (h : FieldRange q m) (hn : 2 * seedSize m ≤ n / 128)
    (hk : 4*k ≤ m) (hr : n ≤ r+l)
    (T : Matrix (Fin (n+l)) (Fin (n+l)) (ZMod q)) (hs : Tᵀ = T) :
    defectProb T r ≤ l * (5 * (1/2:ℝ)^k) := by
  induction l generalizing r with
  | zero =>
    have he : defectProb T r = 0 := by
      apply prob_of_empty
      intro A ha
      have hl := defect_le (binary (ZMod q) A + T)
      rw [Fintype.card_fin] at hl
      exact (not_lt.mpr (hl.trans (by omega : n + 0 ≤ r))) ha
    rw [he,Nat.cast_zero,zero_mul]
  | succ l ih =>
    let e := firstEquiv (n+l)
    have hn' : 2 * seedSize m ≤ Fintype.card (Fin (n+l)) / 128 := by
      rw [Fintype.card_fin]; omega
    have hs' := submatrix_symm hs e
    rw [defectProb_relabel e]
    refine (defect_step h hn' hk _ hs' r).trans ?_
    have hl := ih (r := r+1) (by omega) (unborder (T.submatrix e e))
      (submatrix_symm hs' Sum.inr)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hl le_rfl

theorem shifted_singular_mod (h : FieldRange q m) (hn : 2 * seedSize m ≤ (n/2) / 128)
    (hk : 4*k ≤ m) (T : Matrix (Fin n) (Fin n) (ZMod q)) (hs : Tᵀ = T) :
    prob (fun A => (binary (ZMod q) A + T).det = 0) ≤ n * (5 * (1/2:ℝ)^k) := by
  suffices ∀ a b : ℕ, a+b = n → a ≤ b → 2 * seedSize m ≤ a / 128 →
      ∀ D : Matrix (Fin (a+b)) (Fin (a+b)) (ZMod q), Dᵀ = D →
      prob (fun A => (binary (ZMod q) A + D).det = 0) ≤ n * (5 * (1/2:ℝ)^k) by
    have e := this (n/2) (n-n/2) (by omega) (by omega) hn
    rw [show n/2 + (n-n/2) = n by omega] at e
    exact e T hs
  intro a b hab hle ha D hd
  have hl := defect_path (l := b) (r := 0) h ha hk (by omega) D hd
  refine le_trans ?_ (hl.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show b ≤ n by omega)) (by positivity)))
  exact prob_mono fun _ he => defect_pos.mpr he

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cast_binary {q : ℕ} [NeZero q] (A : Sample ι) :
    (Int.castRingHom (ZMod q)).mapMatrix (intBits A) = binary (ZMod q) A := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,
    intBits,Matrix.of_apply,binary_apply]
  cases A s(i,j) <;> simp

theorem shifted_singular_int (h : FieldRange q m) (hn : 2 * seedSize m ≤ (n/2) / 128)
    (hk : 4*k ≤ m) (T : Matrix (Fin n) (Fin n) ℤ) (hs : Tᵀ = T) :
    prob (fun A => (intBits A + T).det = 0) ≤ n * (5 * (1/2:ℝ)^k) := by
  let f := Int.castRingHom (ZMod q)
  have hsym : (f.mapMatrix T)ᵀ = f.mapMatrix T := by
    change f.mapMatrix Tᵀ = _
    rw [hs]
  refine le_trans ?_ (shifted_singular_mod h hn hk _ hsym)
  apply prob_mono
  intro A he
  rw [← cast_binary,← map_add,← RingHom.map_det,he,map_zero]

theorem seed_linear_ok {a : ℕ} (ha : 0 < linearBits a) : 2 * seedSize (linearBits a) ≤ a / 128 := by
  unfold seedSize batch linearBits at *
  omega

/-- A concrete exponential estimate with no bound on the size of the shift. -/
theorem shifted_singular_finite (hn : 137438953472 ≤ n)
    (T : Matrix (Fin n) (Fin n) ℤ) (hs : Tᵀ = T) :
    prob (fun A => (intBits A + T).det = 0) ≤ n * (5 * (1/2:ℝ)^(n/549755813888)) := by
  have hm : 0 < linearBits (n/2) := by unfold linearBits; omega
  obtain ⟨p,hp,hf,_⟩ := field_exists hm
  have : Fact p.Prime := ⟨hp⟩
  have hk : 4 * (n/549755813888) ≤ linearBits (n/2) := by unfold linearBits; omega
  exact shifted_singular_int hf (seed_linear_ok hm) hk T hs

theorem sign_singular_finite (hn : 137438953472 ≤ n) :
    p (n+1) ≤ n * (5 * (1/2:ℝ)^(n/549755813888)) := by
  rw [singular_bit_prob]
  refine le_trans ?_ (shifted_singular_finite hn 0 (by simp))
  apply prob_mono
  intro A he
  rw [add_zero,← Int.cast_eq_zero (α := ℝ),cast_det]
  exact he

end Bernoulli
