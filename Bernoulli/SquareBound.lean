module

public import Bernoulli.SquareStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility of the determinant by a prime square
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Sum

variable {q m n k : ℕ}

theorem square_arith (hq : 65536 ≤ q) {x y : ℝ}
    (hx : x ≤ (1/((q:ℝ)-1))^1 + (1+5*(n:ℝ))*(1/2:ℝ)^k)
    (hy : y ≤ (1/((q:ℝ)-1))^2 + (1+5*(n:ℝ))*(1/2:ℝ)^k) :
    1 / ((q*q:ℕ):ℝ) + 4*(1/2:ℝ)^k + ((x / (q:ℝ) + 3*(1/2:ℝ)^k) + y) ≤
      3*(1/((q:ℝ)-1))^2 + (9+10*(n:ℝ))*(1/2:ℝ)^k := by
  have hl : 1 < (q:ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hp := sub_pos.mpr hl
  have h1 : 1/(q:ℝ) ≤ 1/((q:ℝ)-1) := one_div_le_one_div_of_le hp (by linarith)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1/((q:ℝ)-1) by positivity)
  have he : (1+5*(n:ℝ))*(1/2:ℝ)^k / q ≤ (1+5*(n:ℝ))*(1/2:ℝ)^k :=
    div_le_self (by positivity) hl.le
  have ht := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) q)
  rw [pow_one,add_div] at ht
  rw [Nat.cast_mul,← sq,← one_div_pow]
  rw [← div_eq_mul_one_div,← sq] at h3
  linarith only [h2,h3,he,ht,hy]

variable [Fact q.Prime]

theorem square_border (h : PairRange q q m m k (n/5))
    (T : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) (ZMod (q*q))) (hs : Tᵀ = T) :
    prob (fun A => (binary (ZMod (q*q)) A + T).det = 0) ≤
      3*(1/((q:ℝ)-1))^2 + (9+10*(n:ℝ))*(1/2:ℝ)^k := by
  let D := unborder T
  let t := fun i => T (inl ()) (inr i)
  let a := fun b => pick 1 b + T (inl ()) (inl ())
  let R := fun (b : Bool) (y : Sample (Fin n) × (Fin n → Bool)) =>
    (augment (binary (ZMod (q*q)) y.1 + D) (wordVec (ZMod (q*q)) y.2 + t) (a b)).det = 0
  have he : prob (fun A => (binary (ZMod (q*q)) A + T).det = 0) = mean (fun b => prob (R b)) := by
    rw [← prob_prod R]
    symm
    apply prob_equiv (exposeBorder (Fin n)).symm
    rintro ⟨b,A,x⟩
    change R b (A,x) ↔ (binary (ZMod (q*q)) (border A (pack b x)) + T).det = 0
    rw [binary_augment T hs]
  rw [he]
  have hd : Dᵀ = D := submatrix_symm hs inr
  let U := D.map (leftMod q q)
  have hu : Uᵀ = U := by
    change Dᵀ.map (leftMod q q) = D.map (leftMod q q)
    rw [hd]
  have hn : PairRange q q m m k (Fintype.card (Fin n)) := h.mono (by rw [Fintype.card_fin]; omega)
  have hh (b : Bool) := (square_final hn D hd t (a b)).trans
    (square_arith h.left.large (prime_tail h.left U hu 1) (prime_tail h.left U hu 2))
  exact (mean_mono hh).trans_eq (mean_const _)

theorem prime_square_mod (h : PairRange q q m m k (n/5))
    (T : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod (q*q))) (hs : Tᵀ = T) :
    prob (fun A => (binary (ZMod (q*q)) A + T).det = 0) ≤
      3*(1/((q:ℝ)-1))^2 + (9+10*(n:ℝ))*(1/2:ℝ)^k := by
  let e := firstEquiv n
  refine le_trans ?_ (square_border h _ (submatrix_symm hs e))
  apply le_of_eq
  apply prob_equiv (relabel e)
  intro A
  change _ ↔ ((binary (ZMod (q*q)) A + T).submatrix e e).det = 0
  rw [Matrix.det_submatrix_equiv_self]

theorem prime_square_divides (h : PairRange q q m m k (n/5))
    (T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hs : Tᵀ = T) :
    prob (fun A => (q:ℤ)^2 ∣ (intBits A + T).det) ≤
      3*(1/((q:ℝ)-1))^2 + (9+10*(n:ℝ))*(1/2:ℝ)^k := by
  let f := Int.castRingHom (ZMod (q*q))
  have ht : (f.mapMatrix T)ᵀ = f.mapMatrix T := by
    change f.mapMatrix Tᵀ = _
    rw [hs]
  refine le_trans ?_ (prime_square_mod h _ ht)
  apply prob_mono
  intro A ha
  rw [← cast_binary,← map_add,← RingHom.map_det,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul,← sq]
  exact ha

end Bernoulli
