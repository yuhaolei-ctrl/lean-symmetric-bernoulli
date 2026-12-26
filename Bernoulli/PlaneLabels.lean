module

public import Bernoulli.PlaneScene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral pairings and their range
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}

noncomputable def label (X : Scene n) (P Q : Point n) : ℤ := ⌊link X P Q⌋
noncomputable def width (n : ℕ) (K : ℝ) := ⌊2*K^2*n⌋₊

theorem base_pair (D : Sample (Fin n)) (x y : Col n) :
    basePair D x y = pair (intBits D) (intCol x) (intCol y) := by
  rw [pair,over_bits,real_intCol,real_intCol]
  rfl

theorem base_symm (D : Sample (Fin n)) (x y : Col n) :
    basePair D x y = basePair D y x := by
  rw [base_pair,base_pair,pair_symm (intBits_symmetric D)]

theorem Sound.link_symm (h : Sound X) (P Q : Point n) : link X P Q = link X Q P :=
  form_symm h.symm _ _

theorem Sound.rem_symm (h : Sound X) (P Q : Point n) : remnant X P Q = remnant X Q P := by
  rw [remnant,remnant,h.link_symm,base_symm]

theorem Valid.cast_label (hp : Valid X P) (hq : Valid X Q) (h : Sound X) :
    (label X P Q:ℝ) = link X P Q := by
  have hl : Whole (link X P Q) := h.complete.integral _ hp.mem _ hq.mem
  obtain ⟨d,hd⟩ := hl
  rw [label,← hd,Int.floor_intCast]

theorem base_bound (hk : Budget n K) (hy : energy (solveCol D y) ≤ K*n) (x : Col n) :
    |basePair D x y| ≤ K^2*n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have he := Bulk.bit_energy x
  rw [Fintype.card_fin] at he
  refine (Bulk.dot_sq _ _).trans ((mul_le_mul he hy (energy_nonneg _) (by positivity)).trans ?_)
  have ht : K ≤ K^4 := le_self_pow₀ hk.one (by decide)
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (n:ℝ))]

theorem Clique.bound (h : Clique X K S F) (hk : Budget n K) (hp : P ∈ F) (hq : Q ∈ F) :
    |link X P Q| ≤ 2*K^2*n := by
  have ht := (h.close _ hp _ hq).trans (mul_le_mul_of_nonneg_left h.upper hk.pos.le)
  have he := base_bound hk (h.node _ hq).short P.x
  have hh := abs_add_le (remnant X P Q) (basePair X.D P.x Q.x)
  rw [remnant,sub_add_cancel] at hh
  unfold remnant at ht
  linarith only [ht,he,hh]

theorem Clique.code (h : Clique X K S F) (hs : Sound X) (hk : Budget n K)
    (hp : P ∈ F) (hq : Q ∈ F) : label X P Q ∈ box (width n K) := by
  have hh : (label X P Q:ℝ) = link X P Q :=
    (h.node _ hp).toValid.cast_label (h.node _ hq).toValid hs
  rw [mem_box,← Int.natCast_natAbs,Int.ofNat_le]
  apply Nat.le_floor
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,hh]
  exact h.bound hk hp hq

end Bernoulli.Plane
