module

public import Bernoulli.ChangePivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verifying both reverse-column conditions inside a clique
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
variable {Z W' : Vec n} {i' j' : Idx n}

theorem Budget.square (hk : Budget n K) :
    2*((n:ℝ)+1)^104 ≤ (Reverse.radius n:ℝ)^2 := by
  rw [Reverse.radius,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← pow_mul]
  exact hk.grow _ _ (by decide)

theorem Clique.kept (h : Clique X K S F) (hs : Sound X) (hp : P ∈ F) :
    (retained X P).det ≠ 0 :=
  (h.node _ hp).toValid.kept hs (h.normal hp)

theorem Clique.first_close (h : Clique X K S F) (hs : Sound X) (hk : Budget n K)
    (hp : P ∈ F) (hq : Q ∈ F) :
    CloseSelf n (intBits X.D) (retained X P) (note X P Q) := by
  let H := fun R (hr : R ∈ F) => (h.node _ hr).toValid
  change |pair (retained X P) (note X P Q) (note X P Q) -
    pair (intBits X.D) (intCol Q.x) (intCol Q.x)| ≤ _
  rw [hs.first_pair (H _ hp) (H _ hq) (H _ hq) (h.kept hs hp),← base_pair,add_sub_cancel_left]
  exact (h.correction hk hp hq).trans ((le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 2)).trans hk.square)

theorem Clique.singular_choice (h : Clique X K S F) (hs : Sound X) (hk : Budget n K)
    (hp : P ∈ F) (hq : Q ∈ F) (hd : (table X P Q).det = 0) :
    FirstChoice X.D (retained X P) (label X P Q) Q.x := by
  refine ⟨(h.node _ hq).short.trans hk.short,h.first_close hs hk hp hq,?_⟩
  change Whole (pair (retained X P) (note X P Q) (note X P Q))
  rw [second_zero (h.kept hs hp) hd]
  exact bit_whole _

theorem Clique.full_choice (h : Clique X K S F) (hs : Sound X) (hk : Budget n K)
    (hp : P ∈ F) (hq : Q ∈ F) (hr : R ∈ F) (hi : (table X P Q).det ≠ 0) :
    SecondChoice X.D (retained X P) (table X P Q) (label X P R) (label X Q R) R.x := by
  let H := fun W (hw : W ∈ F) => (h.node _ hw).toValid
  have he := hs.pair_record (H _ hp) (H _ hq) (H _ hr) (H _ hr) hi
  refine ⟨(h.node _ hr).short.trans hk.short,h.first_close hs hk hp hr,?_,?_⟩
  · change |pair (table X P Q) (record X P Q R) (record X P Q R) -
      pair (retained X P) (note X P R) (note X P R)| ≤ _
    rw [he,hs.first_pair (H _ hp) (H _ hr) (H _ hr) (h.kept hs hp),← sub_sub]
    refine (abs_sub _ _).trans ((add_le_add (h.rem_bound hk hr hr)
      (h.correction hk hp hr)).trans ?_)
    rw [← two_mul]
    exact hk.square
  change Whole (pair (table X P Q) (record X P Q R) (record X P Q R))
  rw [he,link,(H _ hr).self]
  exact bit_whole _

end Bernoulli.Plane
