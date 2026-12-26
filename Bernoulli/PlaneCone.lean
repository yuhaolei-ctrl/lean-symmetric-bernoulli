module

public import Bernoulli.PlaneGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The indefinite plane in null coordinates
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
variable {U V' : MapR n}

theorem indefinite_gauge {a b : Point n → ℝ}
    (h : ∀ P Q, Valid X P → Valid X Q → |remnant X P Q| = |a P * a Q - b P * b Q|) :
    Nonempty (Gauge X) := by
  let f := fun P => a P + b P
  let g := fun P => a P - b P
  have he (P) (hp : Valid X P) : |remnant X P P| = |f P| * |g P| := by
    rw [h P P hp hp,← abs_mul]
    unfold f g
    ring_nf
  have hh (P Q) (hp : Valid X P) (hq : Valid X Q) :
      |remnant X P Q| = |(f P * g Q + f Q * g P)/2| := by
    rw [h P Q hp hq]
    unfold f g
    ring_nf
  refine ⟨fun P => |f P|,fun P => |g P|,fun _ => abs_nonneg _,fun _ => abs_nonneg _,
    fun hp => (he _ hp).le,?_,?_⟩
  · intro P Q hp hq
    rw [hh _ _ hp hq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hu := abs_add_le (f P * g Q) (f Q * g P)
    rw [abs_mul,abs_mul] at hu
    linarith only [hu,abs_nonneg (f P * g Q + f Q * g P)]
  intro P Q s hp hq h1 h2 h3
  have hs := (abs_nonneg _).trans h1
  rw [he _ hp] at h1
  rw [he _ hq] at h2
  rw [hh _ _ hp hq] at h3
  rw [← abs_mul]
  refine hyperbolic_cross hs h3 ?_
  simp only [abs_mul]
  refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) hs)
  exact le_of_eq (by ring)

theorem Regular.gauge (h : Regular X E G) : Nonempty (Gauge X) := by
  obtain ⟨a,b,s,t,hs,ht,hf⟩ := h.factor
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact definite_gauge (a := a) (b := b) (fun P Q hp hq => by rw [hf P Q hp hq,one_mul,one_mul])
  · exact indefinite_gauge (a := a) (b := b) (fun P Q hp hq => by
      rw [hf P Q hp hq,one_mul,neg_one_mul,sub_eq_add_neg])
  · exact indefinite_gauge (a := b) (b := a) (fun P Q hp hq => by
      rw [hf P Q hp hq,neg_one_mul,one_mul,add_comm,sub_eq_add_neg])
  exact definite_gauge (a := a) (b := b) (fun P Q hp hq => by
    rw [hf P Q hp hq,neg_one_mul,neg_one_mul,← neg_add,abs_neg])

end Bernoulli.Plane
