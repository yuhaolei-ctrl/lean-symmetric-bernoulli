module

public import Bernoulli.PlaneStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All visible columns remain distinct under any choice of the new units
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

theorem shell_ordinary (D : Sample (Fin n)) (x y : Col n) (i : Fin n) :
    visible (shell D x y) (ordinary i) = oldCol D i := by
  rw [shell_col]
  funext j
  exact congrArg D Sym2.eq_swap

theorem old_ne (hd : ¬BitSingular D) (i : Fin n) :
    oldCol D i ≠ (fun _ => false) := by
  intro he
  have hh := solveCol_old hd i
  rw [he,solveCol,show colVec (fun _ : Fin n => false) = 0 from rfl,mulVec_zero] at hh
  simpa using congrFun hh i

theorem old_injective (hd : ¬BitSingular D) : Function.Injective (oldCol D) := by
  intro i j he
  have hh := solveCol_old hd i
  rw [he,solveCol_old hd] at hh
  by_contra hn
  simpa [Pi.single_apply,hn,Ne.symm hn] using congrFun hh i

theorem distinct_of (hd : ¬BitSingular D) (hx : Fresh D x) (hy : Fresh D y) (hxy : x ≠ y) :
    Distinct (shell D x y) := by
  have hl := shell_left D x y
  have hr := shell_right D x y
  have ho := shell_ordinary D x y
  constructor
  · rintro (_|(_|i))
    · exact hr ▸ hy.1
    · exact hl ▸ hx.1
    exact (ho i) ▸ old_ne hd i
  rintro (_|(_|i)) (_|(_|j)) he
  · rfl
  · exact False.elim (hxy ((hl.symm.trans he.symm).trans hr))
  · exact False.elim (hy.2 j ((hr.symm.trans he).trans (ho j)))
  · exact False.elim (hxy ((hl.symm.trans he).trans hr))
  · rfl
  · exact False.elim (hx.2 j ((hl.symm.trans he).trans (ho j)))
  · exact False.elim (hy.2 i ((hr.symm.trans he.symm).trans (ho i)))
  · exact False.elim (hx.2 i ((hl.symm.trans he.symm).trans (ho i)))
  exact congrArg ordinary (old_injective hd (((ho i).symm.trans he).trans (ho j)))

theorem Start.distinct (h : Start A L K S F) (ha : Pass H l u v A)
    (hp : P ∈ F) (hq : Q ∈ F) (hn : P ≠ Q) :
    Distinct (shell (baseData A).1 P.x Q.x) :=
  distinct_of h.sound.core (h.fresh ha hp) (h.fresh ha hq) (fun he => hn (h.unique ha hp hq he))

end Bernoulli.Plane
