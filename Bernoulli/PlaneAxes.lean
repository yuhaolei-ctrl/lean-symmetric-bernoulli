module

public import Bernoulli.PlaneRanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two distinguished units and their ordinary columns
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

def original (A : Sample (Idx n)) (L : Set (Vec n)) : Scene n :=
  ⟨(baseData A).1,intBits A,L⟩

def first (A : Sample (Idx n)) := west (baseData A).2.1 (selfL A)
def lastPoint (A : Sample (Idx n)) := east (baseData A).2.2 (selfR A)

theorem original_sound (h : Pass H l u v A) (hl : Complete (intBits A) L) :
    Sound (original A L) :=
  ⟨h.core_inv,intBits_symmetric A,int_det_ne h.inv,fun _ _ => rfl,hl⟩

theorem axis_std (i : Idx n) : realVec (Pi.single i (1:ℤ)) = axis i := by
  funext j
  simp [realVec,axis,Pi.single_apply]

theorem Sound.axis_mem (h : Sound X) (i : Idx n) : axis i ∈ X.L := by
  rw [← axis_std]
  exact h.complete.std _

theorem axis_apply (i : Idx n) (j : Idx n) : (over C *ᵥ axis i) j = (C j i:ℝ) := by
  rw [axis,mulVec_single_one]
  rfl

theorem form_axis (i : Idx n) (z : Vec n) :
    form C (axis i) z = (over C *ᵥ z) i := single_one_dotProduct _ _

theorem form_units (i j : Idx n) : form C (axis i) (axis j) = (C i j:ℝ) := by
  rw [form_axis,axis_apply]

theorem axis_nonzero (i : Idx n) : axis i ≠ 0 := by
  intro h
  simpa [axis] using congrFun h i

theorem axis_injective : Function.Injective (axis (n := n)) := by
  intro i j h
  by_contra hn
  simpa [axis,Pi.single_apply,hn,Ne.symm hn] using congrFun h i

theorem ordinary_first (A : Sample (Idx n)) (i : Fin n) :
    (over (intBits A) *ᵥ (first A).z) (ordinary i) = colVec (first A).x i := by
  change (over (intBits A) *ᵥ axis left) (ordinary i) = _
  rw [over_bits,axis,mulVec_single_one]
  exact bits_symm A _ _

theorem ordinary_last (A : Sample (Idx n)) (i : Fin n) :
    (over (intBits A) *ᵥ (lastPoint A).z) (ordinary i) = colVec (lastPoint A).x i := by
  change (over (intBits A) *ᵥ axis right) (ordinary i) = _
  rw [over_bits,axis,mulVec_single_one]
  exact bits_symm A _ _

theorem bit_axis (A : Sample (Idx n)) (i : Idx n) :
    form (intBits A) (axis i) (axis i) = bit (A s(i,i)) := by
  rw [form_axis,over_bits,axis,mulVec_single_one]
  rfl

theorem first_valid (h : Sound (original A L)) : Valid (original A L) (first A) :=
  ⟨h.axis_mem _,ordinary_first A,bit_axis A _,axis_nonzero _,
    fun _ he => by cases axis_injective he⟩

theorem last_valid (h : Sound (original A L)) : Valid (original A L) (lastPoint A) :=
  ⟨h.axis_mem _,ordinary_last A,bit_axis A _,axis_nonzero _,
    fun _ he => by cases axis_injective he⟩

theorem Valid.ext (hp : Valid X P) (hq : Valid X Q) (hz : P.z = Q.z) : P = Q := by
  refine Point.ext hz (funext fun i => bit_injective ?_) (bit_injective ?_)
  · change colVec P.x i = colVec Q.x i
    rw [← hp.column,← hq.column,hz]
  rw [← hp.self,← hq.self,hz]

end Bernoulli.Plane
