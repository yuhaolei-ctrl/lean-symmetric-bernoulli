module

public import Bernoulli.SourceScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An admissible singular extension determines a point with integral image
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
variable {γ : Gauge X} {α β ε δ : ℝ} {M : ℕ}
variable {ζ : ℤ × ℤ}
variable {b₀ : Bool}
variable {r s : Trip n} {B : Label} {w : Base (Fin n)} {Zs : Finset (Trip n)}
open Bernoulli.Profile
variable {L₀ : Form n} {T₀ : MapR n} {a₁ a₂ : Idx n → ℤ}
variable {d₀ : ℕ}
variable {o : Source n} {Z : Finset (Source n)}
variable {w₁ w₂ : Unit ⊕ Idx n → Bool}

abbrev Row (n : ℕ) := Unit ⊕ Idx n → Bool

noncomputable def candidate (A : Sample (Idx n)) (w : Row n) : Point n :=
  ⟨solveCol A (cross w),fun i => w (inr (ordinary i)),w (inl ())⟩

structure Modest (A : Sample (Idx n)) (K : ℝ) (P : Point n) : Prop where
  short : energy (solveCol (baseData A).1 P.x) ≤ K*n
  lower : magnitude A ≤ |residual A P P| * ((n:ℝ)+1)^100
  weight : planeWeight P.z ^ 2 ≤ K

structure Qualified (K : ℝ) (A : Sample (Idx n)) (w : Row n) : Prop where
  fits : Fits Fresh A w
  positive : 0 < magnitude A
  upper : magnitude A ≤ K*n
  first : Modest A K (first A)
  second : Modest A K (lastPoint A)
  extra : Modest A K (candidate A w)

theorem candidate_image (ha : ¬BitSingular A) (w : Row n) :
    over (intBits A) *ᵥ (candidate A w).z = colVec (cross w) := by
  rw [over_bits]
  exact solveCol_eq ha _

theorem candidate_self (h : Fits Fresh A w₁) :
    form (intBits A) (candidate A w₁).z (candidate A w₁).z = bit (candidate A w₁).b := by
  rw [form,candidate_image h.1,dotProduct_comm]
  exact ((bit_border_singular h.1).mp h.2.2).symm

theorem candidate_complete (h : Fits Fresh A w₁) :
    ∃ L, Complete (intBits A) L ∧ (candidate A w₁).z ∈ L := by
  refine contains_one (intBits_symmetric _) ?_ ⟨intCol (cross w₁),?_⟩
  · rw [candidate_self h]
    exact bit_whole _
  rw [candidate_image h.1,real_intCol]

theorem candidate_valid (h : Fits Fresh A w₁) (hm : (candidate A w₁).z ∈ L) :
    Valid (original A L) (candidate A w₁) := by
  have he := candidate_image h.1 w₁
  refine ⟨hm,fun i => congrFun he (ordinary i),candidate_self h,?_,?_⟩
  · intro hz
    rw [hz,mulVec_zero] at he
    exact h.2.1.1 (funext fun i => bit_injective (congrFun he.symm i))
  intro j hj
  rw [hj,over_bits,axis,mulVec_single_one] at he
  exact h.2.1.2 (ordinary j) (funext fun i => bit_injective (congrFun he.symm i))

theorem candidate_inj (ha : ¬BitSingular A) : Function.Injective (candidate A) := by
  intro w₁ w₂ he
  have hh : cross w₁ = cross w₂ := by
    have hh := (candidate_image ha w₁).symm.trans (he.symm ▸ candidate_image ha w₂)
    exact funext fun i => bit_injective (congrFun hh i)
  have hb : w₁ (inl ()) = w₂ (inl ()) := congrArg Point.b he
  exact (pack_cross w₁).symm.trans (by rw [hh,hb,pack_cross])

end Bernoulli.Plane
