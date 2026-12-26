module

public import Bernoulli.SourceMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Points and pairwise bounds on a two-dimensional residual form
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000

abbrev Idx (n : ℕ) := Twice (Fin n)
abbrev Col (n : ℕ) := Fin n → Bool
abbrev Vec (n : ℕ) := Idx n → ℝ
abbrev Form (n : ℕ) := Mat (Idx n)

@[ext] structure Point (n : ℕ) where
  z : Vec n
  x : Col n
  b : Bool

structure Scene (n : ℕ) where
  D : Sample (Fin n)
  C : Form n
  L : Set (Vec n)

def axis (i : Idx n) : Vec n := Pi.single i 1

def west (x : Col n) (f : Bool) : Point n := ⟨axis left,x,f⟩
def east (x : Col n) (f : Bool) : Point n := ⟨axis right,x,f⟩

structure Budget (n : ℕ) (K : ℝ) : Prop where
  large : 64 ≤ K
  small : K ≤ n

theorem Budget.pos (h : Budget n K) : 0 < K := by linarith only [h.large]
theorem Budget.one (h : Budget n K) : 1 ≤ K := by linarith only [h.large]

structure Sound (X : Scene n) : Prop where
  core : ¬BitSingular X.D
  symm : X.Cᵀ = X.C
  inv : X.C.det ≠ 0
  matrix : ∀ i j : Fin n, X.C (ordinary i) (ordinary j) = intBits X.D i j
  complete : Complete X.C X.L

structure Valid (X : Scene n) (P : Point n) : Prop where
  mem : P.z ∈ X.L
  column : ∀ i : Fin n, (over X.C *ᵥ P.z) (ordinary i) = colVec P.x i
  self : form X.C P.z P.z = bit P.b
  nonzero : P.z ≠ 0
  nonunit : ∀ i : Fin n, P.z ≠ axis (ordinary i)

noncomputable def basePair (D : Sample (Fin n)) (x y : Col n) := colVec x ⬝ᵥ solveCol D y
noncomputable def link (X : Scene n) (P Q : Point n) := form X.C P.z Q.z
noncomputable def remnant (X : Scene n) (P Q : Point n) :=
  link X P Q - basePair X.D P.x Q.x

structure Member (X : Scene n) (K S : ℝ) (P : Point n) : Prop extends Valid X P where
  short : energy (solveCol X.D P.x) ≤ K*n
  lower : S ≤ |remnant X P P| * ((n:ℝ)+1)^100

structure Clique (X : Scene n) (K S : ℝ) (F : Finset (Point n)) : Prop where
  positive : 0 < S
  upper : S ≤ K*n
  node : ∀ P ∈ F, Member X K S P
  close : ∀ P ∈ F, ∀ Q ∈ F, |remnant X P Q| ≤ K*S

structure Based (X : Scene n) (K S : ℝ) (E G : Point n) (F : Finset (Point n))
    : Prop extends Clique X K S F where
  first : E ∈ F
  second : G ∈ F
  ll : |remnant X E E| ≤ S
  rr : |remnant X G G| ≤ S
  lr : |remnant X E G| ≤ S

end Bernoulli.Plane
