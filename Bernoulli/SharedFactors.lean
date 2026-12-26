module

public import Bernoulli.ShiftedGood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime divisors shared by two consecutive principal minors
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile Real

variable {I : Type} [Fintype I] [DecidableEq I]
variable {q : ℕ} [NeZero q]
variable {n m k j l u t : ℕ}
variable {B : Sample I} {v : I → ZMod q} {z : I → ℤ}

variable {A : Sample (Fin n)} {w : Fin n → ZMod q} {c : Fin n → ℤ}

variable {i r D : ℕ}

set_option exponentiation.threshold 3000

open Orbit Sum
variable {M p : ℕ} {d : ℤ}

variable {x : I → Bool} {b : Bool}

def disc (B : Sample I) := (intBits B).det.natAbs

theorem disc_dvd (B : Sample I) (q : ℕ) [NeZero q] :
    q ∣ disc B ↔ (binary (ZMod q) B).det = 0 := by
  rw [← cast_binary,← RingHom.map_det,Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  rfl

theorem disc_ne_zero : disc B ≠ 0 ↔ ¬BitSingular B := by
  rw [disc,Int.natAbs_ne_zero,← Int.cast_ne_zero (α := ℝ),cast_det]
  rfl

theorem annihilate_cyclic (hv : v ∈ nullGroup q B) (hx : wordVec (ZMod q) x ⬝ᵥ v = 0)
    (w : I → ℤ) : (cyclicIndex B (intCol x) : ZMod q) * (reduceVec q w ⬝ᵥ v) = 0 := by
  obtain ⟨a,ha,b,h⟩ := mem_grow.mp (cyclic_mem B (intCol x) w)
  have he := congrArg (fun z => reduceVec q z ⬝ᵥ v) h
  have hs (m : ℤ) (u : I → ℤ) : reduceVec q (m • u) = (m:ZMod q) • reduceVec q u := by
    funext i
    simp [reduceVec]
  rw [Chart.reduce_add,hs,hs,reduce_word,add_dotProduct,annihilator ha hv,
    smul_dotProduct,hx,smul_zero,zero_add,smul_dotProduct,Int.cast_natCast,smul_eq_mul] at he
  exact he.symm

theorem divides_index [Fact p.Prime] {v : I → ZMod p} (hv : binary (ZMod p) B *ᵥ v = 0)
    (hx : wordVec (ZMod p) x ⬝ᵥ v = 0) (hn : v ≠ 0) :
    p ∣ cyclicIndex B (intCol x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have he := annihilate_cyclic (mem_nullGroup.mpr hv) hx (Pi.single i 1)
  have hs : reduceVec p (Pi.single i 1) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply,reduceVec]
  rw [hs,single_one_dotProduct] at he
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp he).resolve_right hi)

theorem shared_factor (hp : p.Prime) (h1 : p ∣ disc B)
    (h2 : p ∣ disc (border B (pack b x))) : p ∣ cyclicIndex B (intCol x) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr ((disc_dvd _ _).mp h1)
  have hh := (disc_dvd _ _).mp h2
  rw [binary_border] at hh
  by_cases hx : wordVec (ZMod p) x ⬝ᵥ v = 0
  · exact divides_index he hx hv
  obtain ⟨z,hz,hw⟩ := exists_mulVec_eq_zero_iff.mpr hh
  have hs : (binary (ZMod p) B)ᵀ = binary (ZMod p) B := by
    ext i j
    exact binary_symm B j i
  obtain ⟨ha,hb,hc⟩ := augment_null hs he hx hw
  refine divides_index hb hc (fun hf => hz ?_)
  funext i
  cases i with
  | inl i => exact ha
  | inr i => exact congrFun hf i

end Bernoulli.Frame
