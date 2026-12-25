module

public import Bernoulli.PackedHeight
import Mathlib.Tactic.Positivity

/-!
# The rank cost of fitting many bounded vectors
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Module Submodule

variable {I J D : Type} [Fintype I] [Fintype D] [DecidableEq D]
  {L : Grid I} {x : J → I → ℤ} {S : Set J} {K : ℕ}

theorem real_injective {B : Matrix I D ℤ} (h : Function.Injective B.mulVec) :
    Function.Injective (B.map (Int.castRingHom ℝ)).mulVec := by
  let A := B.map (Int.castRingHom ℝ)
  have ht : (Aᵀ * A).det ≠ 0 := by
    have hp := (gram_pos B h).ne'
    have he := (Int.cast_ne_zero (α := ℝ)).mpr hp
    change Int.castRingHom ℝ (Bᵀ * B).det ≠ 0 at he
    rw [RingHom.map_det] at he
    change ((Bᵀ * B).map (Int.castRingHom ℝ)).det ≠ 0 at he
    rw [Matrix.map_mul] at he
    exact he
  intro v w he
  apply Matrix.mulVec_injective_of_det_ne_zero ht
  rw [← mulVec_mulVec,← mulVec_mulVec,show A *ᵥ v = A *ᵥ w from he]

theorem good_projection (e : Basis D ℤ L) :
    ∃ u : D → I, Function.Injective (fun v : L => v.val ∘ u) := by
  obtain ⟨u,hu⟩ := Bernoulli.full_minor (real_injective (frame_injective e))
  refine ⟨u,minor_injective e ?_⟩
  change ((Int.castRingHom ℝ).mapMatrix ((frame e).submatrix u id)).det ≠ 0 at hu
  rw [← RingHom.map_det] at hu
  exact fun h => hu (by rw [h,map_zero])

theorem box_rank [Finite S] (hx : ∀ j i, |x j i| ≤ (K:ℤ))
    (hi : Function.Injective x) (a : S) :
    S.ncard ≤ (2*K+1)^finrank ℤ (lattice x S) := by
  classical
  obtain ⟨u,hu⟩ := good_projection (finBasis ℤ (lattice x S))
  let f := fun j : S => x j ∘ u
  have hf : Function.Injective f := by
    intro j k he
    have ht : diffPoint x a j = diffPoint x a k := by
      apply hu
      change (x j - x a) ∘ u = (x k - x a) ∘ u
      funext i
      exact congrArg (fun t => t - x a (u i)) (congrFun he i)
    exact Subtype.ext (hi (sub_left_inj.mp (show x j - x a = x k - x a from
      congrArg Subtype.val ht)))
  have hh := box_count (v := f) (fun j i => hx j (u i)) hf
  rw [Fintype.card_fin] at hh
  exact hh

theorem box_log_rank [Finite S] (hx : ∀ j i, |x j i| ≤ (K:ℤ))
    (hi : Function.Injective x) (a : S) :
    sizeLog S ≤ finrank ℤ (lattice x S) * Real.log (2*(K:ℝ)+1) := by
  have : Nonempty S := ⟨a⟩
  have hs : 0 < S.ncard := Nat.card_pos
  have hh := Real.log_le_log (show (0:ℝ) < S.ncard by positivity)
    (Nat.cast_le.mpr (box_rank hx hi a))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hh
  exact hh

end Bernoulli.Parity
