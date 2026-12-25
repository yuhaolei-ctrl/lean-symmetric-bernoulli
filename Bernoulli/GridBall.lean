module

public import Bernoulli.TinyBall
import Mathlib.Tactic.Linarith

/-!
# Small-diameter subsets in a lower-dimensional lattice
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Finset

variable {I D T : Type} [Fintype I] [Fintype D] {L : Grid I}

theorem projected_weight (x : I → ℤ) (u : D ↪ I) {n : ℕ} (h : lengthSq x ≤ n) :
    (∑ i, (x (u i)).natAbs) ≤ n := by
  classical
  have he (z : ℤ) : (z.natAbs:ℝ) ≤ (z:ℝ)*(z:ℝ) := by
    have ht : (z.natAbs:ℤ) ≤ z*z := by
      rw [Int.natCast_natAbs]
      rcases lt_trichotomy z 0 with hz|hz|hz
      · rw [abs_of_neg hz]
        nlinarith [show z ≤ -1 by omega]
      · simp [hz]
      · rw [abs_of_pos hz]
        nlinarith [show 1 ≤ z by omega]
    simpa only [Int.cast_natCast,Int.cast_mul] using (Int.cast_le (R := ℝ)).mpr ht
  let f := fun i => (x i:ℝ)*(x i:ℝ)
  have hi : (∑ i, ((x (u i)).natAbs:ℝ)) ≤ n := by
    calc
      _ ≤ ∑ i, f (u i) := sum_le_sum fun i _ => he _
      _ = ∑ i ∈ univ.image u, f i := (sum_image u.injective.injOn).symm
      _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_self_nonneg _
      _ ≤ _ := h
  exact_mod_cast hi

theorem tiny_diameter [Finite T] [Nonempty T] (v : T → L)
    (hi : Function.Injective v) (hh : ∀ t u, lengthSq (v t - v u).val ≤ finrank ℤ L) :
    totalLog T ≤ finrank ℤ L * Real.log 8 := by
  let e := finBasis ℤ L
  obtain ⟨u,hu⟩ := Bernoulli.full_minor (real_injective (frame_injective e))
  have hd : ((frame e).submatrix u id).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix ((frame e).submatrix u id)).det ≠ 0 at hu
    rw [← RingHom.map_det] at hu
    exact fun h => hu (by rw [h,map_zero])
  obtain ⟨a⟩ := (inferInstance : Nonempty T)
  let f := fun t => (v t - v a).val ∘ u
  have hf : Function.Injective f := fun _ _ he => hi (sub_left_inj.mp (minor_injective e hd he))
  have ht := weighted_count f hf (by
    intro t
    rw [Fintype.card_fin]
    exact projected_weight _ u (hh t a))
  rw [Fintype.card_fin] at ht
  have hp : 0 < Nat.card T := Nat.card_pos
  have hh' := Real.log_le_log (show (0:ℝ) < Nat.card T by positivity) (Nat.cast_le.mpr ht)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh'
  exact hh'

theorem half_exists {x y : L} (he : reduce L x = reduce L y) :
    ∃ z : L, (2:ℤ) • z = x - y := by
  let e := (finBasis ℤ L).equivFun
  have ht (i : Fin (finrank ℤ L)) : ∃ t : ℤ, 2*t = e (x-y) i := by
    have hz := congrFun (show reduce L (x-y) = 0 by rw [map_sub,he,sub_self]) i
    change (e (x-y) i : ZMod 2) = 0 at hz
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact ⟨t,ht.symm⟩
  choose z hz using ht
  refine ⟨e.symm z,e.injective ?_⟩
  rw [map_smul,LinearEquiv.apply_symm_apply]
  exact funext hz

end Bernoulli.Parity
