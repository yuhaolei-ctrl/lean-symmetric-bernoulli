module

public import Bernoulli.Spread
import PFR.Main
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Freiman-Ruzsa applied simultaneously to linear quotients

Only the ordinary covering theorem from PFR.Main is used. Small growth
would exhibit a quotient in which the image of the original set is small.
-/

@[expose] public section

namespace Bernoulli.Parity

open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    {A : Set V} {ρ s : ℝ}

theorem doubling_cover (ha : A.Nonempty) :
    ∃ H : Submodule F V, sizeLog (H : Set V) ≤ sizeLog A ∧
      sizeLog (H.mkQ '' A) ≤ Real.log 2 + 12*(sizeLog (A+A) - sizeLog A) := by
  let K : ℝ := ((A+A).ncard:ℝ) / (A.ncard:ℝ)
  have hx : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ha
  have hy : 0 < (A+A).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (ha.add ha)
  have hx' : 0 < (A.ncard:ℝ) := by positivity
  have hK : 0 < K := by unfold K; positivity
  have h : ((A+A).ncard:ℝ) ≤ K * A.ncard := (div_mul_cancel₀ _ hx'.ne').ge
  obtain ⟨H,C,_,_,hc,hh,hs⟩ := PFR_conjecture ha (Set.toFinite A) h
  have hcl : (C.ncard:ℝ) < 2*K^12 := by
    have hr : (12:ℝ) = ((12:ℕ):ℝ) := by norm_num
    rw [hr,Real.rpow_natCast] at hc
    exact hc
  have hi : H.mkQ '' A ⊆ H.mkQ '' C := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,he,u,hu,rfl⟩ := hs hx
    have he' : H.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hu
    exact ⟨c,he,by rw [map_add,he',add_zero]⟩
  refine ⟨H,Real.log_le_log (by
    have hz : 0 < (H : Set V).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨0,H.zero_mem⟩
    positivity) (by exact_mod_cast hh),?_⟩
  have : Finite (V ⧸ H) := Finite.of_surjective _ H.mkQ_surjective
  have him : 0 < (H.mkQ '' A).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (ha.image H.mkQ)
  have hf : ((H.mkQ '' A).ncard:ℝ) ≤ C.ncard :=
    Nat.cast_le.mpr ((Set.ncard_le_ncard hi).trans (Set.ncard_image_le (Set.toFinite _)))
  refine (Real.log_le_log (by positivity) (hf.trans hcl.le)).trans_eq ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  unfold K
  rw [Real.log_div (by positivity) (by positivity)]
  norm_num [sizeLog]

theorem growth (ha : A.Nonempty) (hr : ρ ∈ Set.Icc (0:ℝ) 1) (hs : 1 ≤ s)
    (h : Spread A ρ s) : gain ρ * totalLog V - 2*s ≤ sizeLog (A+A) := by
  obtain ⟨H,hh,hc⟩ := doubling_cover ha
  have : Finite (V ⧸ H) := Finite.of_surjective _ H.mkQ_surjective
  refine spread_arith hr hs h.self hh ?_
  rw [quotient_log H,add_sub_cancel_right]
  exact (h _ H.mkQ H.mkQ_surjective).trans hc

omit [Finite V] in
theorem Spread.double (ha : A.Nonempty) (hr : ρ ∈ Set.Icc (0:ℝ) 1) (hs : 1 ≤ s)
    (h : Spread A ρ s) : Spread (A+A) (gain ρ) (2*s) := by
  intro W _ _ _ f hf
  rw [Set.image_add]
  exact growth (ha.image f) hr hs (h.project f hf)

end Bernoulli.Parity
