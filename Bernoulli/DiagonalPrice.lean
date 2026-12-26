module

public import Bernoulli.ChartTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the new diagonal entry in the uniform model
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity Profile

variable {I : Type} [Fintype I] [DecidableEq I]
variable {h m q t : ℕ}

namespace Chart

variable {A : Mat I} {C : Chart A h} {a x : I → ℤ} {d : ℤ}

theorem Pass.unique (ht : 0 < t) {e : ℤ} (hd : C.Pass t a x d) (he : C.Pass t a x e) :
    (d : ZMod (t^2)) = e := by
  obtain ⟨w,b,hx,rfl⟩ := hd
  obtain ⟨z,c,hz,rfl⟩ := he
  have h : (t:ℤ) • w = (t:ℤ) • z := add_left_cancel (C.inj (hx.symm.trans hz))
  have hw : w = z := funext fun i =>
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr ht.ne') (congrFun h i)
  rw [hw,ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨c-b,?_⟩
  rw [Nat.cast_pow]
  ring

variable [NeZero h] [NeZero t]

theorem diag_price (C : Chart A h) (t : ℕ) [NeZero t] (a x : I → ℤ) :
    prob (fun d : ZMod (modulus h t) => C.Pass t a x d.val) ≤
      ind (∃ w, x = C.Rᵀ *ᵥ (C.D *ᵥ a + (t:ℤ) • w)) * (1/(t:ℝ)^2) := by
  by_cases hp : ∃ e, C.Pass t a x e
  · obtain ⟨e,he⟩ := hp
    have hx : ∃ w, x = C.Rᵀ *ᵥ (C.D *ᵥ a + (t:ℤ) • w) := by
      obtain ⟨w,b,hw,_⟩ := he
      exact ⟨w,hw⟩
    rw [ind_of_true hx,one_mul]
    let f := ZMod.castHom (show t^2 ∣ modulus h t from dvd_mul_right _ _) (ZMod (t^2))
    have hb : Function.Surjective f := by
      intro z
      exact ⟨(z.val:ZMod (modulus h t)),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
    refine (prob_mono ?_).trans ((uniform_atom f (map_add f) hb (e:ZMod (t^2))).trans_le ?_)
    · intro d hd
      have hx' := Pass.unique (NeZero.pos t) hd he
      rw [Int.cast_natCast] at hx'
      have hz : f d = (d.val:ZMod (t^2)) :=
        (congrArg f (ZMod.natCast_zmod_val d).symm).trans (map_natCast f _)
      exact hz.trans hx'
    rw [Nat.card_eq_fintype_card,ZMod.card,Nat.cast_pow]
  rw [prob_of_empty (by exact fun d hd => hp ⟨_,hd⟩)]
  exact mul_nonneg (ind_nonneg _) (by positivity)

end Chart

end Bernoulli.Frame
