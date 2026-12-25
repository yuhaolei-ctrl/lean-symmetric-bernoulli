module

public import Bernoulli.ModularHead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A symmetric border restricts the first coordinate twice
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

open Matrix Sum ZMod

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I]
  {B : Matrix I I (ZMod q)} {x : I → ZMod q} {a : ZMod q} {d : ℕ}

omit [Fintype I] in
theorem split_layer {r : ℕ} (hd : 0 < d) (hq : q = d*r)
    {y : I → ZMod q} (h : d • y = 0) :
    ∃ z : I → ZMod q, (r : ZMod q) • z = y := by
  have hu (i : I) : r ∣ (y i).val := by
    apply (Nat.mul_dvd_mul_iff_left hd).mp
    rw [← hq,← ZMod.natCast_eq_zero_iff,Nat.cast_mul,natCast_zmod_val,← nsmul_eq_mul]
    exact congrFun h i
  choose z hz using hu
  exact ⟨fun i => (z i:ZMod q),funext fun i => by
    rw [Pi.smul_apply,smul_eq_mul,← Nat.cast_mul,← hz,natCast_zmod_val]⟩

omit [Fintype I] [NeZero q] in
theorem killed (y : I → ZMod q) : q • y = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]

omit [NeZero q] in
theorem scale_dot {r : ℕ} (hB : Bᵀ = B) {w : I → ZMod q} (hw : B *ᵥ w = 0)
    (hr : ∃ u, (r : ZMod q) • u = w) {z : Unit ⊕ I → ZMod q}
    (hz : augment B x a *ᵥ ((r:ZMod q) • z) = 0) :
    z (inl ()) * (x ⬝ᵥ w) = 0 := by
  obtain ⟨u,hu⟩ := hr
  have ht : w ⬝ᵥ ((augment B x a *ᵥ z) ∘ inr) = 0 := by
    rw [← hu,smul_dotProduct,← dotProduct_smul]
    have he : (r:ZMod q) • ((augment B x a *ᵥ z) ∘ inr) = 0 := by
      rw [mulVec_smul] at hz
      exact funext fun i => congrFun hz (inr i)
    rw [he,dotProduct_zero]
  rw [tail_eq,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm w x,
    dotProduct_mulVec,← mulVec_transpose,hB,hw,zero_dotProduct,add_zero] at ht
  exact ht

theorem scale_zero {r : ℕ} {s t : ZMod q} (h : t * s = 0) (hd : d • s = 0)
    (hq : q = d*r) : (d / addOrderOf s) • ((r:ZMod q) * t) = 0 := by
  have ht : addOrderOf s ∣ t.val := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,natCast_zmod_val]
    exact h
  obtain ⟨u,hu⟩ := ht
  have he := Nat.div_mul_cancel (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd)
  have hm : d/addOrderOf s * (r*t.val) = q*u := by
    rw [hu]
    calc
      _ = d/addOrderOf s * addOrderOf s * r * u := by ring
      _ = _ := by rw [he,← hq]
  rw [nsmul_eq_mul]
  nth_rw 1 [← natCast_zmod_val t]
  rw [← Nat.cast_mul,← Nat.cast_mul,hm,Nat.cast_mul,ZMod.natCast_self,zero_mul]

theorem border_pairing (hB : Bᵀ = B) (x : I → ZMod q) (a : ZMod q) :
    Paired (solutions B) (solutions (augment B x a)) (query x) first := by
  intro d hd w hw he z hz
  obtain ⟨r,hr⟩ := (show d ∣ q by rw [← he,addOrderOf_dvd_iff_nsmul_eq_zero]; exact killed _)
  obtain ⟨y,hy⟩ := split_layer hd hr hz.2
  have ha : d • (x ⬝ᵥ w) = 0 := by
    exact (map_nsmul (query x) d w).symm.trans (by rw [hw.2,map_zero])
  have hv : augment B x a *ᵥ ((r:ZMod q) • y) = 0 := by rw [hy]; exact hz.1
  have h0 := scale_dot hB hw.1 (split_layer hd hr hw.2) hv
  rw [← hy]
  exact scale_zero h0 ha hr

end Bernoulli.Profile
