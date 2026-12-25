module

public import Bernoulli.Thin
import Mathlib.Tactic.FieldSimp

/-!
# Projection and division of a cyclic module

For arbitrary positive factors a and b, reduction modulo a has
kernel identified with the residues modulo b by multiplication by a.
Coprimality is not required.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix ZMod

variable {a b : ℕ} [NeZero a] [NeZero b]

def leftMod (a b : ℕ) : ZMod (a*b) →+* ZMod a :=
  ZMod.castHom (dvd_mul_right a b) _

def rightMod (a b : ℕ) : ZMod (a*b) →+* ZMod b :=
  ZMod.castHom (dvd_mul_left b a) _

theorem left_zero_iff (x : ZMod (a*b)) : leftMod a b x = 0 ↔ a ∣ x.val := by
  conv => lhs; rw [← natCast_zmod_val x,map_natCast]
  exact ZMod.natCast_eq_zero_iff _ _

theorem left_zero_lift {x : ZMod (a*b)} (h : leftMod a b x = 0) :
    ∃ y : ZMod (a*b), (a:ZMod (a*b)) * y = x := by
  obtain ⟨z,hz⟩ := (left_zero_iff x).mp h
  exact ⟨z,by rw [← Nat.cast_mul,← hz,natCast_zmod_val]⟩

theorem mul_zero_iff_right (x : ZMod (a*b)) :
    (a:ZMod (a*b)) * x = 0 ↔ rightMod a b x = 0 := by
  nth_rw 1 [← natCast_zmod_val x]
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,Nat.mul_dvd_mul_iff_left (NeZero.pos a)]
  conv => rhs; rw [← natCast_zmod_val x,map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).symm

theorem character_layer (x : ZMod (a*b)) :
    stdAddChar ((a:ZMod (a*b)) * x) = stdAddChar (rightMod a b x) := by
  rw [← natCast_zmod_val x,map_natCast,← Nat.cast_mul]
  rw [← Int.cast_natCast,← Int.cast_natCast (R := ZMod b),stdAddChar_coe,stdAddChar_coe]
  congr 1
  push_cast
  have ha : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  field_simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def zerosIn {n : ℕ} [NeZero n] (B : Matrix ι ι (ZMod n)) :
    Finset (ι → ZMod n) := univ.filter (fun v => B *ᵥ v = 0)

@[simp] theorem mem_zerosIn {n : ℕ} [NeZero n] {v : ι → ZMod n}
    {B : Matrix ι ι (ZMod n)} : v ∈ zerosIn B ↔ B *ᵥ v = 0 := by simp [zerosIn]

omit [DecidableEq ι] in
theorem projected_null {n m : ℕ} (f : ZMod n →+* ZMod m)
    {B : Matrix ι ι (ZMod n)} {v : ι → ZMod n} (hv : B *ᵥ v = 0) :
    B.map f *ᵥ (f ∘ v) = 0 := by
  funext i
  rw [← RingHom.map_mulVec,hv,Pi.zero_apply,map_zero]
  rfl

theorem zeros_fiber (B : Matrix ι ι (ZMod (a*b))) (u : ι → ZMod a) :
    #{x ∈ zerosIn B | leftMod a b ∘ x = u} ≤ #(zerosIn (B.map (rightMod a b))) := by
  let S := (zerosIn B).filter fun x => leftMod a b ∘ x = u
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · change #S ≤ _
    rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨hw0,hwu⟩ := mem_filter.mp hw
  have hy (x : ι → ZMod (a*b)) : ∃ y : ι → ZMod (a*b), x ∈ S → (a:ZMod (a*b)) • y = x-w := by
    by_cases hx : x ∈ S
    · have he := (mem_filter.mp hx).2.trans hwu.symm
      have hl (i : ι) : leftMod a b ((x-w) i) = 0 := by
        rw [Pi.sub_apply,map_sub,sub_eq_zero]
        exact congrFun he i
      choose y hxy using fun i => left_zero_lift (hl i)
      exact ⟨y,fun _ => funext hxy⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose y hxy using hy
  apply card_le_card_of_injOn (fun x => rightMod a b ∘ y x)
  · intro x hx
    have hv : (a:ZMod (a*b)) • (B *ᵥ y x) = 0 := by
      rw [← mulVec_smul,hxy x hx,mulVec_sub,mem_zerosIn.mp (mem_filter.mp hx).1,
        mem_zerosIn.mp hw0,sub_self]
    apply mem_zerosIn.mpr
    funext i
    rw [← RingHom.map_mulVec]
    exact (mul_zero_iff_right _).mp (congrFun hv i)
  intro x hx z hz he
  suffices x-w = z-w by exact sub_left_inj.mp this
  rw [← hxy x hx,← hxy z hz]
  funext i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← sub_eq_zero,← mul_sub,
    mul_zero_iff_right,map_sub,sub_eq_zero]
  exact congrFun he i

theorem zeros_mul (B : Matrix ι ι (ZMod (a*b))) :
    #(zerosIn B) ≤ #(zerosIn (B.map (rightMod a b))) * #(zerosIn (B.map (leftMod a b))) :=
  card_le_mul_card_image_of_maps_to (f := fun x => leftMod a b ∘ x)
    (fun _ hx => mem_zerosIn.mpr (projected_null _ (mem_zerosIn.mp hx)))
    _ (fun u _ => zeros_fiber B u)

end Bernoulli
