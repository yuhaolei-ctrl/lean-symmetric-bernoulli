module

public import Bernoulli.RuleParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating a finite family of short forms one parity at a time
-/

@[expose] public section

namespace Bernoulli.Parity

open Module

variable {I J : Type} [Fintype I] {L : Grid I} {b k K : ℕ}

theorem short_half {f g : L →ₗ[ℤ] ℤ} (hf : ShortRule b f) (hg : ShortRule b g)
    (he : ∀ x, (f x : F) = (g x : F)) :
    ∃ h : L →ₗ[ℤ] ℤ, ShortRule b h ∧ ∀ x, 2 * h x = f x - g x := by
  have hm (x : L) : ∃ z : ℤ, 2*z = f x-g x := by
    have hh : ((f x-g x:ℤ) : ZMod 2) = 0 := by rw [Int.cast_sub,he x,sub_self]
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    exact ⟨t,ht.symm⟩
  choose w hw using hm
  have ha (x y : L) : w (x+y) = w x + w y := by
    have h := hw (x+y)
    rw [map_add,map_add] at h
    linarith only [h,hw x,hw y]
  have hs (c : ℤ) (x : L) : w (c • x) = c • w x := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [hw,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm 2,hw,mul_sub]
  let h : L →ₗ[ℤ] ℤ := ⟨⟨w,ha⟩,hs⟩
  refine ⟨h,?_,hw⟩
  intro x
  have hh : 2 * (h x:ℝ) = f x - (g x:ℝ) := by
    change 2 * (w x:ℝ) = _
    exact_mod_cast hw x
  have hh' := congrArg (fun t : ℝ => t^2) hh
  linarith only [hh',hf x,hg x,sq_nonneg ((f x:ℝ) + g x)]

def Distinguished (f : J → L →ₗ[ℤ] ℤ) (m : ℕ) : Prop :=
  ∀ i j, (∀ x, (2:ℤ)^m ∣ f i x - f j x) → i = j

omit [Fintype I] in
theorem distinguished_half {f : J → L →ₗ[ℤ] ℤ} {m : ℕ} (h : Distinguished f (m+1))
    {S : Set J} (a : S) {g : S → L →ₗ[ℤ] ℤ}
    (hg : ∀ i x, 2*g i x = f i.val x - f a.val x) : Distinguished g m := by
  intro i j he
  apply Subtype.ext
  apply h
  intro x
  rw [pow_succ']
  have hb := mul_dvd_mul_left (2:ℤ) (he x)
  rw [mul_sub,hg,hg,sub_sub_sub_cancel_right] at hb
  exact hb

theorem rule_division [Fintype J] [Nonempty J] (m : ℕ) {f : J → L →ₗ[ℤ] ℤ}
    (h : ∀ j, ShortRule b (f j)) (hk : b * finrank ℤ L * 4^k ≤ K^2)
    (hd : Distinguished f m) : totalLog J ≤ m * ruleCost L k K := by
  classical
  induction m generalizing J with
  | zero =>
    have : Subsingleton J := ⟨fun i j => hd i j (fun x => by simp)⟩
    rw [totalLog,Nat.card_eq_one_iff_unique.mpr ⟨this,inferInstance⟩]
    simp
  | succ m ih =>
    obtain ⟨S,⟨a,ha⟩,he,hl⟩ := log_fiber (coordinate (ruleParity f))
    let t : S := ⟨a,ha⟩
    have : Nonempty S := ⟨t⟩
    have hp (i : S) (x : L) : (f i.val x:F) = (f a x:F) := by
      rw [← eval_mod,← eval_mod]
      exact congrFun (he _ i.property a ha) _
    choose g hg hh using fun i : S => short_half (h i.val) (h a) (hp i)
    have hg' := ih hg (distinguished_half hd t (g := g) hh)
    change sizeLog S ≤ _ at hg'
    rw [Nat.cast_succ]
    linarith only [hl,hg',rule_cost h hk]

end Bernoulli.Parity
