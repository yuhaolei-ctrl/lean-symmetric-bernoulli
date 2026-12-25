module

public import Bernoulli.ClusterBound
import Mathlib.Tactic.Ring

/-!
# Arithmetic of integral real numbers
-/

@[expose] public section

namespace Bernoulli.Whole

open Submodule

variable {x y c : ℝ}

theorem zero : Whole 0 := ⟨0,Int.cast_zero⟩

theorem intCast (a : ℤ) : Whole (a:ℝ) := ⟨a,rfl⟩

theorem add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,Int.cast_add _ _⟩

theorem sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,Int.cast_sub _ _⟩

theorem mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,Int.cast_mul _ _⟩

theorem scale (a : ℤ) (hx : Whole x) : Whole ((a:ℝ)*x) := (intCast _).mul hx

theorem shift (h : Whole (x-y)) : Whole x ↔ Whole y :=
  ⟨fun hx => by simpa only [sub_sub_cancel] using hx.sub h,
   fun hy => by simpa only [sub_add_cancel] using h.add hy⟩

def denominator (c : ℝ) : Ideal ℤ where
  carrier := {k | Whole ((k:ℝ)*c)}
  add_mem' := by
    intro a b ha hb
    change Whole (((a+b:ℤ):ℝ)*c)
    rw [Int.cast_add,add_mul]
    exact Whole.add ha hb
  zero_mem' := by
    change Whole (((0:ℤ):ℝ)*c)
    rw [Int.cast_zero,zero_mul]
    exact zero
  smul_mem' := by
    intro a b h
    change Whole (((a*b:ℤ):ℝ)*c)
    rw [Int.cast_mul,mul_assoc]
    exact scale _ h

theorem denominator_iff {z : ℤ} :
    Whole ((z:ℝ)*c) ↔ Submodule.IsPrincipal.generator (denominator c) ∣ z := by
  change z ∈ denominator c ↔ _
  rw [Submodule.IsPrincipal.mem_iff_eq_smul_generator (denominator c)]
  simp only [smul_eq_mul,dvd_def,mul_comm (Submodule.IsPrincipal.generator _),
    eq_comm (a := z)]

/-- On a cyclic group, integral self-pairings force integral
cross-pairings. The statement includes the prime two. -/
theorem cyclic {k j : ℤ} (h1 : Whole ((k:ℝ)^2*c)) (h2 : Whole ((j:ℝ)^2*c)) :
    Whole ((k:ℝ)*j*c) := by
  rw [← Int.cast_pow,denominator_iff] at h1 h2
  rw [← Int.cast_mul,denominator_iff,← Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0),
    mul_pow,sq (Submodule.IsPrincipal.generator _)]
  exact mul_dvd_mul h1 h2

end Bernoulli.Whole
