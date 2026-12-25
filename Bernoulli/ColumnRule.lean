module

public import Bernoulli.ShadowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One inexpensive column is given by an integral linear functional

All functionals in the conclusion use the same lattice, determined by
the old data alone. Their denominators and their squared norms are
controlled by the price of the additional coordinate.
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {I : Type} [DecidableEq I] {U V T : Grid I} {b d : ℕ} {j : I}

theorem shadow_lift {x : I → ℤ} (h : x ∈ shadow V j) :
    ∃ t : ℤ, x + t • axis j ∈ V := by
  obtain ⟨w,hw,z,he⟩ := mem_grow.mp h.1
  exact ⟨-z,by rw [← he,neg_smul,add_neg_cancel_right]; exact hw⟩

theorem axis_unique {x : I → ℤ} {s t : ℤ} (hs : Separated V) (hj : axis j ∉ V)
    (h1 : x + s • axis j ∈ V) (h2 : x + t • axis j ∈ V) : s = t := by
  obtain ⟨g,hg,ha⟩ := hs _ hj
  have h : g (x + s • axis j) = g (x + t • axis j) :=
    (LinearMap.mem_ker.mp (hg h1)).trans (LinearMap.mem_ker.mp (hg h2)).symm
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact mul_right_cancel₀ ha (add_left_cancel h)

theorem lift_map (hs : Separated V) (hj : axis j ∉ V)
    (h : ∀ x ∈ U, (d:ℤ) • x ∈ shadow V j) :
    ∃ f : U →ₗ[ℤ] ℤ, ∀ x : U, (d:ℤ) • x.val + f x • axis j ∈ V := by
  have ht (x : U) := shadow_lift (h x x.property)
  choose g hg using ht
  have ha (x y : U) : g (x+y) = g x + g y := by
    apply axis_unique hs hj (hg (x+y))
    rw [Submodule.coe_add,smul_add,add_smul,add_add_add_comm]
    exact V.add_mem (hg x) (hg y)
  have hm (a : ℤ) (x : U) : g (a • x) = a • g x := by
    apply axis_unique hs hj (hg (a • x))
    rw [Submodule.coe_smul_of_tower,smul_comm (d:ℤ) a,smul_eq_mul,mul_smul,← smul_add]
    exact V.smul_mem _ (hg x)
  exact ⟨⟨⟨g,ha⟩,hm⟩,hg⟩

variable [Fintype I]

def ShortRule (b : ℕ) (f : U →ₗ[ℤ] ℤ) : Prop :=
  ∀ x : U, (f x:ℝ)^2 ≤ b * lengthSq x.val

theorem short_rule (hs : Separated V) (hj : axis j ∉ V)
    (hd : (d:ℝ)^2 * sqvol V ≤ (b:ℝ) * sqvol (shadow V j))
    {f : U →ₗ[ℤ] ℤ} (hf : ∀ x : U, (d:ℤ) • x.val + f x • axis j ∈ V) : ShortRule b f := by
  obtain ⟨g,hg,ha⟩ := hs _ hj
  intro x
  have hm := distance_bound g hg ha (hf x) (f x)
  rw [shadow_sqvol,sub_add_cancel_right,lengthSq_neg,lengthSq_scale,Int.cast_natCast] at hm
  apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr (sqvol_pos (shadow V j)) : (0:ℝ) < _)
  linarith only [hm,mul_le_mul_of_nonneg_right hd (lengthSq_nonneg x.val)]

theorem column_rule (hb : 0 < b) (h : Cheapest T (b*b) U)
    (hs : Separated V) (ht : T ≤ shadow V j)
    (hl : charge b V - charge b (minimum T b) < Real.log b) :
    ∃ (d : ℕ) (f : U →ₗ[ℤ] ℤ), 0 < d ∧ d ≤ b ∧ ShortRule b f ∧
      ∀ (x : U) (z : ℤ), x.val + z • axis j ∈ V → f x = (d:ℤ) * z := by
  obtain ⟨hj,d,hd,hb',hh,hu⟩ := cheap_shadow hb h hs ht hl
  obtain ⟨f,hf⟩ := lift_map hs hj hu
  refine ⟨d,f,hd,hb',short_rule hs hj hh hf,?_⟩
  intro x z hx
  apply axis_unique hs hj (hf x)
  rw [mul_smul,← smul_add]
  exact V.smul_mem _ hx

end Bernoulli.Parity
