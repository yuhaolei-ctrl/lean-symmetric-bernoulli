module

public import Bernoulli.RareIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic covers for arbitrary integer forms
-/

@[expose] public section

namespace Bernoulli.Frame

open Finset

open Matrix Submodule Parity

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P K M h t m p : ℕ}
variable {A R S : Mat I} {G H : Parity.Grid I} {x y z : I → ℝ} {L U : Set (I → ℝ)}

variable {g : ℕ} {v : I → ℤ} {B : Sample I}

def CyclicCover (A : Mat I) (g : ℕ) (v : I → ℤ) :=
  ∀ w : I → ℤ, ∃ a : I → ℤ, ∃ b : ℤ, A *ᵥ a + b • v = (g:ℤ) • w

theorem basic_cover (B : Sample I) (v : I → ℤ) :
    CyclicCover (intBits B) (cyclicIndex B v) v := by
  intro w
  obtain ⟨_,⟨a,rfl⟩,b,h⟩ := mem_grow.mp (cyclic_mem B v w)
  exact ⟨a,b,h⟩

omit [DecidableEq I] in
theorem Complete.sub (f : Complete A L) (hx : x ∈ L) (hy : y ∈ L) : x-y ∈ L := by
  have h := f.scale (-1) hy
  rw [Int.cast_neg,Int.cast_one,neg_one_smul] at h
  rw [sub_eq_add_neg]
  exact f.add hx h

theorem CyclicCover.solve (h : CyclicCover A g v) (ha : A.det ≠ 0)
    (f : Complete A L) (hx : x ∈ L) :
    ∃ a : I → ℤ, ∃ b : ℤ, (g:ℝ) • x - realVec a = (b:ℝ) • ((over A)⁻¹ *ᵥ realVec v) := by
  obtain ⟨w,hw⟩ := f.integral_image hx
  obtain ⟨a,b,he⟩ := h w
  refine ⟨a,b,over_injective ha ?_⟩
  have hu := congrArg realVec he
  rw [realVec_add,realVec_smul,realVec_smul,Int.cast_natCast] at hu
  rw [mulVec_sub,mulVec_smul,hw,over_vec,← hu,add_sub_cancel_left,
    mulVec_smul,mulVec_mulVec,mul_nonsing_inv _ (over_unit ha),one_mulVec]

omit [DecidableEq I] in
theorem line_integral {b d : ℤ} (f : Complete A L) (e : Complete A U)
    (hb : (b:ℝ) • x ∈ L) (hd : (d:ℝ) • x ∈ U) :
    Whole (form A ((b:ℝ) • x) ((d:ℝ) • x)) := by
  have hh := f.integral _ hb _ hb
  have he := e.integral _ hd _ hd
  rw [form_both,← sq] at hh he
  rw [form_both]
  exact Whole.cyclic hh he

theorem CyclicCover.control (h : CyclicCover A g v) (ha : A.det ≠ 0)
    (hg : 0 < g) (hp : g ≤ P) : Controlled P A := by
  refine ⟨g^2,by positivity,fun p hpr hd => (Nat.le_of_dvd hg
    (hpr.dvd_of_dvd_pow hd)).trans hp,?_⟩
  intro L U f e x hx y hy
  have hl := f.scale (g:ℤ) hx
  have hu := e.scale (g:ℤ) hy
  rw [Int.cast_natCast] at hl hu
  obtain ⟨a,b,he⟩ := h.solve ha f hx
  obtain ⟨c,d,hf⟩ := h.solve ha e hy
  have hb := f.sub hl (f.std a)
  have hd := e.sub hu (e.std c)
  have ht : Whole (form A ((g:ℝ) • x - realVec a) ((g:ℝ) • y - realVec c)) := by
    rw [he] at hb ⊢
    rw [hf] at hd ⊢
    exact line_integral f e hb hd
  rw [Nat.cast_pow,sq,← form_both]
  have hw := ht.add (e.integral _ (e.std a) _ hd)
  rw [← form_add,sub_add_cancel] at hw
  have hh := hw.add (f.integral _ hl _ (f.std c))
  unfold form at hh
  rwa [← dotProduct_add,← mulVec_add,sub_add_cancel] at hh

end Bernoulli.Frame
